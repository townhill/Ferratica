package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"errors"
	"fmt"
	"math"
	"math/big"
	"strings"
)

var errNonNumericExpression = errors.New("non-numeric expression")

// TryEvaluateNumericString evaluates a purely numeric expression and formats the
// result to the requested number of decimal places.
//
// Returns (result, true, nil) when numeric evaluation was applied.
// Returns ("", false, nil) when the expression is symbolic (e.g. contains x).
// Returns ("", true, err) when the expression is numeric but unsupported/invalid.
func TryEvaluateNumericString(expr string, decimalPlaces int) (string, bool, error) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		// Let the regular symbolic pipeline report parse errors.
		return "", false, nil
	}
	if call, ok := parsed.(*ast.CallExpr); ok && call != nil && call.Callee != nil {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if isReservedREPLCommandCall(name) {
			return "", false, nil
		}
	}

	if holdsCases(parsed) {
		// A function by cases is a number once every condition is decided.
		parsed = pwReduce(parsed, decideConstants)
		if isPwUndefined(parsed) {
			return UndefinedText, true, nil
		}
		if holdsCases(parsed) {
			return "", false, nil
		}
	}

	prec := decimalPrecisionBits(decimalPlaces)
	eps := epsilonForDecimalPlaces(decimalPlaces, prec)
	if value, handled, err := tryEvaluateNumericComplexSpecialExpr(parsed, decimalPlaces, prec, eps); handled {
		return value, true, err
	}
	value, err := evalNumericExpr(parsed, prec, eps)
	if err != nil {
		if errors.Is(err, errNonNumericExpression) {
			return "", false, nil
		}
		return "", true, err
	}
	return formatFloatDecimal(value, decimalPlaces), true, nil
}

func tryEvaluateNumericComplexSpecialExpr(expr ast.Expr, decimalPlaces int, prec uint, eps *big.Float) (string, bool, error) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil {
		return "", false, nil
	}
	value, handled, err := evalSlaterSpecialComplex128(call, func(arg ast.Expr) (complex128, error) {
		return evalNumericComplexConstExpr(arg, prec, eps)
	})
	if !handled {
		return "", false, nil
	}
	if err != nil {
		return "", true, err
	}
	return formatComplexFloat(value, decimalPlaces), true, nil
}

func evalNumericComplexConstExpr(expr ast.Expr, prec uint, eps *big.Float) (complex128, error) {
	cc, err := evalStandaloneComplexConstExpr(expr)
	if err != nil {
		return 0, err
	}
	re, err := evalNumericExpr(cc.Re, prec, eps)
	if err != nil {
		return 0, err
	}
	im, err := evalNumericExpr(cc.Im, prec, eps)
	if err != nil {
		return 0, err
	}
	re64, _ := re.Float64()
	im64, _ := im.Float64()
	return complex(re64, im64), nil
}

func isReservedREPLCommandCall(name string) bool {
	switch name {
	case "int", "integrate",
		"simplify", "simp",
		"diff",
		"gcd", "xgcd", "lcm",
		"sqf", "factor", "resultant", "disc", "apart",
		"cfeas", "rfeas", "feasibility", "nullstellensatz",
		"defint", "verify", "gosper_sum", "abel_sum", "abel_integral", "inverse_abel", "volterra_convolution", "euler_maclaurin", "stirling", "asymptotic", "laplace", "inverse_laplace", "fourier", "inverse_fourier", "series_radius", "series_radius_coeffs",
		"endpoint_diff3", "midpoint_diff3", "midpoint_diff5", "endpoint_diff5", "second_derivative_midpoint", "richardson_diff",
		"trapezoid_rule", "simpson_rule", "newton_cotes_closed", "newton_cotes_open",
		"composite_trapezoid", "composite_midpoint", "composite_simpson",
		"romberg", "adaptive_quadrature", "gaussian_quadrature", "gaussian_double_integral", "improper_endpoint", "improper_infinite",
		"euler_ivp", "taylor_ivp", "midpoint_ivp", "modified_euler_ivp", "rk4_ivp",
		"rkf45_ivp", "adams_pc_ivp", "adams_pc_variable_ivp", "implicit_trapezoid_ivp", "extrapolation_ivp",
		"aitken_delta2", "fixed_point", "fixed_point_diagnostic", "steffensen", "horner",
		"bisection", "find_root", "newton", "nsolve", "newton_multiple", "schroder_multiple", "estimate_multiplicity", "newton_aitken_multiple", "sturm_sequence", "sturm_count", "sturm_isolate", "real_roots", "descartes_variations", "budan_count", "cauchy_upper_bound", "vincent_isolate", "shaw_traub", "pan_multipoint", "routh_hurwitz", "schur_stability", "bernoulli_root", "qd_roots", "lehmer_schur", "graeffe_square", "graeffe_moduli", "root_radii", "recursive_radius_split", "adams_stop", "oliver_stop", "igarashi_stop", "garwick_stop", "presic_safe_start", "smale_alpha", "alpha_theory", "certify_root", "homotopy_root", "wilf_count", "wilf_isolate", "secant", "false_position", "muller", "laguerre", "bairstow", "jenkins_traub", "nroots", "all_roots", "poly_roots", "durand_kerner", "ehrlich_aberth", "nourein", "nourein_improved", "durand_kerner_improved", "ehrlich_aberth_improved",
		"divided_differences", "lagrange_interp", "lagrange_interp_eval", "neville_interp", "newton_interp", "newton_interp_eval", "newton_forward", "newton_backward", "hermite_interp", "hermite_interp_eval", "natural_cubic_spline", "natural_cubic_spline_eval", "clamped_cubic_spline", "clamped_cubic_spline_eval", "parametric_lagrange", "parametric_lagrange_eval", "parametric_hermite_curve", "parametric_hermite_eval", "bezier_curve", "bezier_curve_eval",
		"iterative_refinement", "jacobi_iteration", "gauss_seidel", "sor", "conjugate_gradient", "preconditioned_conjugate_gradient",
		"gaussian_elimination", "gaussian_elimination_pp", "gaussian_elimination_spp",
		"lu_factorization", "ldlt_factorization", "cholesky_factorization", "crout_tridiagonal", "cond_linear", "distance_singular",
		"fixed_point_system", "newton_system", "broyden", "steepest_descent_system", "continuation_system",
		"linear_bvp_fd", "nonlinear_bvp_fd", "linear_shooting", "nonlinear_shooting",
		"discrete_least_squares", "orthogonal_least_squares", "chebyshev_t", "chebyshev_monic", "chebyshev_economize",
		"pade_approx", "chebyshev_rational_approx",
		"trig_least_squares", "trig_least_squares_discrete",
		"rayleigh_ritz_linear",
		"rayleigh_ritz_cubic_spline",
		"heat_forward", "heat_backward", "crank_nicolson", "wave_equation_fd", "finite_element_pde", "poisson_fd",
		"power_method", "symmetric_power_method", "inverse_power_method", "mu_norm", "system_condition", "root_diagnostics",
		"power_method_aitken", "symmetric_power_method_aitken",
		"householder_tridiagonal", "qr_eigenvalues", "svd",
		"kummer_recurrences", "tricomi_recurrences", "kummer_addition", "tricomi_addition",
		"kummer_multiplication", "tricomi_multiplication",
		"whittaker_m_recurrences", "whittaker_w_recurrences",
		"whittaker_m_addition", "whittaker_w_addition",
		"whittaker_m_multiplication", "whittaker_w_multiplication",
		"abs", "sgn", "sign", "bernoulli_poly":
		return true
	default:
		return false
	}
}

func evalNumericExpr(expr ast.Expr, prec uint, eps *big.Float) (*big.Float, error) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return new(big.Float).SetPrec(prec), nil
		}
		return new(big.Float).SetPrec(prec).SetRat(n.Value), nil

	case *ast.Symbol:
		if n == nil {
			return nil, errNonNumericExpression
		}
		name := strings.ToLower(strings.TrimSpace(n.Name))
		switch name {
		case "pi":
			return piWithPrecision(prec, eps), nil
		case "e":
			return eWithPrecision(prec), nil
		default:
			return nil, errNonNumericExpression
		}

	case *ast.UnaryExpr:
		if n == nil || n.Expr == nil {
			return nil, fmt.Errorf("invalid unary expression")
		}
		v, err := evalNumericExpr(n.Expr, prec, eps)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.UnaryPlus:
			return v, nil
		case ast.UnaryMinus:
			return new(big.Float).SetPrec(prec).Neg(v), nil
		default:
			return nil, fmt.Errorf("unsupported unary operator")
		}

	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return nil, fmt.Errorf("invalid binary expression")
		}
		left, err := evalNumericExpr(n.Left, prec, eps)
		if err != nil {
			return nil, err
		}
		right, err := evalNumericExpr(n.Right, prec, eps)
		if err != nil {
			return nil, err
		}
		out := new(big.Float).SetPrec(prec)
		switch n.Op {
		case ast.BinaryAdd:
			return out.Add(left, right), nil
		case ast.BinarySub:
			return out.Sub(left, right), nil
		case ast.BinaryMul:
			return out.Mul(left, right), nil
		case ast.BinaryDiv:
			if right.Sign() == 0 {
				return nil, fmt.Errorf("division by zero")
			}
			return out.Quo(left, right), nil
		case ast.BinaryPow:
			return evalNumericPow(n.Left, n.Right, left, right, prec, eps)
		default:
			return nil, fmt.Errorf("unsupported binary operator")
		}

	case *ast.CallExpr:
		return evalNumericCall(n, prec, eps)

	default:
		return nil, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func evalNumericPow(baseExpr, expExpr ast.Expr, base, expVal *big.Float, prec uint, eps *big.Float) (*big.Float, error) {
	if rat, ok := evalNumericRat(expExpr); ok && rat != nil {
		if rat.IsInt() {
			i := new(big.Int).Quo(rat.Num(), rat.Denom())
			return powFloatInt(base, i, prec)
		}
		if rat.Cmp(big.NewRat(1, 2)) == 0 {
			if base.Sign() < 0 {
				return nil, fmt.Errorf("sqrt of negative value")
			}
			return new(big.Float).SetPrec(prec).Sqrt(base), nil
		}
		if rat.Cmp(big.NewRat(-1, 2)) == 0 {
			if base.Sign() <= 0 {
				return nil, fmt.Errorf("invalid reciprocal sqrt domain")
			}
			root := new(big.Float).SetPrec(prec).Sqrt(base)
			return new(big.Float).SetPrec(prec).Quo(new(big.Float).SetPrec(prec).SetInt64(1), root), nil
		}
	}

	// Fallback for small integer-like float exponents, e.g. 2.0
	if i64, acc := expVal.Int64(); acc == big.Exact {
		return powFloatInt(base, big.NewInt(i64), prec)
	}

	return nil, fmt.Errorf("numeric evaluation currently supports integer exponents (and ±1/2)")
}

func evalNumericCall(call *ast.CallExpr, prec uint, eps *big.Float) (*big.Float, error) {
	if call == nil || call.Callee == nil {
		return nil, fmt.Errorf("invalid function call")
	}
	if value, handled, err := evalSlaterSpecialFloat64(call, func(expr ast.Expr) (float64, error) {
		v, err := evalNumericExpr(expr, prec, eps)
		if err != nil {
			return 0, err
		}
		out, _ := v.Float64()
		return out, nil
	}); handled {
		if err != nil {
			return nil, err
		}
		return new(big.Float).SetPrec(prec).SetFloat64(value), nil
	}
	if ast.IsRootNumber(call) {
		re, im, err := rootNumberValue(call, prec)
		if err != nil {
			return nil, err
		}
		if im.Sign() != 0 {
			return nil, fmt.Errorf("%s is not real", ast.Format(call))
		}
		return new(big.Float).SetPrec(prec).Set(re), nil
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name == "rootof" {
		// RootOf names an algebraic function of the integration variable, not a number
		// (builder_rootof.go, Ferratica-mjcof): leave it to the symbolic pipeline.
		return nil, errNonNumericExpression
	}
	if len(call.Args) != 1 {
		return nil, fmt.Errorf("function %s requires exactly 1 argument", name)
	}
	arg, err := evalNumericExpr(call.Args[0], prec, eps)
	if err != nil {
		return nil, err
	}

	switch name {
	case "sin":
		return sinBig(arg, prec, eps)
	case "cos":
		return cosBig(arg, prec, eps)
	case "tan":
		return tanBig(arg, prec, eps)
	case "abs", "modulus":
		return absFloat(arg, prec), nil
	case "sgn", "sign":
		switch arg.Sign() {
		case -1:
			return new(big.Float).SetPrec(prec).SetInt64(-1), nil
		case 0:
			return new(big.Float).SetPrec(prec).SetInt64(0), nil
		default:
			return new(big.Float).SetPrec(prec).SetInt64(1), nil
		}
	case "sqrt":
		if arg.Sign() < 0 {
			return nil, fmt.Errorf("sqrt of negative value")
		}
		return new(big.Float).SetPrec(prec).Sqrt(arg), nil
	case "arctan", "atan":
		return atanBig(arg, prec, eps)
	case "arcsin", "asin":
		return asinBig(arg, prec, eps)
	case "arccos", "acos":
		return acosBig(arg, prec, eps)
	case "arcsec", "asec":
		if arg.Sign() == 0 {
			return nil, fmt.Errorf("arcsec domain error: zero argument")
		}
		inv := new(big.Float).SetPrec(prec).Quo(
			new(big.Float).SetPrec(prec).SetInt64(1),
			arg,
		)
		return acosBig(inv, prec, eps)
	case "arccsc", "acsc":
		if arg.Sign() == 0 {
			return nil, fmt.Errorf("arccsc domain error: zero argument")
		}
		inv := new(big.Float).SetPrec(prec).Quo(
			new(big.Float).SetPrec(prec).SetInt64(1),
			arg,
		)
		return asinBig(inv, prec, eps)
	case "bernoulli":
		nRat, ok := evalNumericRat(call.Args[0])
		if !ok || nRat == nil {
			return nil, fmt.Errorf("bernoulli index must be an exact integer expression")
		}
		if !nRat.IsInt() {
			return nil, fmt.Errorf("bernoulli index must be an integer")
		}
		n := nRat.Num()
		if n.Sign() < 0 {
			return nil, fmt.Errorf("bernoulli index must be non-negative")
		}
		if !n.IsInt64() {
			return nil, fmt.Errorf("bernoulli index is too large")
		}
		bn, err := BernoulliNumber(int(n.Int64()))
		if err != nil {
			return nil, err
		}
		return new(big.Float).SetPrec(prec).SetRat(bn), nil
	default:
		return nil, fmt.Errorf("numeric evaluation does not support function %s", name)
	}
}

func decimalPrecisionBits(decimalPlaces int) uint {
	if decimalPlaces < 1 {
		decimalPlaces = 16
	}
	// log2(10) ≈ 3.322; a 4x multiplier + guard bits is conservative.
	return uint(decimalPlaces*4 + 64)
}

func epsilonForDecimalPlaces(decimalPlaces int, prec uint) *big.Float {
	if decimalPlaces < 1 {
		decimalPlaces = 16
	}
	pow := decimalPlaces + 8
	ten := new(big.Float).SetPrec(prec).SetInt64(10)
	eps := new(big.Float).SetPrec(prec).SetInt64(1)
	for i := 0; i < pow; i++ {
		eps.Quo(eps, ten)
	}
	return eps
}

func formatFloatDecimal(v *big.Float, decimalPlaces int) string {
	if decimalPlaces < 0 {
		decimalPlaces = 0
	}
	return new(big.Float).Set(v).Text('f', decimalPlaces)
}

func eWithPrecision(prec uint) *big.Float {
	// Keep this exact enough for argument use in downstream operations.
	eStr := "2.71828182845904523536028747135266249775724709369995"
	v, _, err := big.ParseFloat(eStr, 10, prec, big.ToNearestEven)
	if err != nil {
		return new(big.Float).SetPrec(prec).SetFloat64(2.718281828459045)
	}
	return v
}

func piWithPrecision(prec uint, eps *big.Float) *big.Float {
	one := new(big.Float).SetPrec(prec).SetInt64(1)
	five := new(big.Float).SetPrec(prec).SetInt64(5)
	twoThreeNine := new(big.Float).SetPrec(prec).SetInt64(239)

	x1 := new(big.Float).SetPrec(prec).Quo(one, five)
	x2 := new(big.Float).SetPrec(prec).Quo(one, twoThreeNine)

	a1 := arctanSeries(x1, prec, eps)
	a2 := arctanSeries(x2, prec, eps)

	sixteen := new(big.Float).SetPrec(prec).SetInt64(16)
	four := new(big.Float).SetPrec(prec).SetInt64(4)
	part1 := new(big.Float).SetPrec(prec).Mul(sixteen, a1)
	part2 := new(big.Float).SetPrec(prec).Mul(four, a2)
	return new(big.Float).SetPrec(prec).Sub(part1, part2)
}

func arctanSeries(x *big.Float, prec uint, eps *big.Float) *big.Float {
	x = new(big.Float).SetPrec(prec).Set(x)
	x2 := new(big.Float).SetPrec(prec).Mul(x, x)

	sum := new(big.Float).SetPrec(prec).Set(x)
	termPow := new(big.Float).SetPrec(prec).Set(x)
	sign := int64(-1)

	for n := int64(1); n < 100000; n++ {
		termPow.Mul(termPow, x2) // x^(2n+1)
		den := new(big.Float).SetPrec(prec).SetInt64(2*n + 1)
		term := new(big.Float).SetPrec(prec).Quo(termPow, den)
		if sign < 0 {
			sum.Sub(sum, term)
		} else {
			sum.Add(sum, term)
		}
		if absFloat(term, prec).Cmp(eps) <= 0 {
			break
		}
		sign = -sign
	}
	return sum
}

func sinBig(x *big.Float, prec uint, eps *big.Float) (*big.Float, error) {
	r := reduceAngle(x, prec, eps)
	r2 := new(big.Float).SetPrec(prec).Mul(r, r)

	sum := new(big.Float).SetPrec(prec).Set(r)
	term := new(big.Float).SetPrec(prec).Set(r)

	for n := int64(1); n < 100000; n++ {
		den := new(big.Float).SetPrec(prec).SetInt64((2 * n) * (2*n + 1))
		term.Mul(term, r2)
		term.Quo(term, den)
		term.Neg(term)
		sum.Add(sum, term)
		if absFloat(term, prec).Cmp(eps) <= 0 {
			break
		}
	}
	return sum, nil
}

func cosBig(x *big.Float, prec uint, eps *big.Float) (*big.Float, error) {
	r := reduceAngle(x, prec, eps)
	r2 := new(big.Float).SetPrec(prec).Mul(r, r)

	sum := new(big.Float).SetPrec(prec).SetInt64(1)
	term := new(big.Float).SetPrec(prec).SetInt64(1)

	for n := int64(1); n < 100000; n++ {
		den := new(big.Float).SetPrec(prec).SetInt64((2*n - 1) * (2 * n))
		term.Mul(term, r2)
		term.Quo(term, den)
		term.Neg(term)
		sum.Add(sum, term)
		if absFloat(term, prec).Cmp(eps) <= 0 {
			break
		}
	}
	return sum, nil
}

func tanBig(x *big.Float, prec uint, eps *big.Float) (*big.Float, error) {
	s, err := sinBig(x, prec, eps)
	if err != nil {
		return nil, err
	}
	c, err := cosBig(x, prec, eps)
	if err != nil {
		return nil, err
	}
	if c.Sign() == 0 {
		return nil, fmt.Errorf("tan undefined where cos(arg)=0")
	}
	return new(big.Float).SetPrec(prec).Quo(s, c), nil
}

func atanBig(x *big.Float, prec uint, eps *big.Float) (*big.Float, error) {
	if x == nil {
		return nil, fmt.Errorf("nil arctan input")
	}
	in := new(big.Float).SetPrec(prec).Set(x)
	if in.Sign() == 0 {
		return new(big.Float).SetPrec(prec).SetInt64(0), nil
	}

	one := new(big.Float).SetPrec(prec).SetInt64(1)
	absX := absFloat(in, prec)
	if absX.Cmp(one) > 0 {
		inv := new(big.Float).SetPrec(prec).Quo(one, absX)
		core, err := atanBig(inv, prec, eps)
		if err != nil {
			return nil, err
		}
		halfPi := new(big.Float).SetPrec(prec).Quo(piWithPrecision(prec, eps), new(big.Float).SetPrec(prec).SetInt64(2))
		out := new(big.Float).SetPrec(prec).Sub(halfPi, core)
		if in.Sign() < 0 {
			out.Neg(out)
		}
		return out, nil
	}

	// Fast exact shortcut at x = ±1.
	if absX.Cmp(one) == 0 {
		quarterPi := new(big.Float).SetPrec(prec).Quo(piWithPrecision(prec, eps), new(big.Float).SetPrec(prec).SetInt64(4))
		if in.Sign() < 0 {
			quarterPi.Neg(quarterPi)
		}
		return quarterPi, nil
	}

	y := initialAtanGuess(in, prec)
	for i := 0; i < 80; i++ {
		t, err := tanBig(y, prec, eps)
		if err != nil {
			return nil, err
		}
		// Newton step for tan(y) - x = 0:
		// y_{n+1} = y_n - (tan(y_n)-x)/(1+tan(y_n)^2)
		num := new(big.Float).SetPrec(prec).Sub(t, in)
		t2 := new(big.Float).SetPrec(prec).Mul(t, t)
		den := new(big.Float).SetPrec(prec).Add(new(big.Float).SetPrec(prec).SetInt64(1), t2)
		delta := new(big.Float).SetPrec(prec).Quo(num, den)
		y.Sub(y, delta)
		if absFloat(delta, prec).Cmp(eps) <= 0 {
			break
		}
	}
	return y, nil
}

func initialAtanGuess(x *big.Float, prec uint) *big.Float {
	if x == nil {
		return new(big.Float).SetPrec(prec).SetInt64(0)
	}
	if x64, _ := x.Float64(); !math.IsInf(x64, 0) && !math.IsNaN(x64) {
		return new(big.Float).SetPrec(prec).SetFloat64(math.Atan(x64))
	}
	return new(big.Float).SetPrec(prec).Set(x)
}

func asinBig(x *big.Float, prec uint, eps *big.Float) (*big.Float, error) {
	if x == nil {
		return nil, fmt.Errorf("nil arcsin input")
	}
	in := new(big.Float).SetPrec(prec).Set(x)
	one := new(big.Float).SetPrec(prec).SetInt64(1)
	absX := absFloat(in, prec)
	if absX.Cmp(one) > 0 {
		return nil, fmt.Errorf("arcsin domain error: |x| > 1")
	}
	if absX.Cmp(one) == 0 {
		halfPi := new(big.Float).SetPrec(prec).Quo(piWithPrecision(prec, eps), new(big.Float).SetPrec(prec).SetInt64(2))
		if in.Sign() < 0 {
			halfPi.Neg(halfPi)
		}
		return halfPi, nil
	}
	if in.Sign() == 0 {
		return new(big.Float).SetPrec(prec).SetInt64(0), nil
	}

	// asin(x) = atan(x / sqrt(1-x^2))
	x2 := new(big.Float).SetPrec(prec).Mul(in, in)
	inside := new(big.Float).SetPrec(prec).Sub(one, x2)
	if inside.Sign() < 0 {
		return nil, fmt.Errorf("arcsin domain error: 1-x^2 < 0")
	}
	den := new(big.Float).SetPrec(prec).Sqrt(inside)
	if den.Sign() == 0 {
		halfPi := new(big.Float).SetPrec(prec).Quo(piWithPrecision(prec, eps), new(big.Float).SetPrec(prec).SetInt64(2))
		if in.Sign() < 0 {
			halfPi.Neg(halfPi)
		}
		return halfPi, nil
	}
	ratio := new(big.Float).SetPrec(prec).Quo(in, den)
	return atanBig(ratio, prec, eps)
}

func acosBig(x *big.Float, prec uint, eps *big.Float) (*big.Float, error) {
	if x == nil {
		return nil, fmt.Errorf("nil arccos input")
	}
	in := new(big.Float).SetPrec(prec).Set(x)
	one := new(big.Float).SetPrec(prec).SetInt64(1)
	absX := absFloat(in, prec)
	if absX.Cmp(one) > 0 {
		return nil, fmt.Errorf("arccos domain error: |x| > 1")
	}

	if in.Cmp(one) == 0 {
		return new(big.Float).SetPrec(prec).SetInt64(0), nil
	}
	if in.Cmp(new(big.Float).SetPrec(prec).Neg(one)) == 0 {
		return piWithPrecision(prec, eps), nil
	}

	asin, err := asinBig(in, prec, eps)
	if err != nil {
		return nil, err
	}
	halfPi := new(big.Float).SetPrec(prec).Quo(piWithPrecision(prec, eps), new(big.Float).SetPrec(prec).SetInt64(2))
	return new(big.Float).SetPrec(prec).Sub(halfPi, asin), nil
}

func reduceAngle(x *big.Float, prec uint, eps *big.Float) *big.Float {
	pi := piWithPrecision(prec, eps)
	twoPi := new(big.Float).SetPrec(prec).Mul(pi, new(big.Float).SetPrec(prec).SetInt64(2))

	q := new(big.Float).SetPrec(prec).Quo(x, twoPi)
	k := floorFloatToInt(q)

	kf := new(big.Float).SetPrec(prec).SetInt(k)
	r := new(big.Float).SetPrec(prec).Mul(kf, twoPi)
	r.Sub(new(big.Float).SetPrec(prec).Set(x), r)

	// Shift to [-pi, pi] for faster convergence.
	if r.Cmp(pi) > 0 {
		r.Sub(r, twoPi)
	} else {
		negPi := new(big.Float).SetPrec(prec).Neg(pi)
		if r.Cmp(negPi) < 0 {
			r.Add(r, twoPi)
		}
	}
	return r
}

func floorFloatToInt(x *big.Float) *big.Int {
	i, acc := x.Int(nil) // trunc toward zero
	if i == nil {
		return big.NewInt(0)
	}
	if x.Sign() < 0 && acc != big.Exact {
		i.Sub(i, big.NewInt(1))
	}
	return i
}

func absFloat(v *big.Float, prec uint) *big.Float {
	out := new(big.Float).SetPrec(prec).Set(v)
	if out.Sign() < 0 {
		out.Neg(out)
	}
	return out
}

func powFloatInt(base *big.Float, exp *big.Int, prec uint) (*big.Float, error) {
	if exp == nil {
		return nil, fmt.Errorf("nil exponent")
	}
	if exp.Sign() == 0 {
		return new(big.Float).SetPrec(prec).SetInt64(1), nil
	}

	if exp.Sign() < 0 {
		if base.Sign() == 0 {
			return nil, fmt.Errorf("zero to negative power")
		}
		pos := new(big.Int).Neg(exp)
		pow, err := powFloatInt(base, pos, prec)
		if err != nil {
			return nil, err
		}
		one := new(big.Float).SetPrec(prec).SetInt64(1)
		return new(big.Float).SetPrec(prec).Quo(one, pow), nil
	}

	result := new(big.Float).SetPrec(prec).SetInt64(1)
	factor := new(big.Float).SetPrec(prec).Set(base)
	e := new(big.Int).Set(exp)
	zero := big.NewInt(0)
	one := big.NewInt(1)

	for e.Cmp(zero) > 0 {
		if new(big.Int).And(e, one).Sign() != 0 {
			result.Mul(result, factor)
		}
		e.Rsh(e, 1)
		if e.Cmp(zero) > 0 {
			factor.Mul(factor, factor)
		}
	}
	return result, nil
}
