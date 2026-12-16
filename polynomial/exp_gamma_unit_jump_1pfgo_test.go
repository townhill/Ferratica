package polynomial

// Ferratica-1pfgo: the exp-gamma route wrote int u^m exp(k u^n) du as
// -(1/n) u^(m+1) (-k u^n)^(-s) GAMMA(s, -k u^n). The unit u^(m+1)*(-k*u^n)^(-s) is locally constant, but for
// n > 0 it takes different values for u < 0 and u > 0, and GAMMA(s, 0) = Gamma(s) != 0, so the answer jumps at
// u = 0, where the integrand is analytic (x*exp(x^2+x): -(i/4)*exp(-1/4)*sqrt(pi)*sign(x+1/2), a jump of 0.69i).
// Its derivative is right on both sides, so the complex-AD certificate, which samples off the axis, and a
// real-axis derivative check cannot see it; F(b) - F(a) across the jump is wrong. Under the real-line rule
// (user decision 2026-11-06, bead k0co7) that answer is wrong.
//
// The checks here are on the REAL line, with principal branches and the value from above on a cut (the
// ve7d1Eval convention, review_578c_branch_rewrites_ve7d1_test.go): the derivative on both sides of the jump
// point x0, continuity at x0, and F(b) - F(a) across x0 against Gauss-Legendre quadrature of the integrand.

import (
	"fmt"
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// pfgoEval is ve7d1Eval with bound real parameters and the special functions the exp-gamma route prints:
// sinh, cosh, erf, erfi, Ei, the upper incomplete GAMMA(s, z), Hypergeometric1F1(a, b, z). Every intermediate value is
// snapped, so a negative real is read from above.
func pfgoEval(e ast.Expr, x complex128, params map[string]float64) (complex128, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return complex(f, 0), nil
	case *ast.Symbol:
		if v, ok := params[n.Name]; ok {
			return complex(v, 0), nil
		}
		switch strings.ToLower(n.Name) {
		case "x":
			return x, nil
		case "pi":
			return complex(math.Pi, 0), nil
		case "e":
			return complex(math.E, 0), nil
		}
		return 0, fmt.Errorf("unbound symbol %s", n.Name)
	case *ast.UnaryExpr:
		v, err := pfgoEval(n.Expr, x, params)
		if err != nil || n.Op != ast.UnaryMinus {
			return v, err
		}
		return ve7d1Snap(-v), nil
	case *ast.BinaryExpr:
		l, err := pfgoEval(n.Left, x, params)
		if err != nil {
			return 0, err
		}
		r, err := pfgoEval(n.Right, x, params)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return ve7d1Snap(l + r), nil
		case ast.BinarySub:
			return ve7d1Snap(l - r), nil
		case ast.BinaryMul:
			return ve7d1Snap(l * r), nil
		case ast.BinaryDiv:
			if r == 0 {
				return 0, fmt.Errorf("division by zero")
			}
			return ve7d1Snap(l / r), nil
		case ast.BinaryPow:
			if imag(r) == 0 && real(r) == math.Trunc(real(r)) && math.Abs(real(r)) <= 64 {
				k := int(real(r))
				base, out := l, complex(1, 0)
				if k < 0 {
					base, k = ve7d1Snap(1/l), -k
				}
				for i := 0; i < k; i++ {
					out = ve7d1Snap(out * base)
				}
				return out, nil
			}
			if l == 0 {
				return 0, nil
			}
			return ve7d1Snap(cmplx.Exp(r * cmplx.Log(l))), nil
		}
	case *ast.CallExpr:
		return pfgoEvalCall(n, x, params)
	}
	return 0, fmt.Errorf("unsupported node %T", e)
}

func pfgoEvalCall(n *ast.CallExpr, x complex128, params map[string]float64) (complex128, error) {
	if n.Callee == nil {
		return 0, fmt.Errorf("call without a callee")
	}
	args := make([]complex128, len(n.Args))
	for i, a := range n.Args {
		v, err := pfgoEval(a, x, params)
		if err != nil {
			return 0, err
		}
		args[i] = v
	}
	name := strings.ToLower(n.Callee.Name)
	var v complex128
	ok := true
	switch {
	case len(args) == 2 && isUpperGammaSpelling(n.Callee.Name):
		v, ok = cmplxGammaUpperAnyOrder(real(args[0]), args[1])
	case len(args) == 3 && isKummerMSpelling(name):
		v, ok = cmplxHypergeometricPFQ(args[:1], args[1:2], args[2])
	case len(args) != 1:
		return 0, fmt.Errorf("unsupported call %s/%d", n.Callee.Name, len(args))
	case name == "sqrt":
		v = cmplx.Sqrt(args[0])
	case name == "cbrt":
		v = cmplx.Exp(cmplx.Log(args[0]) / 3) // principal, the repo's reading (cdPowConst)
	case name == "exp":
		v = cmplx.Exp(args[0])
	case name == "sinh":
		v = cmplx.Sinh(args[0])
	case name == "cosh":
		v = cmplx.Cosh(args[0])
	case name == "log" || name == "ln":
		v = cmplx.Log(args[0])
	case name == "erf":
		v, ok = cmplxErf(args[0])
	case name == "erfi":
		v, ok = cmplxErfi(args[0])
	case name == "ei":
		v, ok = cmplxEi(args[0])
	default:
		return 0, fmt.Errorf("unsupported function %s", n.Callee.Name)
	}
	if !ok {
		return 0, fmt.Errorf("%s outside the evaluator's range at %v", n.Callee.Name, args)
	}
	return ve7d1Snap(v), nil
}

func pfgoMustEval(t *testing.T, e ast.Expr, x float64, params map[string]float64) complex128 {
	t.Helper()
	v, err := pfgoEval(e, complex(x, 0), params)
	if err != nil {
		t.Fatalf("evaluating %s at x = %g: %v", formatExpr(e), x, err)
	}
	return v
}

// pfgoGaussLegendre returns the n-point Gauss-Legendre nodes and weights on [-1, 1] (Newton on P_n).
func pfgoGaussLegendre(n int) (nodes, weights []float64) {
	nodes, weights = make([]float64, n), make([]float64, n)
	for i := 0; i < n; i++ {
		z := math.Cos(math.Pi * (float64(i) + 0.75) / (float64(n) + 0.5))
		var dp float64
		for iter := 0; iter < 100; iter++ {
			p0, p1 := 1.0, z
			for k := 2; k <= n; k++ {
				p0, p1 = p1, ((2*float64(k)-1)*z*p1-(float64(k)-1)*p0)/float64(k)
			}
			dp = float64(n) * (z*p1 - p0) / (z*z - 1)
			dz := p1 / dp
			z -= dz
			if math.Abs(dz) < 1e-16 {
				break
			}
		}
		nodes[i], weights[i] = z, 2/((1-z*z)*dp*dp)
	}
	return nodes, weights
}

// pfgoIntegral is int_x0^(x0+side*length) f, by composite Gauss-Legendre in t with x = x0 + side*length*t^4: the
// substitution flattens an algebraic endpoint singularity |x-x0|^alpha, alpha > -1, at the jump point.
func pfgoIntegral(t *testing.T, f ast.Expr, params map[string]float64, x0, side, length float64) complex128 {
	t.Helper()
	const panels, order = 40, 12
	nodes, weights := pfgoGaussLegendre(order)
	var sum complex128
	for p := 0; p < panels; p++ {
		lo, hi := float64(p)/panels, float64(p+1)/panels
		for i := range nodes {
			tt := (lo+hi)/2 + (hi-lo)/2*nodes[i]
			x := x0 + side*length*math.Pow(tt, 4)
			jac := side * length * 4 * math.Pow(tt, 3) * (hi - lo) / 2
			sum += complex(weights[i]*jac, 0) * pfgoMustEval(t, f, x, params)
		}
	}
	return sum
}

// pfgoCase is one integrand with its jump point x0 (the zero of u) and its real parameter values.
type pfgoCase struct {
	integrand string
	params    map[string]float64
	x0        float64
	left      float64 // length of the interval left of x0 for the definite-integral check
	right     float64
}

// pfgoRealLineCheck checks answer on the real line: D(answer) = integrand at points on both sides of x0,
// continuity at x0, and F(x0+right) - F(x0-left) against quadrature. It returns the failures.
func pfgoRealLineCheck(t *testing.T, c pfgoCase, answer string) []string {
	t.Helper()
	f := ve7d1Parse(t, c.integrand)
	a := ve7d1Parse(t, answer)
	var bad []string
	for _, d := range []float64{-0.9 * c.left, -0.3 * c.left, -0.05, 0.05, 0.3 * c.right, 0.9 * c.right} {
		x := c.x0 + d
		const h = 1e-6
		got := (pfgoMustEval(t, a, x+h, c.params) - pfgoMustEval(t, a, x-h, c.params)) / complex(2*h, 0)
		want := pfgoMustEval(t, f, x, c.params)
		if cmplx.Abs(got-want) > 1e-6*math.Max(1, cmplx.Abs(want)) {
			bad = append(bad, fmt.Sprintf("x=%g: D(answer)=%v, integrand=%v", x, got, want))
		}
	}
	const h = 1e-5 // GAMMA(s, z) of the old form is evaluated for |z| > 1e-13 only
	jump := pfgoMustEval(t, a, c.x0+h, c.params) - pfgoMustEval(t, a, c.x0-h, c.params)
	if allowed := 4*h*math.Max(1, cmplx.Abs(pfgoMustEval(t, f, c.x0+h, c.params))) + 1e-9; cmplx.Abs(jump) > allowed {
		bad = append(bad, fmt.Sprintf("jump %v across x0 = %g", jump, c.x0))
	}
	want := pfgoIntegral(t, f, c.params, c.x0, 1, c.right) - pfgoIntegral(t, f, c.params, c.x0, -1, c.left)
	got := pfgoMustEval(t, a, c.x0+c.right, c.params) - pfgoMustEval(t, a, c.x0-c.left, c.params)
	if cmplx.Abs(got-want) > 1e-7*math.Max(1, cmplx.Abs(want)) {
		bad = append(bad, fmt.Sprintf("F(%g) - F(%g) = %v, quadrature %v", c.x0+c.right, c.x0-c.left, got, want))
	}
	return bad
}

// pfgoRouteAnswer is the exp-gamma route's own answer, as expGammaFallbackOutcome formats it before its check.
func pfgoRouteAnswer(t *testing.T, integrand string) string {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	ans, ok := egRun(parsed, "x")
	if !ok {
		t.Fatalf("%s: the exp-gamma route declined", integrand)
	}
	return strings.TrimSpace(formatExpr(newEgCtx("x", parsed).cleanup(ans)))
}

// The exp-gamma route itself, called directly: on the pipeline a later Gaussian route may answer first.
func TestExpGammaAnswersAreContinuousOnTheRealLine_1pfgo(t *testing.T) {
	cases := []pfgoCase{
		{integrand: "x*exp(x^2+x)", x0: -0.5, left: 1, right: 1},
		{integrand: "x*exp(2*x^2-3*x)", x0: 0.75, left: 0.8, right: 0.8},
		{integrand: "exp(x^2+x)*x^3", x0: -0.5, left: 1, right: 1},
		{integrand: "exp(x^3+3*x^2+3*x)", x0: -1, left: 1.2, right: 1},
		{integrand: "exp(-(x-1)^3)*(x+2)", x0: 1, left: 1, right: 1.3},
		{integrand: "2^(x^3)", x0: 0, left: 1.5, right: 1.2},
		{integrand: "x*exp(-x^3)", x0: 0, left: 1, right: 1.5},
		{integrand: "x^2*exp(-2*x^4)", x0: 0, left: 1, right: 1},
		{integrand: "x*exp(x^4)", x0: 0, left: 1, right: 1},
		{integrand: "3^(x^2-2*x)*(x+1)", x0: 1, left: 1.5, right: 1.5},
		{integrand: "2^(x-x^2)*x", x0: 0.5, left: 1.5, right: 1.5},
		{integrand: "x^(1/3)*exp(x^2)", x0: 0, left: 1, right: 1},
		// symbolic coefficients, both signs of the leading one
		{integrand: "x*exp(a+b*x+c*x^2)", params: map[string]float64{"a": 0.3, "b": 1.1, "c": 0.7}, x0: -1.1 / 1.4, left: 1, right: 1},
		{integrand: "x*exp(a+b*x+c*x^2)", params: map[string]float64{"a": -0.2, "b": 0.5, "c": -0.9}, x0: 0.5 / 1.8, left: 1.2, right: 1.2},
		{integrand: "f^(a+b*x^3)*x", params: map[string]float64{"a": 0.4, "b": -0.7, "f": 2.5}, x0: 0, left: 1.2, right: 1.2},
		{integrand: "f^(a+b*x^3)*x", params: map[string]float64{"a": 0.4, "b": 0.6, "f": 2.5}, x0: 0, left: 1.2, right: 1.2},
		{integrand: "(d+e*x)^2*exp(k*(d+e*x)^4)", params: map[string]float64{"d": 0.5, "e": 1.3, "k": -0.8}, x0: -0.5 / 1.3, left: 0.8, right: 0.8},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			answer := pfgoRouteAnswer(t, c.integrand)
			if strings.Contains(answer, "GAMMA(") {
				t.Errorf("answer keeps the upper incomplete Gamma and its jumping unit: %s", answer)
			}
			if _, ok := inverseTrigSubstitutionCheck(c.integrand, answer, "x"); !ok {
				t.Errorf("the route's own check (inverseTrigSubstitutionCheck) does not accept %s", answer)
			}
			for _, b := range pfgoRealLineCheck(t, c, answer) {
				t.Errorf("%s: %s", answer, b)
			}
		})
	}
}

// The order-1/2 terms are written with erf/erfi of a real root when the sign of k is known, never with a nested
// double negation.
func TestExpGammaHalfOrderSpellsTheRealRoot_1pfgo(t *testing.T) {
	for _, c := range []struct{ integrand, fn string }{
		{"x*exp(x^2+x)", "erfi("},
		{"x*exp(1-2*x^2+x)", "erf("},
		{"2^(x-x^2)*x", "erf("},
		{"2^(x^2)*x^2", "erfi("},
		{"x*exp(c*x^2+x)", "erfi("},
	} {
		answer := pfgoRouteAnswer(t, c.integrand)
		if !strings.Contains(answer, c.fn) || (c.fn == "erf(" && strings.Contains(answer, "erfi(")) {
			t.Errorf("%s: want %s...) in %s", c.integrand, c.fn, answer)
		}
		if strings.Contains(answer, "-(-") || strings.Contains(answer, "sqrt(-1)") {
			t.Errorf("%s: unsimplified root in %s", c.integrand, answer)
		}
	}
}

// The old answer of x*exp(x^2+x): its derivative is right on both sides of x = -1/2, and the real-line check
// still refuses it. The check has teeth.
func TestRealLineCheckCatchesTheOldUnitJump_1pfgo(t *testing.T) {
	c := pfgoCase{integrand: "x*exp(x^2+x)", x0: -0.5, left: 1, right: 1}
	old := "exp(x^2 + x)*(1/2) + (exp(-1/4)*(-1/2)*(-1/2)*(x - (-1/2)))/sqrt((-1)*(x - (-1/2))^2)*GAMMA(1/2, (-1)*(x - (-1/2))^2)"
	bad := pfgoRealLineCheck(t, c, old)
	var jump, definite bool
	for _, b := range bad {
		if strings.Contains(b, "D(answer)") {
			t.Errorf("the old answer's derivative was right on each side, the check says: %s", b)
		}
		jump = jump || strings.HasPrefix(b, "jump")
		definite = definite || strings.HasPrefix(b, "F(")
	}
	if !jump || !definite {
		t.Fatalf("the real-line check missed the old answer's jump: %v", bad)
	}
}

// n < 0: the integrand has an essential singularity at u = 0, and the upper form, with its unit, is kept. It is
// the continuous one where the integrand is (exp(-1/x^2) is smooth on the real line): Gamma(1/2, x^(-2)) -> 0
// from both sides. The definite integral across 0 checks it.
func TestExpGammaKeepsTheUpperFormForNegativePowers_1pfgo(t *testing.T) {
	for _, c := range []pfgoCase{
		{integrand: "exp(-1/x^2)", x0: 0, left: 1, right: 1.5},
		{integrand: "x^2*exp(-1/x^2)", x0: 0, left: 1.2, right: 1},
		{integrand: "exp(-2/(x-1)^2)*(x+3)", x0: 1, left: 1, right: 1},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			answer := pfgoRouteAnswer(t, c.integrand)
			if !strings.Contains(answer, "GAMMA(") {
				t.Errorf("the upper form was replaced: %s", answer)
			}
			if _, ok := inverseTrigSubstitutionCheck(c.integrand, answer, "x"); !ok {
				t.Errorf("the route's own check does not accept %s", answer)
			}
			// No sample nearer than eps to the essential singularity: there GAMMA(s, z) has |z| beyond the evaluator.
			f := ve7d1Parse(t, c.integrand)
			a := ve7d1Parse(t, answer)
			const eps = 0.1
			jump := pfgoMustEval(t, a, c.x0+eps, nil) - pfgoMustEval(t, a, c.x0-eps, nil)
			across := pfgoIntegral(t, f, nil, c.x0, 1, eps) - pfgoIntegral(t, f, nil, c.x0, -1, eps)
			if cmplx.Abs(jump-across) > 1e-9 {
				t.Errorf("%s: F(x0+%g) - F(x0-%g) = %v, quadrature %v", answer, eps, eps, jump, across)
			}
			want := pfgoIntegral(t, f, nil, c.x0, 1, c.right) - pfgoIntegral(t, f, nil, c.x0, -1, c.left)
			got := pfgoMustEval(t, a, c.x0+c.right, nil) - pfgoMustEval(t, a, c.x0-c.left, nil)
			if cmplx.Abs(got-want) > 1e-7*math.Max(1, cmplx.Abs(want)) {
				t.Errorf("%s: F(b) - F(a) = %v, quadrature %v", answer, got, want)
			}
		})
	}
}

// Through the public API: whichever route answers, the answer is continuous on the real line.
func TestIntegrateGaussianAndCubicExponentialsAreContinuous_1pfgo(t *testing.T) {
	for _, c := range []pfgoCase{
		{integrand: "x*exp(x^2+x)", x0: -0.5, left: 1, right: 1},
		{integrand: "x*exp(2*x^2-3*x)", x0: 0.75, left: 0.8, right: 0.8},
		{integrand: "exp(x^3+3*x^2+3*x)", x0: -1, left: 1.2, right: 1},
		{integrand: "2^(x^3)", x0: 0, left: 1.5, right: 1.2},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			answer, err := IntegrateString(c.integrand, "x")
			if err != nil {
				t.Fatalf("%v", err)
			}
			if isNonElementaryOutputString(answer) || strings.Contains(answer, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", answer)
			}
			for _, b := range pfgoRealLineCheck(t, c, answer) {
				t.Errorf("%s: %s", answer, b)
			}
		})
	}
}

// The 256-bit evaluator reads erf, erfi (evalExtendedCall, Ferratica-rz05c) and M(a, a+1, w)
// (rootsum_highprec_kummer.go) with exact derivative factors, so the high-precision recheck of the complex-AD
// certificate can resolve their float64 cancellation; the 11/10 copy stays refused and any other M(a, b, w) is
// declined. The symbol pi is read at the working precision (highprec_constants_q83jk_test.go; as float64 pi it left
// sqrt(pi)*erf'(.) off by 1.95e-17, which cancellation in a reduced Gamma answer multiplied past the bound).
func TestHighPrecisionEvaluatorReadsErfAndKummerM_1pfgo(t *testing.T) {
	points := []complex128{complex(0.7, 0.3), complex(-1.1, 0.4), complex(1.3, -0.6), complex(-0.4, -0.8), complex(0.2, 1.1)}
	for _, c := range []struct {
		integrand, answer string
		certified         bool
		bound             float64
	}{
		{"exp(x^2)", "sqrt(pi)/2*erfi(x)", true, 1e-30},
		{"exp(-3*x^2)", "sqrt(pi)/2*erf(sqrt(3)*x)/sqrt(3)", true, 1e-30},
		{"exp(x^3)", "x*Hypergeometric1F1(1/3, 4/3, x^3)", true, 1e-30},
		{"x*exp(-2*x^3)", "x^2/2*Hypergeometric1F1(2/3, 5/3, -2*x^3)", true, 1e-30},
		{"exp(x^2)", "(11/10)*(sqrt(pi)/2*erfi(x))", false, 0},
		{"exp(x^3)", "(11/10)*(x*Hypergeometric1F1(1/3, 4/3, x^3))", false, 0},
	} {
		v := verifyComplexADAtHighPrecision(ve7d1Parse(t, c.answer), ve7d1Parse(t, c.integrand), "x", map[string]complex128{}, points)
		if v.checked != len(points) {
			t.Errorf("%s: %d of %d points evaluated (%v)", c.answer, v.checked, len(points), v.excluded)
			continue
		}
		if (c.certified && v.worst >= c.bound) || (!c.certified && v.worst < 1e-3) {
			t.Errorf("%s against %s: worst 256-bit residual %.3g", c.answer, c.integrand, v.worst)
		}
	}
	v := verifyComplexADAtHighPrecision(ve7d1Parse(t, "Hypergeometric1F1(1/3, 7/3, x)"), ve7d1Parse(t, "x"), "x", map[string]complex128{}, points)
	if v.checked != 0 {
		t.Errorf("M(1/3, 7/3, x) has no elementary derivative factor and must be declined, %d points evaluated", v.checked)
	}
}

// pfgoKummerSeries is M(a, a+1, z) by the big.Float series alone, at a precision that covers its cancellation.
func pfgoKummerSeries(t *testing.T, a float64, z complex128) complex128 {
	t.Helper()
	growth := 1.4427 * cmplx.Abs(z)
	for prec := uint(160 + 2*growth); prec <= pfqMaxPrecision; prec *= 2 {
		sum, lost, ok := pfqSeries([]complex128{complex(a, 0)}, []complex128{complex(a+1, 0)}, z, prec)
		if ok && !sum.isZero() && lost <= float64(prec)-60 {
			return sum.complex128()
		}
	}
	t.Fatalf("series of M(%g, %g, %v) did not converge", a, a+1, z)
	return 0
}

// M(a, a+1, z) at |z| > 30 comes from the incomplete gamma function (special_function_kummer_shifted.go): it
// agrees with the series in every direction, on both sides of the cut of (-z)^(-a) (z on the positive real
// axis, Im z = +0 and -0, where the continued fraction of Gamma(a, -z) is evaluated on its own cut and still
// converges, from the side of Im z), its derivative is Kummer's rule, and |z| = 4000 is answered at once.
func TestKummerShiftedLargeArgumentAgreesWithTheSeries_1pfgo(t *testing.T) {
	zs := []complex128{35, -35, complex(0, 35), complex(0, -35), complex(20, 40), complex(-50, 10), complex(-50, -10),
		complex(0, 100), -300, complex(-120, 250), complex(40, 0), complex(40, math.Copysign(0, -1)), complex(60, 1e-9),
		complex(0, 800), complex(-700, 300), 300, complex(650, 0), complex(650, math.Copysign(0, -1))}
	for _, a := range []float64{1.0 / 3, 2.0 / 3, 0.5, 0.75, -1.0 / 3, 2.5} {
		for _, z := range zs {
			got, ok := cmplxHypergeometricPFQ([]complex128{complex(a, 0)}, []complex128{complex(a+1, 0)}, z)
			if !ok {
				t.Errorf("M(%g, %g, %v) declined", a, a+1, z)
				continue
			}
			want := pfgoKummerSeries(t, a, z)
			if cmplx.Abs(got-want) > 1e-11*cmplx.Abs(want) {
				t.Errorf("M(%g, %g, %v) = %v, series %v", a, a+1, z, got, want)
			}
			val, dz, ok := cmplxHypergeometricPFQDual([]complex128{complex(a, 0)}, []complex128{complex(a+1, 0)}, z)
			shifted := pfgoKummerSeriesShifted(t, a, z)
			if !ok || val != got || cmplx.Abs(dz-shifted) > 1e-10*cmplx.Abs(shifted) {
				t.Errorf("D M(%g, %g, %v) = %v, (a/(a+1)) M(a+1, a+2, z) = %v", a, a+1, z, dz, shifted)
			}
		}
	}
	// Large orders (Codex review of PR #372): the continued fraction is wrong for |w| below the order (it gave
	// Gamma(80, 31) = -7.1e109), Gamma(a) - Gamma(a, w) can cancel, and w^(-a) can underflow. Each case must fall
	// back to the series, never return a wrong value: M(80, 81, -31) = 5.55e-14 had come out 0.35.
	for _, a := range []float64{20, 80, 150} {
		for _, z := range []complex128{-31, 31, complex(0, 40), -100, -300, complex(35, 60), 300} {
			got, ok := cmplxHypergeometricPFQ([]complex128{complex(a, 0)}, []complex128{complex(a+1, 0)}, z)
			if !ok {
				continue // a decline is "not evaluable", never wrong
			}
			if want := pfgoKummerSeries(t, a, z); cmplx.Abs(got-want) > 1e-11*cmplx.Abs(want) {
				t.Errorf("M(%g, %g, %v) = %v, series %v", a, a+1, z, got, want)
			}
			if _, dz, okD := cmplxHypergeometricPFQDual([]complex128{complex(a, 0)}, []complex128{complex(a+1, 0)}, z); okD {
				if shifted := pfgoKummerSeriesShifted(t, a, z); cmplx.Abs(dz-shifted) > 1e-10*cmplx.Abs(shifted) {
					t.Errorf("D M(%g, %g, %v) = %v, series %v", a, a+1, z, dz, shifted)
				}
			}
		}
	}
	// The far sample of the final-answer refuter that timed out e^(e*(c+d*x)^3)*(a+b*x): answered by the identity,
	// not by a 12k-bit series (a path check, not a wall-clock one, so it cannot flake under load).
	far := complex(-4041.9, -457.9)
	got, ok := cmplxHypergeometricPFQ([]complex128{complex(1.0/3, 0)}, []complex128{complex(4.0/3, 0)}, far)
	viaGamma, okG := cmplxKummerShiftedLarge(1.0/3, far)
	if !ok || !okG || got != viaGamma {
		t.Errorf("M(1/3, 4/3, %v) = %v (ok %v), want the incomplete-gamma value %v (ok %v)", far, got, ok, viaGamma, okG)
	}
	// Its leading term: Gamma(1/3, -z) is below e^-4000, so M = (1/3) Gamma(1/3) (-z)^(-1/3).
	if lead := complex(math.Gamma(1.0/3)/3, 0) * cmplx.Pow(-far, complex(-1.0/3, 0)); cmplx.Abs(got-lead) > 1e-14*cmplx.Abs(lead) {
		t.Errorf("M(1/3, 4/3, %v) = %v, leading term %v", far, got, lead)
	}
}

// pfgoKummerSeriesShifted is D_z M(a, a+1, z) = (a/(a+1)) M(a+1, a+2, z) (NIST 16.3.1) by the series.
func pfgoKummerSeriesShifted(t *testing.T, a float64, z complex128) complex128 {
	t.Helper()
	growth := 1.4427 * cmplx.Abs(z)
	for prec := uint(160 + 2*growth); prec <= pfqMaxPrecision; prec *= 2 {
		sum, lost, ok := pfqSeries([]complex128{complex(a+1, 0)}, []complex128{complex(a+2, 0)}, z, prec)
		if ok && !sum.isZero() && lost <= float64(prec)-60 {
			return complex(a/(a+1), 0) * sum.complex128()
		}
	}
	t.Fatalf("series of M(%g, %g, %v) did not converge", a+1, a+2, z)
	return 0
}

// pfgoMonomialAnswer is the monomial-power-exponential route's answer, accepted as the route accepts it.
func pfgoMonomialAnswer(t *testing.T, integrand string) string {
	t.Helper()
	parsed, err := parseStandaloneExpr(integrand)
	if err != nil {
		t.Fatalf("parse %q: %v", integrand, err)
	}
	answer, ok := monomialPowerExponentialAnswer(parsed, "x")
	if !ok {
		t.Fatalf("%s: the monomial-power-exponential route declined", integrand)
	}
	return answer
}

// The same unit sat in the monomial-power-exponential route (Ferratica-496b9): cosh(x^3) was
// -(1/6)x(-x^3)^(-1/3)GAMMA(1/3,-x^3) - (1/6)x(x^3)^(-1/3)GAMMA(1/3,x^3), whose unit x*(-x^3)^(-1/3) is -1 for x < 0
// and exp(-i*pi/3) for x > 0. For numeric n > 0 and s > 0 it now writes exp(phi)*P*x*M(s,s+1,kappa*x^n)/(mu+1).
func TestMonomialPowerExponentialIsContinuousOnTheRealLine_1pfgo(t *testing.T) {
	for _, c := range []pfgoCase{
		{integrand: "cosh(x^3)", x0: 0, left: 1.2, right: 1.2},
		{integrand: "cosh(a+b*x^3)", params: map[string]float64{"a": 0.3, "b": -0.8}, x0: 0, left: 1.2, right: 1.2},
		{integrand: "x*sinh(b*x^3)^2", params: map[string]float64{"b": 0.7}, x0: 0, left: 1.1, right: 1.1},
		{integrand: "x^2*cosh(x^5)", x0: 0, left: 1, right: 1},
		{integrand: "x*cosh(x^4)", x0: 0, left: 1, right: 1},
		{integrand: "x^(3/2)*exp(x^2)*cosh(x^2)", x0: 0, left: 1, right: 1},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			answer := pfgoMonomialAnswer(t, c.integrand)
			if strings.Contains(answer, "GAMMA(") {
				t.Errorf("answer keeps the upper incomplete Gamma and its jumping unit: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(c.integrand, answer, "x"); !v.Certifies() {
				t.Errorf("the route's check does not certify %s: %+v", answer, v)
			}
			for _, b := range pfgoRealLineCheck(t, c, answer) {
				t.Errorf("%s: %s", answer, b)
			}
		})
	}
	// Through the public API.
	answer, err := IntegrateString("cosh(x^3)", "x")
	if err != nil || strings.Contains(answer, "GAMMA(") || strings.Contains(answer, UndecidedIntegralText) {
		t.Fatalf("cosh(x^3): %q (%v)", answer, err)
	}
	for _, b := range pfgoRealLineCheck(t, pfgoCase{integrand: "cosh(x^3)", x0: 0, left: 1.2, right: 1.2}, answer) {
		t.Errorf("public cosh(x^3) = %s: %s", answer, b)
	}
}

// Where the integrand itself is singular or on a cut at x = 0 the route keeps the upper form: symbolic n or
// power, n < 0, and s <= 0 (a non-integrable pole).
func TestMonomialPowerExponentialKeepsTheUpperForm_1pfgo(t *testing.T) {
	for _, integrand := range []string{"(e*x)^m*cosh(a+b*x^3)", "cosh(a+b*x^n)", "sinh(a+b/x^2)/x^6", "x^(-4)*cosh(x^3)"} {
		if answer := pfgoMonomialAnswer(t, integrand); !strings.Contains(answer, "GAMMA(") || strings.Contains(answer, "Hypergeometric1F1") {
			t.Errorf("%s: want the upper form, got %s", integrand, answer)
		}
	}
}
