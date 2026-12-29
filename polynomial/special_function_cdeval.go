package polynomial

// Forward-mode complex differentiation of the special functions of RUBI chapter 8 (values in
// special_function_values.go). Every derivative rule is the defining one, so a check through cdEval
// is independent of the routes that produced an answer:
//
//	D E_n(z) = -E_(n-1)(z)                 (NIST 8.19.13)
//	D Gamma(s, z) = -z^(s-1) exp(-z)       (NIST 8.8.13)
//	D psi^(n)(z) = psi^(n+1)(z)            psi^(-1) = lnGamma
//	D zeta(s, z) = -s zeta(s+1, z)         (NIST 25.11.17)
//	D W(z) = W(z)/(z (1 + W(z)))           (NIST 4.13.4)
//	D li(z) = 1/ln(z)                      li(z) = Ei(ln z), NIST 6.2.8
//
// The dilogarithm, Clausen's Cl_2 and E(phi | m) are in special_function_dilog_elliptic.go.
//
// Spelling. RUBI's GAMMA(s, z) and Mathematica's Gamma[s, z] are the UPPER incomplete function, as in the
// standard notation where capital Gamma is upper and small gamma is lower; only the exact lower-case
// gamma(s, z) keeps the repo's lower-incomplete reading (builder_special.go, buildGammaLower).

import (
	"math"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// isUpperGammaSpelling reports a capitalized Gamma callee.
func isUpperGammaSpelling(name string) bool {
	return name == "GAMMA" || name == "Gamma"
}

// cdConstantRealOrder evaluates a function's order, which must be a constant real.
func cdConstantRealOrder(e ast.Expr, variable string, env map[string]complex128) (float64, error) {
	order, err := cdEval(e, variable, env)
	if err != nil {
		return 0, err
	}
	if order.d != 0 || math.Abs(imag(order.v)) > 1e-15 {
		return 0, cdUndefined{"special function order is not a real constant"}
	}
	return real(order.v), nil
}

// cdConstantComplex evaluates a function's order or parameter, which must be a constant (derivative 0), as a
// complex number.
func cdConstantComplex(e ast.Expr, variable string, env map[string]complex128) (complex128, error) {
	order, err := cdEval(e, variable, env)
	if err != nil {
		return 0, err
	}
	if order.d != 0 {
		return 0, cdUndefined{"special function parameter is not a constant"}
	}
	return order.v, nil
}

// cdConstantIntegerOrder evaluates a function's order, which must be a constant integer.
func cdConstantIntegerOrder(e ast.Expr, variable string, env map[string]complex128) (int, error) {
	s, err := cdConstantRealOrder(e, variable, env)
	if err != nil {
		return 0, err
	}
	if math.Abs(s-math.Round(s)) > 1e-12 {
		return 0, cdUndefined{"special function order is not an integer"}
	}
	return int(math.Round(s)), nil
}

// cdEvalSpecialCall evaluates the calls of this file; handled is false for every other call.
func cdEvalSpecialCall(n *ast.CallExpr, variable string, env map[string]complex128) (out cdual, handled bool, err error) {
	if n.Callee == nil {
		return cdual{}, false, nil
	}
	name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
	switch len(n.Args) {
	case 2:
		switch {
		case name == "ei":
			out, err = cdEvalExpIntEAnyOrder(n, variable, env)
		case isUpperGammaSpelling(n.Callee.Name):
			out, err = cdEvalGammaUpper(n, variable, env)
		case name == "psi" || name == "polygamma":
			out, err = cdEvalPolyGamma(n, variable, env)
		case name == "zeta":
			out, err = cdEvalHurwitzZeta(n, variable, env)
		case name == "polylog" || name == "polylogarithm":
			out, err = cdEvalPolyLog(n, variable, env)
		case name == "elliptic_e" || name == "elliptice":
			out, err = cdEvalEllipticE(n, variable, env)
		case name == "elliptic_f" || name == "ellipticf":
			out, err = cdEvalEllipticF(n, variable, env)
		default:
			return cdual{}, false, nil
		}
		return out, true, err
	case 3:
		if _, _, _, isPFQ := pfqCallLists(n); isPFQ {
			out, err = cdEvalHypergeometricPFQ(n, variable, env)
			return out, true, err
		}
		if name == "hypergeometric1f1" || name == "hyp1f1" || name == "kummerm" {
			out, err = cdEvalKummerM(n, variable, env)
			return out, true, err
		}
		if name != "elliptic_pi" && name != "ellipticpi" {
			return cdual{}, false, nil
		}
		out, err = cdEvalEllipticPi(n, variable, env)
		return out, true, err
	case 1:
		var compute func(cdual) (cdual, error)
		switch name {
		case "asech", "arcsech", "arsech", "acsch", "arccsch", "arcsch":
			compute = func(u cdual) (cdual, error) { return cmplxReciprocalInverseHyperbolic(name, u) }
		case "lngamma", "loggamma":
			compute = cdLogGammaOf
		case "digamma":
			compute = cdDigammaOf
		case "psi":
			compute = cdDigammaOf
		case "lambertw", "lambert_w", "productlog":
			compute = cdLambertWOf
		case "li":
			compute = cdLogIntegralOf
		case "gamma":
			compute = cdGammaOf
		case "factorial":
			compute = cdFactorialOf
		case "li2", "li_2", "dilog", "dilogarithm":
			compute = cdDilogOf
		case "cl2", "cl_2", "clausen2", "clausen":
			compute = cdClausen2Of
		default:
			return cdual{}, false, nil
		}
		u, err := cdEval(n.Args[0], variable, env)
		if err != nil {
			return cdual{}, true, err
		}
		out, err = compute(u)
		return out, true, err
	}
	return cdual{}, false, nil
}

func cdEvalExpIntE(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	order, err := cdConstantIntegerOrder(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	z, err := cdEval(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxExpIntE(order, z.v)
	if !ok {
		return cdual{}, cdUndefined{"E_n outside the evaluator's range"}
	}
	below, ok := cmplxExpIntE(order-1, z.v)
	if !ok {
		return cdual{}, cdUndefined{"E_n outside the evaluator's range"}
	}
	return cdual{val, -below * z.d}, nil
}

func cdEvalGammaUpper(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	s, err := cdConstantRealOrder(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	z, err := cdEval(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxGammaUpperAnyOrder(s, z.v)
	if !ok {
		return cdual{}, cdUndefined{"incomplete gamma outside the evaluator's range"}
	}
	return cdual{val, -cmplx.Pow(z.v, complex(s-1, 0)) * cmplx.Exp(-z.v) * z.d}, nil
}

func cdEvalPolyGamma(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	order, err := cdConstantIntegerOrder(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	z, err := cdEval(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxPolyGammaAnyOrder(order, z.v)
	if !ok {
		return cdual{}, cdUndefined{"polygamma outside the evaluator's range"}
	}
	above, ok := cmplxPolyGammaAnyOrder(order+1, z.v)
	if !ok {
		return cdual{}, cdUndefined{"polygamma outside the evaluator's range"}
	}
	return cdual{val, above * z.d}, nil
}

func cdEvalHurwitzZeta(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	s, err := cdEval(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	if s.d != 0 {
		return cdual{}, cdUndefined{"zeta order depends on the variable"}
	}
	z, err := cdEval(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxHurwitzZeta(s.v, z.v)
	if !ok {
		return cdual{}, cdUndefined{"zeta outside the evaluator's range"}
	}
	above, ok := cmplxHurwitzZeta(s.v+1, z.v)
	if !ok {
		return cdual{}, cdUndefined{"zeta outside the evaluator's range"}
	}
	return cdual{val, -s.v * above * z.d}, nil
}

func cdLogGammaOf(u cdual) (cdual, error) {
	val, ok := cmplxLogGamma(u.v)
	if !ok {
		return cdual{}, cdUndefined{"lnGamma at a pole"}
	}
	psi, ok := cmplxPolyGamma(0, u.v)
	if !ok {
		return cdual{}, cdUndefined{"digamma at a pole"}
	}
	return cdual{val, psi * u.d}, nil
}

func cdDigammaOf(u cdual) (cdual, error) {
	val, ok := cmplxPolyGamma(0, u.v)
	if !ok {
		return cdual{}, cdUndefined{"digamma at a pole"}
	}
	above, ok := cmplxPolyGamma(1, u.v)
	if !ok {
		return cdual{}, cdUndefined{"trigamma at a pole"}
	}
	return cdual{val, above * u.d}, nil
}

func cdGammaOf(u cdual) (cdual, error) {
	val, ok := cmplxGammaFunction(u.v)
	if !ok {
		return cdual{}, cdUndefined{"Gamma at a pole"}
	}
	psi, ok := cmplxPolyGamma(0, u.v)
	if !ok {
		return cdual{}, cdUndefined{"digamma at a pole"}
	}
	return cdual{val, val * psi * u.d}, nil
}

// cdFactorialOf is Factorial(u) = Gamma(1+u): n! = Gamma(n+1) (NIST 5.4.1), extended to complex u by that
// formula, which is Mathematica's (and so RUBI's) definition of Factorial off the integers. Its derivative is
// Gamma(1+u)*psi(1+u)*D(u) (NIST 5.2.2).
func cdFactorialOf(u cdual) (cdual, error) {
	return cdGammaOf(cdual{u.v + 1, u.d})
}

func cdLambertWOf(u cdual) (cdual, error) {
	w, ok := cmplxLambertW(u.v)
	if !ok {
		return cdual{}, cdUndefined{"LambertW outside the evaluator's range"}
	}
	if cmplx.Abs(u.v) < 1e-13 {
		return cdual{w, u.d}, nil
	}
	if cmplx.Abs(1+w) < 1e-10 {
		return cdual{}, cdUndefined{"LambertW at its branch point"}
	}
	return cdual{w, w / (u.v * (1 + w)) * u.d}, nil
}

func cdLogIntegralOf(u cdual) (cdual, error) {
	if cmplx.Abs(u.v) < 1e-13 {
		return cdual{}, cdUndefined{"li at zero"}
	}
	l := cmplx.Log(u.v)
	if cmplx.Abs(l) < 1e-13 {
		return cdual{}, cdUndefined{"li at one"}
	}
	val, ok := cmplxEi(l)
	if !ok {
		return cdual{}, cdUndefined{"li outside the evaluator's range"}
	}
	return cdual{val, u.d / l}, nil
}
