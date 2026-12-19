package polynomial

// (A + B cos u + C sin u)/(a + b cos u + c sin u), u = alpha + beta*x, with symbolic coefficients (RUBI 4.1.6
// rules 18-19; bench H rubi_4_1_6_r18).
//
// MATHEMATICS. With D = a + b cos u + c sin u and D_u = dD/du = c cos u - b sin u, write the numerator as
// N = lambda*D + mu*D_u + nu. Matching the coefficients of cos u, sin u and 1 gives
//
//	lambda*b + mu*c = B,   lambda*c - mu*b = C,   lambda*a + nu = A,
//
// so, for b^2 + c^2 != 0, lambda = (b*B + c*C)/(b^2 + c^2), mu = (c*B - b*C)/(b^2 + c^2), nu = A - a*lambda, and
//
//	INT N/D dx = lambda*x + (mu/beta)*log(D) + nu*INT dx/D.
//
// For the last integral, t = tan(u/2) gives D = ((a - b)t^2 + 2ct + (a + b))/(1 + t^2) and du = 2 dt/(1 + t^2), so
// with w = (a - b)t + c and Delta = b^2 + c^2 - a^2 (the quadratic is ((a - b)t + c)^2 - Delta over a - b),
//
//	INT du/D = INT 2 dt/((a - b)t^2 + 2ct + a + b) = 2 INT dw/(w^2 - Delta) = -(2/sqrt(Delta)) atanh(w/sqrt(Delta)),
//
// valid for a - b != 0 and Delta != 0. For Delta < 0 the same expression is (2/sqrt(-Delta)) arctan(w/sqrt(-Delta)),
// real as well. The rule is RUBI's: INT N/D = lambda*x + mu/beta*log(D) when nu = 0, the condition
// A*(b^2 + c^2) = a*(b*B + c*C) of 4.1.6 #18.
//
// WHY A ROUTE OF ITS OWN. The Weierstrass route returns sums over the roots of two quadratics in its residue z. On the
// set nu = 0, where the bench samples rule 18, one of them has the double root z = 0, and a sum over a repeated root
// has no value the evaluator will compute (rootsum_robust_roots.go declines it by design): the answer was correct
// and could not be checked. Here nu multiplies a function that is finite there.
//
// SCOPE. Only symbolic coefficients or slope (numeric ones keep the Weierstrass route, which adds the branch
// correction that makes its answer continuous across the poles of tan(u/2)). The numerator must have a cos or sin
// term (A/D alone is the reciprocal routes'). When nu is not identically 0, a - b and Delta must not be identically
// 0 (those are rational in t, a different closed form). Every decline is "not handled", never a verdict. The
// answer is accepted only on the complex-AD certificate against the integrand (the route's verify hook).

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// affineSinCosLinear is a + b cos(u) + c sin(u) read off a sum, with u the common argument.
type affineSinCosLinear struct {
	a, b, c string
	arg     ast.Expr
	argText string
}

// readAffineSinCosLinear reads expr as k + p cos(u) + q sin(u) with k, p, q free of the variable. argText, when
// not empty, is the argument u must have.
func readAffineSinCosLinear(expr ast.Expr, variable, argText string) (affineSinCosLinear, bool) {
	out := affineSinCosLinear{a: "0", b: "0", c: "0", argText: argText}
	for _, term := range collectAddTerms(expr) {
		if fn, arg, coeff, ok := matchScaledSinCosTerm(term, variable); ok {
			text := stripOuterParens(formatExpr(arg))
			if out.argText == "" {
				out.argText = text
			}
			if text != out.argText {
				return affineSinCosLinear{}, false
			}
			if out.arg == nil {
				out.arg = arg
			}
			if fn == "cos" {
				out.b = trigSymbolicAdd(out.b, coeff)
			} else {
				out.c = trigSymbolicAdd(out.c, coeff)
			}
			continue
		}
		if !isConstantWrtVar(term, variable) {
			return affineSinCosLinear{}, false
		}
		out.a = trigSymbolicAdd(out.a, cleanSymbolicTerm(formatExpr(term)))
	}
	return out, true
}

// tidyAffineSinCosCoefficient writes a coefficient in lowest terms (itsTidy, an identity of rational functions), or
// as given when that fails.
func tidyAffineSinCosCoefficient(text, variable string) string {
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		return text
	}
	if tidy, ok := itsTidy(parsed, variable, nil); ok && strings.TrimSpace(tidy) != "" {
		return tidy
	}
	return text
}

// tryIntegrateAffineSinCosQuotient is the route described at the top of this file.
func tryIntegrateAffineSinCosQuotient(parsed ast.Expr, variable string) (string, bool) {
	quotient, ok := parsed.(*ast.BinaryExpr)
	if !ok || quotient.Op != ast.BinaryDiv {
		return "", false
	}
	den, ok := readAffineSinCosLinear(quotient.Right, variable, "")
	if !ok || den.arg == nil {
		return "", false
	}
	num, ok := readAffineSinCosLinear(quotient.Left, variable, den.argText)
	if !ok || num.arg == nil {
		return "", false
	}
	slope, ok := extractAffineSlopeExpr(den.arg, variable)
	if !ok {
		return "", false
	}
	beta := formatExpr(slope)
	if !hasSymbolicTrigParameter(num.a, num.b, num.c, den.a, den.b, den.c, beta) {
		return "", false
	}
	p := func(s string) string { return "(" + s + ")" }
	norm := p(den.b) + "^2+" + p(den.c) + "^2"
	if radicalStringIsZero(norm) {
		return "", false
	}
	lambda := tidyAffineSinCosCoefficient(p(p(den.b)+"*"+p(num.b)+"+"+p(den.c)+"*"+p(num.c))+"/"+p(norm), variable)
	mu := tidyAffineSinCosCoefficient(p(p(den.c)+"*"+p(num.b)+"-"+p(den.b)+"*"+p(num.c))+"/"+p(norm), variable)
	nu := tidyAffineSinCosCoefficient(p(num.a)+"-"+p(den.a)+"*"+p(lambda), variable)
	u := p(den.argText)
	var parts []string
	if !radicalStringIsZero(lambda) {
		parts = append(parts, p(lambda)+"*"+variable)
	}
	if !radicalStringIsZero(mu) {
		parts = append(parts, p(mu)+"/"+p(beta)+"*log("+formatExpr(quotient.Right)+")")
	}
	if !radicalStringIsZero(nu) {
		delta := p(den.b) + "^2+" + p(den.c) + "^2-" + p(den.a) + "^2"
		if radicalStringIsZero(p(den.a)+"-"+p(den.b)) || radicalStringIsZero(delta) {
			return "", false
		}
		root := "sqrt(" + delta + ")"
		w := p(den.a) + "-" + p(den.b)
		parts = append(parts, p(nu)+"*(-2)/"+p(p(beta)+"*"+root)+"*atanh(("+p(w)+"*tan("+u+"/2)+"+p(den.c)+")/"+root+")")
	}
	if len(parts) == 0 {
		return "", false
	}
	return normalizeKeptPatternResult(strings.Join(parts, "+")), true
}
