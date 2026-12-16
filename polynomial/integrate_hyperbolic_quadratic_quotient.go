package polynomial

// (d + e*w)/(a + b*w + c*w^2) with w = sinh(u) or cosh(u), u affine, over symbolic coefficients (RUBI 6.7.1):
//
//	(d+e*sinh(x))/(a+b*sinh(x)+c*sinh(x)^2),   (d+e*cosh(x))/(a+b*cosh(x)+c*cosh(x)^2).
//
// The exact core reads this as a rational function of exp(x) with a quartic denominator over Q(a,b,c,d,e), and
// its log part did not return in 41 minutes. The roots of the quadratic are what the answer needs.
//
// THEOREM. With s^2 = b^2 - 4*a*c, P = e + (2*c*d - b*e)/s and Q = e - (2*c*d - b*e)/s,
//
//	(d + e*w)/(a + b*w + c*w^2) = P/(2*c*w + b - s) + Q/(2*c*w + b + s),
//
// since P*(2*c*w+b+s) + Q*(2*c*w+b-s) = 2*e*(2*c*w+b) + 2*(2*c*d-b*e) = 4*c*(d+e*w), and
// (2*c*w+b-s)*(2*c*w+b+s) = 4*c*(a+b*w+c*w^2). With t = tanh(u/2), so dt = (1-t^2)/2 du, sinh(u) = 2*t/(1-t^2) and
// cosh(u) = (1+t^2)/(1-t^2) (NIST Handbook 4.35.20-4.35.24), for constants A, B:
//
//	int du/(A + B*sinh(u)) = (2/R) * atanh((A*t - B)/R),                         R^2 = A^2 + B^2,
//	int du/(A + B*cosh(u)) = 2/(R1*R2) * atanh(R1*t/R2),                         R1^2 = A - B, R2^2 = A + B.
//
// Both by differentiating: the first has the t-derivative 2*A/(R^2 - (A*t-B)^2) = 2/(A + 2*B*t - A*t^2), the second
// R1*R2/((A+B) - (A-B)*t^2) times 2/(R1*R2). Only the squares of R, R1 and R2 enter, so no branch of those roots
// matters. A polynomial numerator of higher degree, or a numeric quadratic, is the exact core's: this route
// claims only the shape that grinds there. The answer is accepted by the complex-AD certificate against the
// ORIGINAL integrand; a decline is "not handled", never a verdict.

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hyperbolicQuadraticQuotient is the matched shape.
type hyperbolicQuadraticQuotient struct {
	fn      string
	u       string
	slope   string
	a, b, c string
	d, e    string
}

// polyCoefficientsInSymbol returns the coefficients of e as a polynomial of degree at most deg in the symbol w,
// by its Taylor coefficients at 0; ok=false when a higher derivative survives.
func polyCoefficientsInSymbol(e ast.Expr, w string, deg int) ([]string, bool) {
	text := strings.TrimSpace(formatExpr(e))
	out := make([]string, 0, deg+1)
	factorial := int64(1)
	for k := 0; k <= deg+1; k++ {
		if k > 0 {
			factorial *= int64(k)
			d, err := DifferentiateString(text, w)
			if err != nil {
				return nil, false
			}
			text = strings.TrimSpace(d)
		}
		parsed, err := parseStandaloneExpr(text)
		if err != nil || parsed == nil {
			return nil, false
		}
		if k == deg+1 {
			if !radicalStringIsZero(text) {
				return nil, false
			}
			break
		}
		at0 := substituteSymbolAST(parsed, w, itsNum(0))
		coef := ast.NewDiv(at0, itsNum(factorial))
		tidy, okT := itsTidy(coef, w, nil)
		if !okT {
			tidy = strings.TrimSpace(formatExpr(coef))
		}
		out = append(out, tidy)
	}
	return out, true
}

// matchHyperbolicQuadraticQuotient reads the shape with symbolic coefficients and d, e, c all nonzero.
func matchHyperbolicQuadraticQuotient(parsed ast.Expr, variable string) (*hyperbolicQuadraticQuotient, bool) {
	div, ok := parsed.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv || !hasHyperbolicOf(div.Right, variable) {
		return nil, false
	}
	var call *ast.CallExpr
	consistent := true
	var walk func(x ast.Expr)
	walk = func(x ast.Expr) {
		switch n := x.(type) {
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 || !containsVariable(n.Args[0], variable) {
				for _, a := range n.Args {
					walk(a)
				}
				return
			}
			name := strings.ToLower(n.Callee.Name)
			if (name != "sinh" && name != "cosh") || (call != nil && strings.TrimSpace(formatExpr(call)) != strings.TrimSpace(formatExpr(n))) {
				consistent = false
				return
			}
			call = n
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(parsed)
	if !consistent || call == nil {
		return nil, false
	}
	slope, _, affine := invTrigAffine(call.Args[0], variable)
	if !affine {
		return nil, false
	}
	wVar := freshVariableName("W", parsed)
	key := strings.TrimSpace(formatExpr(call))
	num := ddReplace(div.Left, key, ast.NewVar(wVar))
	den := ddReplace(div.Right, key, ast.NewVar(wVar))
	if containsVariable(num, variable) || containsVariable(den, variable) {
		return nil, false
	}
	n, okN := polyCoefficientsInSymbol(num, wVar, 1)
	m, okM := polyCoefficientsInSymbol(den, wVar, 2)
	if !okN || !okM {
		return nil, false
	}
	for _, coef := range []string{n[0], n[1], m[2]} {
		if radicalStringIsZero(coef) {
			return nil, false
		}
	}
	if len(extractSymbolicParams(den, wVar)) == 0 {
		return nil, false
	}
	return &hyperbolicQuadraticQuotient{
		fn:    strings.ToLower(call.Callee.Name),
		u:     strings.TrimSpace(formatExpr(call.Args[0])),
		slope: strings.TrimSpace(formatExpr(slope)),
		a:     m[0], b: m[1], c: m[2], d: n[0], e: n[1],
	}, true
}

// answer is the closed form of the theorem.
func (q *hyperbolicQuadraticQuotient) answer() string {
	s := "sqrt((" + q.b + ")^2-4*(" + q.a + ")*(" + q.c + "))"
	t := "tanh((" + q.u + ")/2)"
	bB := "2*(" + q.c + ")"
	piece := func(a string) string {
		if q.fn == "sinh" {
			r := "sqrt((" + a + ")^2+(" + bB + ")^2)"
			return "(2/" + r + ")*atanh(((" + a + ")*" + t + "-(" + bB + "))/" + r + ")"
		}
		r1 := "sqrt((" + a + ")-(" + bB + "))"
		r2 := "sqrt((" + a + ")+(" + bB + "))"
		return "2/(" + r1 + "*" + r2 + ")*atanh(" + r1 + "*" + t + "/" + r2 + ")"
	}
	delta := "(2*(" + q.c + ")*(" + q.d + ")-(" + q.b + ")*(" + q.e + "))/" + s
	minus := "(" + q.b + ")-" + s
	plus := "(" + q.b + ")+" + s
	return "((" + q.e + ")+" + delta + ")*" + piece(minus) + "/(" + q.slope + ")+((" + q.e + ")-" + delta + ")*" + piece(plus) + "/(" + q.slope + ")"
}

// hyperbolicQuadraticQuotientPreCoreOutcome runs before the exact core. ok=false is "not handled".
func hyperbolicQuadraticQuotientPreCoreOutcome(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	shape, ok := matchHyperbolicQuadraticQuotient(parsed, variable)
	if !ok {
		return nil, false
	}
	answer := normalizeRedundantSymbolParens(shape.answer())
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, false
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	var structured *StructuredTracer
	if opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	reason := fmt.Sprintf("Partial fractions of (d+e*w)/(a+b*w+c*w^2) over the roots of the quadratic, w = %s(%s), then the closed "+
		"forms of int du/(A+B*sinh u) and int du/(A+B*cosh u) in t = tanh(u/2) (NIST Handbook 4.35.20-4.35.24); certified by branch-aware complex AD.",
		shape.fn, shape.u)
	tracePushBoth(structured, user, "Hyperbolic Quadratic Quotient")
	traceAddStepBoth(structured, user, "Candidate", "Certified against the original integrand.", answer)
	appendServiceVerificationTrace(structured, ver)
	if user != nil {
		appendServiceVerificationTrace(user, ver)
	}
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-precore-theorem",
			Method:       "hyperbolic-quadratic-quotient",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result, true
}
