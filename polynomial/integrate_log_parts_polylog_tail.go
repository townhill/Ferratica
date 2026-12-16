package polynomial

// R(x) * log(G) by parts, the remainder finished TERM BY TERM with the logarithm-polylogarithm route (RUBI batch 22,
// round 3, family J4): (d+e*x^2)*arctan(a*x)*log(c*x^n), acot(a*x), and the like.
//
// THE CLASS. A cofactor R free of logarithms (here: a rational function times one inverse function) times one
// logarithm L = log(G) of a symbolic power G = c*x^n, kept AS WRITTEN (the call is an opaque u with D u = D G/G,
// the same on every branch: Corless-Jeffrey, The Unwinding Number, eq. (5)). With V = int R (the pipeline, as a
// nested request),
//
//	int R*L dx = V*L - int V * (D G/G) dx,                                             (by parts)
//
// and the remainder V*(n/x) is a SUM: for R = (d+e*x^2)*arctan(a*x),
//
//	V = A(x)*arctan(a*x) + B(x) + C*log(1+a^2*x^2)        (elementary),
//
// whose pieces over x are elementary except C*log(1+a^2*x^2)/x, which is -(C/2)*Li_2(-a^2*x^2) (NIST Handbook 25.12.1:
// d/dz Li_2(z) = -log(1-z)/z, with z = -a^2*x^2 and dz/z = 2*dx/x). The existing pre-core route
// (integrate_log_power_by_parts.go) hands the whole remainder to the pipeline and declines when ONE term is
// non-elementary; this route integrates the terms separately, each as a nested request, and gives the terms the
// pipeline cannot do to the logarithm-polylogarithm reduction (integrate_log_polylog.go). The assembled answer is
// accepted only after the complex-AD certificate against the ORIGINAL integrand and the real-axis check
// (lpRealAxisAccept). A POST-FAILURE fallback for the outermost request only.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lbptNested integrates text as a nested request with inherited limits; "" when it has no antiderivative.
func lbptNested(text, variable string, params []string, opts *IntegrateOptions) string {
	innerOpts := &IntegrateOptions{
		Params:          append([]string(nil), params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          false,
		DisplayMode:     AlgebraicLogDisplayExplicit,
		nestedWork:      true,
	}
	if opts != nil {
		innerOpts.TimeLimit = opts.TimeLimit
		if adjust := inheritRequestLimits(opts); adjust != nil {
			adjust(innerOpts)
		}
	}
	out, err := IntegrateExpr(text, variable, innerOpts)
	if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
		return ""
	}
	v := normalizeRedundantSymbolParens(normalizeKeptPatternResult(out.Formatted))
	if strings.TrimSpace(v) == "" || isNonElementaryOutputString(v) || strings.Contains(v, UndecidedIntegralText) || answerHasRootSum(v) {
		return ""
	}
	return v
}

// lbptTerm integrates one additive term of the remainder: the pipeline first, then the polylogarithm route.
func lbptTerm(term ast.Expr, variable string, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	text := strings.TrimSpace(formatExpr(term))
	if v := lbptNested(text, variable, params, opts); v != "" {
		if parsed, errs := parser.Parse(v); len(errs) == 0 && parsed != nil {
			return parsed, true
		}
	}
	if inv, ok := lbptInverseCallTerm(term, variable, params, opts); ok {
		return inv, true
	}
	if !lpMentionsLog(term, variable) {
		return nil, false
	}
	if answer, ok := integrateLogPolylogRun(term, variable, params); ok {
		if parsed, errs := parser.Parse(answer); len(errs) == 0 && parsed != nil {
			return parsed, true
		}
	}
	return nil, false
}

// lbptMaxTerms bounds the term-by-term remainder: more terms than this and the route declines.
const lbptMaxTerms = 24

// lbptAddTerms lists the additive terms of e after distributing products and quotients over sums: (A - B)/c gives
// A/c and -B/c, (A + B)*C gives A*C and B*C. The pipeline prints V = int R that way (a sum over a common constant),
// and the remainder is integrated one term at a time. Distribution is an identity, so no term is lost or changed.
// The list is cut off just past lbptMaxTerms, which the caller reads as a decline.
func lbptAddTerms(e ast.Expr) []ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			inner := lbptAddTerms(n.Expr)
			out := make([]ast.Expr, 0, len(inner))
			for _, t := range inner {
				out = append(out, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t})
			}
			return out
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			var out []ast.Expr
			for _, t := range collectAddTerms(n) {
				out = append(out, lbptAddTerms(t)...)
				if len(out) > lbptMaxTerms {
					return out
				}
			}
			return out
		case ast.BinaryDiv:
			num := lbptAddTerms(n.Left)
			if len(num) <= 1 {
				return []ast.Expr{e}
			}
			out := make([]ast.Expr, 0, len(num))
			for _, t := range num {
				out = append(out, ast.NewDiv(t, cloneExprAST(n.Right)))
			}
			return out
		case ast.BinaryMul:
			left, right := lbptAddTerms(n.Left), lbptAddTerms(n.Right)
			if len(left) <= 1 && len(right) <= 1 {
				return []ast.Expr{e}
			}
			if len(left)*len(right) > lbptMaxTerms {
				return make([]ast.Expr, lbptMaxTerms+1)
			}
			out := make([]ast.Expr, 0, len(left)*len(right))
			for _, l := range left {
				for _, r := range right {
					out = append(out, ast.NewMul(cloneExprAST(l), cloneExprAST(r)))
				}
			}
			return out
		}
	}
	return []ast.Expr{e}
}

func lbptAnswer(expr, variable string, parsed ast.Expr, opts *IntegrateOptions) (string, bool) {
	shape, ok := matchLogPowerByParts(parsed, variable)
	if !ok || shape.s != 1 {
		lpbpDebugf("log-parts-polylog-tail: shape declined for %q", expr)
		return "", false
	}
	dlog, ok := lpbpLogDerivative(shape.g, variable)
	if !ok || len(dlog) == 0 {
		return "", false
	}
	params := extractSymbolicParams(parsed, variable)
	vText := lbptNested(strings.TrimSpace(formatExpr(shape.r)), variable, params, opts)
	if vText == "" {
		lpbpDebugf("log-parts-polylog-tail: V = int %s declined", formatExpr(shape.r))
		return "", false
	}
	vAST, errs := parser.Parse(vText)
	if len(errs) > 0 || vAST == nil {
		return "", false
	}
	vTerms := lbptAddTerms(vAST)
	if len(vTerms) == 0 || len(vTerms)*len(dlog) > lbptMaxTerms {
		return "", false
	}
	var rem ast.Expr
	for _, vt := range vTerms {
		for _, d := range dlog {
			piece, ok := lbptTerm(ast.NewMul(cloneExprAST(vt), cloneExprAST(d)), variable, params, opts)
			if !ok {
				lpbpDebugf("log-parts-polylog-tail: remainder term %s declined", formatExpr(vt))
				return "", false
			}
			rem = sfbpAdd(rem, piece)
		}
	}
	// L = a/b + log(G): the constant part has derivative 0, so the by-parts remainder is unchanged
	// (integrate_maxima_b21: the shape a+b*log(c*x^n) with a != 0).
	lText := shape.logKey
	if shape.a != "0" {
		lText = "(" + shape.a + ")+" + shape.logKey
	}
	lAST, errs := parser.Parse(lText)
	if len(errs) > 0 || lAST == nil {
		return "", false
	}
	answer := ast.NewSub(ast.NewMul(vAST, lAST), rem)
	return normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(rewriteNeutralElements(answer)))), true
}

func lbptRun(parsed ast.Expr, expr, variable string, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return lbptAnswer(expr, variable, parsed, opts)
}

// logPartsPolylogTailFallbackOutcome is the post-failure route.
func logPartsPolylogTailFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		lpbpDebugf("log-parts-polylog-tail: nested request")
		return nil, false
	}
	lpbpDebugf("log-parts-polylog-tail: reached for %q", expr)
	if !strings.Contains(strings.ToLower(expr), "log(") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := lbptRun(parsed, expr, variable, opts)
	lpbpDebugf("log-parts-polylog-tail: candidate %v %s", ok, answer)
	if !ok || answer == "" || containsExposedInternalVar(answer, variable) || !containsNamedSpecialFunction(answer) {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "log-parts-polylog-tail not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if real, why := lpRealAxisAccept(expr, answer, variable); !real {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "log-parts-polylog-tail declined on the real axis for %q: %s\n", expr, why)
		}
		return nil, false
	}
	reason := "Integration by parts onto the user's logarithm, kept as written: int R*L = V*L - int V*(D G/G), V = int R. The remainder " +
		"was integrated term by term, the terms beyond the pipeline by logarithms and polylogarithms (NIST Handbook 25.12.1-25.12.2). " +
		"The answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "log-parts-polylog-tail", "Logarithm by Parts with Polylogarithm Tail", reason), true
}
