package polynomial

// R(x^r) * (a + b*log(c*x^n)) dx/x with a symbolic exponent r (RUBI batch 21, Maxima 3.1):
//
//	(d+e*x^r)^(5/2)*(a+b*log(c*x^n))/x,   (a+b*log(c*x^n))/(x*(d+e*x^r)^(3/2)).
//
// THE CHART. With t = x^r (r free of x, symbolic), dt = r*x^(r-1) dx, so f(x) dx = f(x)*x/(r*t) dt and the
// integrand becomes a function of t alone: every power of x inside a call is a power of t (x^q = t^(q/r) as
// values, principal powers, for the exponents the reader accepts). A logarithm u = log(c*x^n) has no reading
// in t; it travels as the placeholder log(j*t^(n/r)), which has the derivative (n/r)/t = D_t u (since
// x*D_x u = n and dx/dt = x/(r*t)), and the reduction uses a symbol only through its derivative, so the
// answer in t with each placeholder replaced by the USER's call u is an antiderivative on every branch
// (lpCarryMonomialLogs; the same device integrateLogPolylogAnswer applies to rational t-images). u itself
// is never rewritten: log(c*x^n) = log(c) + n*log(x) holds only up to a locally constant term
// (Corless-Jeffrey, The Unwinding Number, eq. (5), Thm 1).
//
// THE t-INTEGRAL. The image is R(t)*(a + b*L) with R algebraic over one radical of a LINEAR form
// (d+e*t)^(k/2); the logarithm-by-parts route lbptAnswer (integrate_log_parts_polylog_tail.go) integrates it:
// V = int R dt elementary (nested request), the remainder V*(D L) term by term, the atanh/log terms over x by
// the logarithm-polylogarithm engine (NIST Handbook 25.12.1-25.12.2). The substitution t -> x^r is then undone;
// the answer is certified against the ORIGINAL integrand by complex AD and on the real axis. A POST-FAILURE
// fallback for the outermost request only; a decline is "not handled".

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func lbrAnswer(parsed ast.Expr, expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	work := cloneExprAST(parsed)
	shape, okS := matchLogPowerByParts(work, variable)
	if !okS || shape.s != 1 {
		lpDebug("log-binomial-power: not R*(a+b*log(c*x^n))")
		return "", false
	}
	logAST, errs := parser.Parse(shape.logKey)
	if len(errs) > 0 || logAST == nil {
		return "", false
	}
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	cands := lpExponentCandidates(work, variable)
	lpDebug("log-binomial-power: %d exponent candidates", len(cands))
	for _, n := range cands {
		t := freshVariableName("tlbr", work)
		ph, placeholders := lpCarryMonomialLogs(logAST, variable, t, n, eng)
		merged := lpMergeXPowers(eng.tidy(ast.NewMul(cloneExprAST(shape.r), ast.NewVar(variable))), variable, eng)
		g, ok := lpToPower(merged, variable, t, n, eng)
		if !ok || len(placeholders) != 1 {
			lpDebug("log-binomial-power: lpToPower declined %s", formatExpr(merged))
			continue
		}
		rImage := eng.tidy(ast.NewDiv(g, ast.NewMul(cloneExprAST(n), ast.NewVar(t))))
		lText := cloneExprAST(ph)
		if shape.a != "0" {
			aAST, errA := parser.Parse("(" + shape.a + ")")
			if errA != nil || len(errA) > 0 || aAST == nil {
				continue
			}
			lText = ast.NewAdd(aAST, lText)
		}
		imageAST, errs := parser.Parse(strings.TrimSpace(formatExpr(ast.NewMul(rImage, lText))))
		if len(errs) > 0 || imageAST == nil {
			continue
		}
		answer, okA := lbptRun(imageAST, strings.TrimSpace(formatExpr(imageAST)), t, opts)
		if !okA {
			lpDebug("log-binomial-power: by-parts declined on %s", formatExpr(imageAST))
			continue
		}
		ansAST, errs := parser.Parse(answer)
		if len(errs) > 0 || ansAST == nil {
			continue
		}
		for key, call := range placeholders {
			ansAST = sfbpReplaceSubexpr(ansAST, key, cloneExprAST(call))
		}
		total := substituteSymbolAST(ansAST, t, ast.NewPower(ast.NewVar(variable), cloneExprAST(n)))
		if containsVariable(total, t) {
			continue
		}
		return strings.TrimSpace(formatExpr(total)), true
	}
	return "", false
}

// logBinomialPowerFallbackOutcome is the post-failure route; see the file comment.
func logBinomialPowerFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	if !strings.Contains(strings.ToLower(expr), "log(") {
		return nil, false
	}
	reason := "Substitution t = x^r (the user's logarithm carried as a placeholder with its own derivative), integration by parts onto the logarithm in t, the remainder by logarithms and polylogarithms (NIST Handbook 25.12.1-25.12.2). " +
		"The answer was checked against the original integrand by complex AD and on the real axis."
	run := func(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
		defer func() {
			if r := recover(); r != nil {
				answer, ok = "", false
			}
		}()
		return lbrAnswer(parsed, expr, variable, params, opts)
	}
	out, ok := lpRouteOutcome(expr, variable, failed, opts, user, "log-binomial-power", run, "log-binomial-power", "Logarithm over a Binomial Power", reason)
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" && !ok {
		fmt.Fprintf(os.Stderr, "log-binomial-power: no answer for %q\n", expr)
	}
	return out, ok
}
