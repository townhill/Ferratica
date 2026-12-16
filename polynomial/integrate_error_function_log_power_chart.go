package polynomial

// x^M times error functions of d*(a + b*log(c*x^n)), by the logarithmic chart (RUBI 8.1, batch 19:
// x^2*erf(d*(a+b*log(c*x^n))), (e*x)^m*erfi(d*(a+b*log(c*x^n))), ...; Ferratica-rz05c).
// Post-failure route, outermost request only.
//
// MATHEMATICS. The chart is that of integrate_hyperbolic_log_power_chart.go: with g(x) = C*x^k, w = log g(x)
// and lam = (M+1)/k,
//
//	int x^M * H(w) dx = R * int exp(lam*w) * H(w)/k dw,   R = x^(M+1)/exp(lam*log g(x)),
//
// where R is locally constant in x (D log g = k/x) and is kept as that explicit ratio, because its value
// depends on the branch of log g (Corless-Jeffrey 1996, eq. 5). For H an error function of an affine function
// of w the image is exp(lam*w)*erf(d*(a+b*w)), which the pipeline integrates by parts into a second error
// function with a completed square (DLMF 7.2.1 for the derivative). The answer is written back by
// w -> log g(x) and accepted only by the check against the ORIGINAL integrand; a decline is "not handled",
// never a verdict.

import (
	"fmt"
	"os"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func init() {
	rotationRouteFuncNames = append(rotationRouteFuncNames, runtime.FuncForPC(reflect.ValueOf(errorFunctionLogPowerChartFallbackOutcome).Pointer()).Name())
}

// hasErrorFunctionOfLog reports an erf, erfc or erfi call whose argument carries a logarithm of the variable.
func hasErrorFunctionOfLog(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
			case "erf", "erfc", "erfi":
				if sfbpHasLogOfVariable(n.Args[0], variable) {
					return true
				}
			}
		}
		for _, a := range n.Args {
			if hasErrorFunctionOfLog(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return hasErrorFunctionOfLog(n.Left, variable) || hasErrorFunctionOfLog(n.Right, variable)
	case *ast.UnaryExpr:
		return hasErrorFunctionOfLog(n.Expr, variable)
	}
	return false
}

func errorFunctionLogPowerChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !hasErrorFunctionOfLog(parsed, variable) {
		return nil, false
	}
	image, ratio, w, logCall, ok := hyperbolicLogPowerImage(parsed, variable)
	if !ok {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	// The by-parts engine first: it is the route that answers the image, and asked directly it returns the
	// second error function in the integrand's own spelling. The whole pipeline only if it declines.
	text, ok := sfbpRun(image, w, params)
	if !ok {
		text, ok = postFailureFormula(integrateInnerOutcome(sfbpKey(image), w, params))
	}
	if !ok || answerHasRootSum(text) {
		return nil, false
	}
	ans := mustParseOrNil(text)
	if ans == nil {
		return nil, false
	}
	answer := strings.TrimSpace(formatExpr(ast.NewMul(ratio, substituteSymbolAST(ans, w, logCall))))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "error-function-log-power-chart not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "w = log(c*x^n), x^(M+1) = exp(lam*w) up to a locally constant factor with lam = (M+1)/k: the integrand becomes " +
		"exp(lam*w) times error functions of an affine function of w, integrated by parts into an error function with a " +
		"completed square; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "error-function-log-power-chart", "Error-Function Logarithmic Power Chart", reason), true
}
