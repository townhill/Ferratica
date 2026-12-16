package cmd

import (
	"ferratica/polynomial"
	"strings"
	"testing"
)

func TestReplHyperbolicMixedRadicals(t *testing.T) {
	for _, tc := range []struct {
		command string
		// allowErr is a core limitation that this row may report instead of an answer.
		allowErr string
	}{
		{command: "int(sinh(x)^2*sinh(2*x)/(1-sinh(x)^2)^(3/2),x)"},
		// Ferratica-23vv: the answer this row used to get from mixed-hyperbolic-carrier-substitution
		// (1/sqrt(2*tanh(x)) + 1/6*arctan(1/2*sqrt(2*tanh(x))) + ...) is off by a sign at x = 1.1+3i and
		// -1.2-3i (relative error 2 by principal-branch complex AD, confirmed independently), so the
		// refutation veto withholds it and the exact core then reports its hyperbolic-rewrite limitation.
		// The REPL must not crash or claim non-elementarity; whether a refuted answer can ship is pinned in
		// polynomial.TestHyperbolicMixedCarrierReported. A correct answer is tracked in Ferratica-cllv.
		{command: "int(cosh(x)*(-cosh(2*x)+tanh(x))/((sinh(x)^2+sinh(2*x))*sqrt(sinh(2*x))),x,trace)",
			allowErr: "hyperbolic trig rewrite via exp is only supported with no existing extensions"},
	} {
		tc := tc
		t.Run(tc.command, func(t *testing.T) {
			req, err := parseIntegralArgsRepl(tc.command)
			if err != nil {
				t.Fatal(err)
			}
			var out string
			captureStdoutRepl(t, func() {
				var tracer polynomial.Tracer = polynomial.NoOpTracer{}
				if req.EnableTrace {
					tracer = polynomial.NewConsoleTracer()
				}
				out, err = polynomial.IntegrateStringWithRenderMode(req.Expr, req.VarName, polynomial.AlgebraicLogDisplayExplicit, polynomial.OutputSyntaxText, tracer)
			})
			if err != nil && tc.allowErr != "" && strings.Contains(err.Error(), tc.allowErr) {
				return
			}
			if err != nil || out == "" || polynomial.IsNoElementaryAnswerOutput(out) {
				t.Fatalf("%s: %v", out, err)
			}
		})
	}
}
