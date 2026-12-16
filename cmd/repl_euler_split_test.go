package cmd

import (
	"ferratica/polynomial"
	"testing"
)

func TestReplEulerSplit(t *testing.T) {
	for _, command := range []string{
		"int((c+d*x)^(3/2)*sqrt(a+b*x)/x,x)",
		"int((c+d*x)^(3/2)*sqrt(a+b*x)/x^2,x,trace)",
		"int((c+d*x)^(5/2)*sqrt(a+b*x)/x^2,x)",
	} {
		t.Run(command, func(t *testing.T) {
			req, err := parseIntegralArgsRepl(command)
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
			if err != nil || out == "" || polynomial.IsNoElementaryAnswerOutput(out) {
				t.Fatalf("%s: %v", out, err)
			}
		})
	}
}
