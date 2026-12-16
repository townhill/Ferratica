package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestReplQuadraticAffinePole(t *testing.T) {
	for _, command := range []string{
		"int(sqrt(3-x-10*x^2)/(2+3*x),x)",
		"int(sqrt(3-x-10*x^2)/(2+3*x),x,trace)",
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
				out, err = polynomial.IntegrateStringWithRenderMode(req.Expr, req.VarName,
					polynomial.AlgebraicLogDisplayExplicit, polynomial.OutputSyntaxText, tracer)
			})
			if err != nil || strings.TrimSpace(out) == "" || polynomial.IsNoElementaryAnswerOutput(out) {
				t.Fatalf("expected elementary primitive: out=%q err=%v", out, err)
			}
		})
	}
}
