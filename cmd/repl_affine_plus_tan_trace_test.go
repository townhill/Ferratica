package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestExecuteStandaloneCommandRepl_IntTrace_AffinePlusTanDenominatorFastPath(t *testing.T) {
	req, err := parseIntegralArgsRepl("int(1/(2+tan(x)), x, trace)")
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	if !req.EnableTrace || req.Expr != "1/(2+tan(x))" || req.VarName != "x" {
		t.Fatalf("unexpected parsed request: %+v", req)
	}

	var out string
	traceOut := captureStdoutRepl(t, func() {
		tracer := polynomial.NewConsoleTracer()
		out, err = polynomial.IntegrateStringWithRenderMode(
			req.Expr,
			req.VarName,
			polynomial.AlgebraicLogDisplayExplicit,
			polynomial.OutputSyntaxText,
			tracer,
		)
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(out, "log(") {
		t.Fatalf("unexpected output: %q", out)
	}
	if !strings.Contains(traceOut, "Structured Pre-Exact Candidate") {
		t.Fatalf("expected structured pre-exact trace, got:\n%s", traceOut)
	}
	if !strings.Contains(traceOut, "affine hypertangent quotient") {
		t.Fatalf("expected affine tan family explanation, got:\n%s", traceOut)
	}
}
