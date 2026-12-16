package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func TestExactAdditiveQuotientCancellationReportedRadicalSum(t *testing.T) {
	expr := "1/2*(sqrt(x)*sqrt(1+x)+sqrt(x)*sqrt(2+x)+sqrt(1+x)*sqrt(2+x))/(sqrt(x)*sqrt(1+x)*sqrt(2+x))"
	got := integrateExactCancellationWithin(t, expr, 10*time.Second)
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected an elementary primitive, got %q", got)
	}
	if !derivativeMatchesIntegrandNumeric(t, got, expr, "x") {
		t.Fatalf("primitive does not differentiate back to integrand: %q", got)
	}
	for _, want := range []string{"sqrt(x)", "sqrt(x + 1)", "sqrt(x + 2)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("primitive %q does not contain expected term %q", got, want)
		}
	}
}

func TestExactAdditiveQuotientCancellationFamily(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{
			name: "two shifted radicals",
			expr: "(sqrt(x)*sqrt(x+1)+sqrt(x)*sqrt(x+3))/(sqrt(x)*sqrt(x+1)*sqrt(x+3))",
		},
		{
			name: "subtraction and reordered factors",
			expr: "(sqrt(x+2)*sqrt(x)-sqrt(x+1)*sqrt(x))/(sqrt(x+2)*sqrt(x+1)*sqrt(x))",
		},
		{
			name: "fractional power spelling",
			expr: "((x)^(1/2)*(x+1)^(1/2)+(x)^(1/2)*(x+4)^(1/2))/((x)^(1/2)*(x+1)^(1/2)*(x+4)^(1/2))",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got := integrateExactCancellationWithin(t, tc.expr, 10*time.Second)
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.expr, got)
			}
			if !derivativeMatchesIntegrandNumeric(t, got, tc.expr, "x") {
				t.Fatalf("primitive does not differentiate back to %q: %q", tc.expr, got)
			}
		})
	}
}

func TestExactAdditiveQuotientCancellationSymbolicAffineFamily(t *testing.T) {
	expr := "(sqrt(a+b*x)*sqrt(c+d*x)+sqrt(a+b*x)*sqrt(p+q*x))/(sqrt(a+b*x)*sqrt(c+d*x)*sqrt(p+q*x))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	rewritten := rewriteExactAdditiveQuotientCancellation(parsed)
	if formatExpr(rewritten) == formatExpr(parsed) {
		t.Fatalf("expected exact symbolic factor cancellation, got unchanged %q", formatExpr(rewritten))
	}
	if got := countSqrtCalls(rewritten); got != 2 {
		t.Fatalf("expected two independent reciprocal radicals after cancellation, got %d in %q", got, formatExpr(rewritten))
	}
	symbols := make(map[string]bool)
	collectSymbolNames(rewritten, symbols)
	if symbols["a"] || symbols["b"] {
		t.Fatalf("the fully canceled common radical still appears in %q", formatExpr(rewritten))
	}
}

func TestExactAdditiveQuotientCancellationIsConservative(t *testing.T) {
	expr := "(sqrt(x*(x+1))+sqrt(x)*sqrt(x+2))/(sqrt(x)*sqrt(x+1)*sqrt(x+2))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got := rewriteExactAdditiveQuotientCancellation(parsed)
	if formatExpr(got) != formatExpr(parsed) {
		t.Fatalf("rewrite must decline when every summand cannot cancel exactly: got %q, want %q", formatExpr(got), formatExpr(parsed))
	}
}

func TestExactAdditiveQuotientCancellationDoesNotRouteNonAdditiveNumerator(t *testing.T) {
	expr := "cos(x)*cos(2*x)/(2-5*sin(x)^2)^(3/2)"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	parsed = rewriteDeepFractionalSqrtPower(parsed)
	parsed = rewriteSqrtReciprocal(parsed)
	parsed = rewriteSqrtRationalArgument(parsed)
	if hasAdditiveNumeratorFactor(parsed, false) {
		t.Fatalf("non-additive numerator must not enter distributive cancellation: %q", formatExpr(parsed))
	}
	if got := rewriteExactAdditiveQuotientCancellation(parsed); formatExpr(got) != formatExpr(parsed) {
		t.Fatalf("rewrite changed unrelated trig-radical route: got %q, want %q", formatExpr(got), formatExpr(parsed))
	}
}

func TestExactAdditiveQuotientCancellationPrefersGlobalCancellation(t *testing.T) {
	expr := "(sqrt(1-u^2)*(1-2*u^2))/(sqrt(1-u^2)*(2-5*u^2)^(3/2))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got := rewriteExactAdditiveQuotientCancellation(parsed)
	gotText := formatExpr(got)
	if strings.Contains(gotText, "/") && strings.Contains(gotText, "+") {
		// The denominator itself contains subtraction; this assertion only rejects
		// a distributed top-level sum after formatting.
		if strings.HasPrefix(strings.TrimSpace(gotText), "1/") {
			t.Fatalf("global cancellation was replaced by distributive splitting: %q", gotText)
		}
	}
	if strings.Count(gotText, "sqrt(1 - u^2)") != 0 {
		t.Fatalf("expected the globally common radical to cancel, got %q", gotText)
	}
	if !strings.Contains(gotText, "1 - 2*u^2") {
		t.Fatalf("expected the polynomial numerator to remain intact, got %q", gotText)
	}
}

func integrateExactCancellationWithin(t *testing.T, expr string, timeout time.Duration) string {
	t.Helper()
	type result struct {
		value string
		err   error
	}
	done := make(chan result, 1)
	go func() {
		value, err := IntegrateString(expr, "x", NoOpTracer{})
		done <- result{value: value, err: err}
	}()
	select {
	case res := <-done:
		if res.err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", expr, res.err)
		}
		return res.value
	case <-time.After(parallelLoadTimeout(timeout)):
		t.Fatalf("IntegrateString(%q) exceeded %s", expr, timeout)
		return ""
	}
}
