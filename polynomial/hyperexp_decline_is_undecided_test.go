package polynomial

import (
	"strings"
	"testing"
)

// review 2026-10-29: a hyperexponential route that cannot handle a shape declines; the decline
// must reach the user as Undecided, never as "Error: integration failed: ...". The integrand
// x^x*(1+log(x))/exp(x) is non-elementary; no proof is expected here, only a decline.
func TestHyperexpDeclineIsUndecidedNotAnError(t *testing.T) {
	const expr = "x^x*(1+log(x))/exp(x)"
	outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("IntegrateExpr(%q) returned an error: %v", expr, err)
	}
	if outcome == nil {
		t.Fatalf("IntegrateExpr(%q) returned a nil outcome", expr)
	}
	if outcome.Status == IntegrationStatusSuccess {
		t.Fatalf("IntegrateExpr(%q) reported success: %q", expr, outcome.Formatted)
	}
	if strings.Contains(outcome.Formatted, "Error") {
		t.Fatalf("Formatted text for %q contains an error: %q", expr, outcome.Formatted)
	}
	if got := publicIntegrationText(outcome); got != UndecidedIntegralText {
		t.Fatalf("public text for %q = %q, want %q", expr, got, UndecidedIntegralText)
	}
}
