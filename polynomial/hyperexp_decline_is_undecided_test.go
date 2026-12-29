package polynomial

import (
	"strings"
	"testing"
)

// review 2026-10-29: a hyperexponential route that cannot handle a shape declines; the decline
// must reach the user as Undecided, never as "Error: integration failed: ...". The integrand
// x^x*(1+log(x))/exp(x) is non-elementary, and the Risch equation Dv + log(x)*v = log(x) + 1 now proves it:
// v = 1 + w leaves Dw + log(x)*w = 1, where the leading coefficient in log(x) cannot cancel. With log(x^2)/2 in
// place of log(x) the relation between the two logarithms depends on the branch, and the decline remains.
func TestHyperexpDeclineIsUndecidedNotAnError(t *testing.T) {
	for expr, want := range map[string]string{
		"x^x*(1+log(x))/exp(x)":     nonElementaryIntegralSentinel,
		"x^x*(1+log(x^2)/2)/exp(x)": UndecidedIntegralText,
	} {
		outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		if err != nil || outcome == nil {
			t.Fatalf("IntegrateExpr(%q) = %v, error %v", expr, outcome, err)
		}
		if outcome.Status == IntegrationStatusSuccess {
			t.Fatalf("IntegrateExpr(%q) reported success: %q", expr, outcome.Formatted)
		}
		if strings.Contains(outcome.Formatted, "Error") {
			t.Fatalf("Formatted text for %q contains an error: %q", expr, outcome.Formatted)
		}
		if got := publicIntegrationText(outcome); got != want {
			t.Fatalf("public text for %q = %q, want %q", expr, got, want)
		}
	}
}
