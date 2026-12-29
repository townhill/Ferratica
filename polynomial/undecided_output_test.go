package polynomial

// Ferratica-nx6h / -dru4: "Non-elementary integral" is a VERDICT. The public text (CLI and
// REPL, via IntegrateStringWithRenderMode) keeps it only for outcomes whose semantics are a proof;
// declines and uncertified partial residuals print UndecidedIntegralText. Internally the sentinel
// is unchanged -- dozens of routes compare against it -- so IntegrateExpr still returns it.

import (
	"strings"
	"testing"
)

func TestPublicTextSeparatesVerdictsFromDeclines(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		status    IntegrationStatus
		public    string
	}{
		{"x^x", IntegrationStatusNonElementary, "Non-elementary integral"}, // proved by the decided hyperexponential Risch DE (power_tower_rde.go, Ferratica-fgvm3)
		{"erf(FresnelC(x))", IntegrationStatusUnsupported, UndecidedIntegralText},
		{"exp(exp(x))/x", IntegrationStatusNonElementary, "Non-elementary integral"},      // Ferratica-mz37d
		{"exp(exp(x))+log(x)", IntegrationStatusNonElementary, "Non-elementary integral"}, // Ferratica-zm7jq
		// A partial_residual without a certificate. It has the antiderivative x^x + x*log(x) - x where
		// log(x^2) = 2*log(x), so no proof can ever ship for it.
		{"x^x*(log(x^2)/2+1)+log(x)", IntegrationStatusPartial, UndecidedIntegralText},
	} {
		out, err := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if out.Status != tc.status {
			t.Fatalf("%s: status %q, want %q", tc.integrand, out.Status, tc.status)
		}
		if strings.TrimSpace(out.Formatted) != "Non-elementary integral" {
			t.Fatalf("%s: the internal sentinel must be unchanged, got %q", tc.integrand, out.Formatted)
		}
		pub, err := IntegrateStringWithRenderMode(tc.integrand, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if strings.TrimSpace(pub) != tc.public {
			t.Fatalf("%s: printed %q, want %q", tc.integrand, pub, tc.public)
		}
		if !IsNoElementaryAnswerOutput(pub) || !IsNoElementaryAnswerOutput("∫ "+tc.integrand+" dx = "+pub) {
			t.Fatalf("%s: IsNoElementaryAnswerOutput must recognise %q, bare and in a REPL line", tc.integrand, pub)
		}
	}
}

func TestPublicIntegrationTextRules(t *testing.T) {
	const sentinel = "Non-elementary integral"
	for _, tc := range []struct {
		name    string
		outcome *IntegrationOutcome
		want    string
	}{
		{"nil", nil, ""},
		{"answer untouched", &IntegrationOutcome{Formatted: "log(x)", Semantics: IntegrationSemanticProvedElementary}, "log(x)"},
		{"proved", &IntegrationOutcome{Formatted: sentinel, Semantics: IntegrationSemanticProvedNonElementary}, sentinel},
		{"abelian", &IntegrationOutcome{Formatted: sentinel, Semantics: IntegrationSemanticCertifiedAbelianIntegral}, sentinel},
		{"unsupported", &IntegrationOutcome{Formatted: sentinel, Semantics: IntegrationSemanticUnsupported}, UndecidedIntegralText},
		{"partial, uncertified", &IntegrationOutcome{Formatted: sentinel, Semantics: IntegrationSemanticPartialResidual,
			ExactResult: &IntegrationResult{}}, UndecidedIntegralText},
		{"partial, certified", &IntegrationOutcome{Formatted: sentinel, Semantics: IntegrationSemanticPartialResidual,
			ExactResult: &IntegrationResult{NonElementaryReason: "Liouville obstruction"}}, sentinel},
		// An elementary result the formatter could not render is not a verdict either.
		{"elementary but unrendered", &IntegrationOutcome{Formatted: sentinel, Semantics: IntegrationSemanticProvedElementary}, UndecidedIntegralText},
	} {
		if got := publicIntegrationText(tc.outcome); got != tc.want {
			t.Fatalf("%s: publicIntegrationText = %q, want %q", tc.name, got, tc.want)
		}
	}
}
