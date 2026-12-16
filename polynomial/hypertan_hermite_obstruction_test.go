package polynomial

import (
	"strings"
	"testing"
)

// Historical context: these integrands hit the hypertangent Hermite obstruction in the
// exact elementary core, and this test originally pinned the honest "Non-elementary
// integral" verdict (they have no ELEMENTARY antiderivative). Since the Si/Ci
// trig-over-power route (Ferratica-r6oj, integrate_trig_over_power_sici.go) the
// pipeline emits the correct SPECIAL-FUNCTION antiderivative instead — e.g.
// ∫sin²x/x² dx = −sin²x/x + Si(2x) — verified by symbolic differentiation before being
// returned. The test now pins that strictly stronger behavior: a Si/Ci primitive that
// differentiates back to the integrand, never a bare non-elementary verdict and never an
// unverified guess.
func TestHypertangentHermiteObstructionReturnsNonElementary(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string // the Si/Ci component the primitive must contain
	}{
		{name: "SinSquaredOverXSquared", expr: "sin(x)^2/x^2", want: "Si(2*x)"},
		{name: "CosSquaredOverXSquared", expr: "cos(x)^2/x^2", want: "Si(2*x)"},
		{name: "SinCosOverXSquared", expr: "sin(x)*cos(x)/x^2", want: "Ci(2*x)"},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", tt.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want a Si/Ci special-function primitive", tt.expr, got)
			}
			if !strings.Contains(got, tt.want) {
				t.Fatalf("IntegrateString(%q) = %q, missing expected component %q", tt.expr, got, tt.want)
			}
			if ver := VerifyByDifferentiation(tt.expr, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("IntegrateString(%q) = %q failed derivative verification", tt.expr, got)
			}
		})
	}
}
