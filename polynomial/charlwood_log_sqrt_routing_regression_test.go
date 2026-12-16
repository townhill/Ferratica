package polynomial

import (
	"strings"
	"testing"
)

// Charlwood #10 regression (gpe6 router scope). This integrand has genuine unramified simple
// poles at 2x^2-1, so the pole classifier correctly reports them -- but Trager's logarithmic
// reduction declines it while the polynomial/RDE route solves it in ~0.3s. Diverting on
// classification alone silently converted an elementary answer into "Non-elementary integral".
func TestCharlwoodLogSqrtRemainsElementary(t *testing.T) {
	const integrand = "x*log(x+sqrt(1-x^2))/sqrt(1-x^2)"
	res, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if IsNoElementaryAnswerOutput(res) || strings.TrimSpace(res) == "" {
		t.Fatalf("%s: expected an elementary primitive, got %q", integrand, res)
	}
	if !strings.Contains(res, "log(") {
		t.Fatalf("%s: expected a logarithmic primitive, got %q", integrand, res)
	}
}
