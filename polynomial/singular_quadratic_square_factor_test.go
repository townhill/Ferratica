package polynomial

import (
	"strings"
	"testing"
)

func TestSingularQuadraticSquareFactor_SqrtCubicWithDoubleRoot(t *testing.T) {
	expr := "1/sqrt(x^3+x^2)"
	fNum, fDen, field := buildIntegrandForTest(t, expr, "x")

	res, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate(%q) error: %v", expr, err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("Integrate(%q) expected elementary, got %+v", expr, res)
	}

	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	outNorm := strings.ReplaceAll(out, " ", "")
	if strings.Contains(outNorm, "log(x)") {
		t.Fatalf("Expected nontrivial log involving sqrt(x+1), got: %s", out)
	}

	// Verify the formatted primitive by differentiating it in the same field tower.
	// (This handles algebraic reductions correctly; VerifyIntegrationResult skips algebraic
	// towers by default.)
	verifyIntegralNoSkip(t, expr, out)
}
