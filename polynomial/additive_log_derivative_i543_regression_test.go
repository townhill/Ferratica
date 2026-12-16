package polynomial

import (
	"strings"
	"testing"
)

func TestI543_AdditiveLogDerivativeMixedHyperbolicTrig(t *testing.T) {
	positive := []string{
		"(-sin(x)+sinh(x))/(cos(x)+cosh(x))",
		"(sech(x)^2+cosh(x))/(tanh(x)+sinh(x))",
	}

	for _, expr := range positive {
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected elementary antiderivative for %q, got %q", expr, got)
		}
		if !strings.Contains(got, "log(") {
			t.Fatalf("expected log-derivative antiderivative for %q, got %q", expr, got)
		}
	}

	// Former negative control. The integrand is not D(cos(x)+cosh(x))/(cos(x)+cosh(x)), so it is
	// not an additive log-derivative -- but it IS elementary, and this test used to pin the
	// verdict "Non-elementary integral". That verdict came from the hypertangent case dropping
	// parts of the integral (Ferratica-rhzgu T1-T4). Independent witness:
	//   d/dx 2*arctan(tan(x/2)*tanh(x/2)) = (sin(x)+sinh(x))/(cos(x)+cosh(x)),
	// checked by exact symbolic differentiation (VerifyByDifferentiation below) and by a central
	// finite difference at x = 0.3, 0.7, 1.1, 2.0 (agreement to 1e-9). The pin is now that the
	// answer, whatever its form, differentiates back to the integrand and is never a false
	// "non-elementary".
	controlExpr := "(sin(x)+sinh(x))/(cos(x)+cosh(x))"
	control, err := IntegrateString(controlExpr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", controlExpr, err)
	}
	if IsNoElementaryAnswerOutput(control) {
		t.Fatalf("%q is elementary (2*arctan(tan(x/2)*tanh(x/2))), got %q", controlExpr, control)
	}
	if ver := VerifyByDifferentiation(controlExpr, control, "x"); ver == nil || !ver.Valid {
		t.Fatalf("IntegrateString(%q) = %q fails derivative verification", controlExpr, control)
	}
}
