package polynomial

import (
	"os"
	"strings"
	"testing"
)

// RUBI batch 22, 4.1.2 row 1/((a+b*sin(e+f*x))^(5/2)*(c+d*sin(e+f*x))^(5/2)): killed at ten minutes in five
// corpus runs, inside the exact core's Hermite reduction on y^2 = P(u)*Q(u) over Q(a,b,c,d,f)
// (algebraic.hermiteStepCoordinates has the cause and the fix, with fast tests in
// algebraic/hermite_step_coordinates_test.go). Once the core returns, the trig-elliptic-two-radicals route
// answers in elliptic_e / elliptic_f. The row takes more than a minute, so it is opt-in.
func TestB22TwoRadicalSineFiveHalvesRow(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: this integrand takes more than a minute")
	}
	expr := "1/((a+b*sin(e+f*x))^(5/2)*(c+d*sin(e+f*x))^(5/2))"
	got, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d", "e", "f"})
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if strings.Contains(got, UndecidedIntegralText) || strings.Contains(got, "Non-elementary") {
		t.Fatalf("%s: no answer: %s", expr, got)
	}
	if !strings.Contains(got, "elliptic_e") {
		t.Fatalf("%s: expected an elliptic answer, got %s", expr, got)
	}
	if !CertifiesSpecialFunctionAntiderivative(expr, got, "x") {
		t.Fatalf("%s: answer not certified: %s", expr, got)
	}
	if CertifiesSpecialFunctionAntiderivative(expr, "(11/10)*("+got+")", "x") {
		t.Fatalf("%s: the certificate accepted an 11/10-scaled answer", expr)
	}
}
