package polynomial

import "testing"

// review 2026-10-29: rationalDegreesInVar divided by the exponent, so a literal x^0 panicked with
// "integer divide by zero". x^0 is the constant 1, of degree (0, 0).
func TestRationalDegreesInVarZeroExponent(t *testing.T) {
	for _, expr := range []string{"x^0", "(x^2+1)^0", "1/x^0"} {
		a, d, ok := rationalDegreesInVar(mustParseDegreeBoundExpr(t, expr), "x")
		if !ok || a != 0 || d != 0 {
			t.Fatalf("rationalDegreesInVar(%s) = (%d, %d, %v), want (0, 0, true)", expr, a, d, ok)
		}
	}
}

func TestLiteralZeroExponentDoesNotPanic(t *testing.T) {
	for _, expr := range []string{
		"x^0/((x^2+1)*sqrt(x^3+x+1))",
		"1/((x^2+x^0)*sqrt(x^3+x+1))",
	} {
		t.Run(expr, func(t *testing.T) {
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("IntegrateExpr(%q) panicked: %v", expr, r)
				}
			}()
			if _, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions()); err != nil {
				t.Fatalf("IntegrateExpr(%q): %v", expr, err)
			}
		})
	}
}
