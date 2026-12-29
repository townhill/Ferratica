package polynomial

import "testing"

// Ferratica-7697x: an answer whose own verification refuted it was still printed.
func TestRefutedAnswerIsNeverShown(t *testing.T) {
	for _, expr := range []string{"asec(x)*sqrt(-1+x^2)/x", "acsc(x)*sqrt(-1+x^2)/x", "asec(x)*sqrt(-1+x^2)/x^2"} {
		t.Run(expr, func(t *testing.T) {
			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatal(err)
			}
			if o.Certificate != nil && o.Certificate.Verification.Refuted() && !isNonElementaryOutputString(o.Formatted) {
				t.Errorf("shows the refuted answer %s", o.Formatted)
			}
		})
	}
}
