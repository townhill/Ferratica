package polynomial

import "testing"

// Ferratica-8i1jh: x^x*(log(x^2)/2+1) = d/dx x^x for Re x > 0, so a proof that reads
// log(x^2) - 2*log(x) as an indeterminate is no proof about the integral.
func TestStepsVerdictNeedsConstantsAtTheirValues(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		proved bool
	}{
		{"x^x*(log(x^2)/2+1)", false},
		{"x^x*(log(x^3)/3+1)", false},
		{"exp(x*log(x))*(log(x^2)-log(x)+1)", false},
		{"exp(x^2)", true},
		{"exp(x)/x", true},
		{"exp(a*x^2)", true},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			rep, err := IntegrateSteps(tc.expr, "x", AlgebraicLogDisplayExplicit)
			if err != nil {
				t.Fatal(err)
			}
			if rep.Derivation == nil {
				t.Fatal("no derivation")
			}
			if got := rep.Derivation.Verdict == DerivationProvedNotElementary; got != tc.proved {
				t.Errorf("proved = %v, want %v (%s)", got, tc.proved, rep.Derivation.StoppedAt)
			}
		})
	}
}
