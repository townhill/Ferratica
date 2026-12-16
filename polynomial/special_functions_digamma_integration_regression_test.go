package polynomial

import (
	"strings"
	"testing"
)

// These rows once crashed with "Dt is zero", and were then pinned on answers of the shape
// x*Digamma(x) - (1/2)*x^2*PolyGamma(1, x), which differentiate to psi - (1/2)*x^2*psi” (Ferratica-ghs4w).
// They must return an antiderivative: lnGamma for psi, psi^(n-1) for psi^(n) (NIST 5.15).
func TestIntegrateString_DigammaFamilyAntiderivatives(t *testing.T) {
	for _, row := range []struct{ integrand, wantCall string }{
		{"digamma(x)", "lnGAMMA("},
		{"psi(x)", "lnGAMMA("},
		{"trigamma(x)", "Psi(0, x)"},
		{"PolyGamma(1,x)", "Psi(0, x)"},
		{"PolyGamma(4,x)", "Psi(3, x)"},
		{"digamma(2*x+5)", "lnGAMMA("},
		{"x*digamma(x)", "Psi(-2, x)"},
	} {
		t.Run(row.integrand, func(t *testing.T) {
			got, err := IntegrateString(row.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString failed: %v", err)
			}
			if !strings.Contains(got, row.wantCall) {
				t.Errorf("expected %s in the answer, got %q", row.wantCall, got)
			}
			checked := strings.NewReplacer("digamma(", "Psi(0,", "psi(", "Psi(0,", "trigamma(", "Psi(1,").Replace(row.integrand)
			if !verifyHypergeometricAnswerByComplexAD(checked, got, "x").Certifies() {
				t.Errorf("answer is not certified by complex AD: %q", got)
			}
		})
	}
}

// Powers and quotients of psi have no route: a decline, not the old crash and not a verdict.
func TestIntegrateString_DigammaDeclinesAreDeclines(t *testing.T) {
	for _, integrand := range []string{"digamma(x)^2", "digamma(x)/x", "x*Hypergeometric1F1(1,3,x)"} {
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString failed: %v", err)
			}
			if got != UndecidedIntegralText {
				t.Errorf("got %q, want a decline", got)
			}
		})
	}
}
