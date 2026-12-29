package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// Exact derivatives that ended in an integration error, or a panic: the normal and special parts of a
// hyperexponential denominator were split into improper fractions, and the A-part of A + B*y was read
// as a polynomial in the wrong generator.
func TestPlantedDerivativesAcrossSpecialPoles(t *testing.T) {
	for _, F := range []string{
		"log(x+1)*log(x)*exp(-x^2)+log(3+exp(x^2))",
		"a*log(x+1)*log(x)*exp(-x^2)+log(b+exp(x^2))",
		"log(x)*log(x+2)*exp(-x)+1/(exp(x)+x)",
		"exp(-2*x^2)*x^2+log(1+1/(exp(-x^2)+x))",
		"x/(1+sqrt(tan(x)+5))",
		"log(x)*exp(-x^2)/(1+sqrt(tan(x)+5))",
	} {
		t.Run(F, func(t *testing.T) {
			t.Parallel()
			f, err := polynomial.DifferentiateString(F, "x")
			if err != nil {
				t.Fatal(err)
			}
			o, err := polynomial.IntegrateExpr(f, "x", nil)
			if err != nil {
				t.Fatal(err)
			}
			if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary {
				t.Errorf("integral of %s: %s/%s %s, want %s", f, o.Status, o.Semantics, o.Formatted, F)
			}
		})
	}
}

// The field builder reads cbrt(u) as u^(1/3), and the two spellings share one generator.
func TestFieldBuilderReadsCbrt(t *testing.T) {
	for _, tc := range []struct{ f, status string }{
		{"exp(x)*(cbrt(x)*sqrt(x^2+1)+sqrt(x^2+1)/(3*cbrt(x)^2)+cbrt(x)*x/sqrt(x^2+1))", "success"},
		{"exp(x)*(cbrt(x)-x^(1/3))+exp(x)", "success"},
		{"cbrt(x)*exp(x)*sqrt(x^2+1)", ""}, // no error; the core may decline
	} {
		o, err := polynomial.IntegrateExpr(tc.f, "x", nil)
		if err != nil {
			t.Errorf("%s: %v", tc.f, err)
			continue
		}
		if tc.status != "" && string(o.Status) != tc.status {
			t.Errorf("%s: %s/%s %s", tc.f, o.Status, o.Semantics, o.Formatted)
		}
	}
}
