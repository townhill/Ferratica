package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// Ferratica-bst9g: the residue criterion over a coefficient field with an algebraic function
// generator read x^2 + 1 - s^2 as nonzero, so exact derivatives failed it.
func TestResidueReduceOverRadicalCoefficients(t *testing.T) {
	for _, F := range []string{
		"log(1+sqrt(x^2+1)*exp(x))",                           // hyperexponential, one rational residue
		"log(exp(x)+sqrt(x^3+1))-2*log(exp(x)-x)",             // two residues
		"sqrt(x^2+1)/(x+exp(x))",                              // hidden repeated factor
		"exp(x*sqrt(x^2+1))/(exp(x*sqrt(x^2+1))+sqrt(x^2+1))", // Dt mentions s
		"log(log(x)+sqrt(x^2+1))",                             // primitive
		"1/(log(x)-sqrt(x))",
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

// Exact derivatives whose residue criterion used to carry a certificate of non-elementarity.
func TestResidueReduceIssuesNoFalseCertificate(t *testing.T) {
	for _, F := range []string{
		"exp(1/sqrt(log(x)+1))/(exp(x)+1)",
		"exp(sqrt(log(x)^3+x)/x)/(exp(x)+1)",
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
			if o.Semantics == polynomial.IntegrationSemanticProvedNonElementary ||
				(o.ExactResult != nil && o.ExactResult.NonElementaryCertificate != nil) {
				t.Errorf("the derivative of %s carries a proof that it has no elementary integral", F)
			}
		})
	}
}

// Residues that are not constant stay a failure of the criterion.
func TestResidueReduceOverRadicalCoefficientsNegatives(t *testing.T) {
	for _, f := range []string{"1/(exp(x)+sqrt(x^2+1))", "sqrt(x^2+1)/(log(x)+x)", "x/(exp(sqrt(x^2+1))+x)"} {
		t.Run(f, func(t *testing.T) {
			t.Parallel()
			o, err := polynomial.IntegrateExpr(f, "x", nil)
			if err != nil {
				t.Fatal(err)
			}
			if o.Status == polynomial.IntegrationStatusSuccess {
				t.Errorf("integral of %s: %s", f, o.Formatted)
			}
		})
	}
}
