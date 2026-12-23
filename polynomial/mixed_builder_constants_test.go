package polynomial_test

import (
	"testing"

	_ "ferratica/algebraic"
	"ferratica/polynomial"
)

// Ferratica-52pib. On x > 0 the dependent logarithm is zero. In
// particular a derivative plus this multiple is elementary on that interval.
func TestMixedProofAtBuilderConstants(t *testing.T) {
	const c = "(log(x^2)-2*log(x))"
	const y = "sqrt(x+log(x))"
	for _, expr := range []string{
		c + "*" + y,
		c + "*" + y + "+1/x",
		c + "*(x^2*(x+log(x)))^(1/4)",
		c + "*" + y + "/(log(x)-1)",
		"(1+1/x)/(2*" + y + ")+" + c + "*" + y,
		c + "*sqrt(x+exp(x))",
		c + "*sqrt(x+exp(x))/(exp(x)-1)",
	} {
		t.Run(expr, func(t *testing.T) {
			out, err := polynomial.IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatal(err)
			}
			if out.Semantics == polynomial.IntegrationSemanticProvedNonElementary ||
				out.Semantics == polynomial.IntegrationSemanticCertifiedAbelianIntegral ||
				(out.ExactResult != nil && out.ExactResult.NonElementaryReason != "") {
				t.Fatalf("proof can fail at zero: %s, %s", out.Semantics, out.Certificate.Reason)
			}
		})
	}
}

func TestMixedProofWithoutBuilderConstants(t *testing.T) {
	for _, expr := range []string{
		"sqrt(x+log(x))",
		"sqrt(x+log(x))+1/x",
		"(x^2*(x+log(x)))^(1/4)",
		"sqrt(x+log(x))/(log(x)-1)",
		"sqrt(x+exp(x))/(exp(x)-1)",
	} {
		t.Run(expr, func(t *testing.T) {
			out, err := polynomial.IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatal(err)
			}
			if out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("lost mixed proof: %s, %s", out.Semantics, out.Certificate.Reason)
			}
		})
	}
}
