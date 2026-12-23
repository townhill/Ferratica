package algebraic_test

import (
	"regexp"
	"testing"

	"ferratica/polynomial"
)

// An answer with no logarithm on y^m = A(θ), θ = x^n = exp(n*log(x)). The core differentiates it
// exactly, and the service must receive that check: it skips its own verification over a minimal
// polynomial, so without the flag a correct primitive is reported as unsupported.
func TestMixedExponentialAlgebraicAnswerIsCertified(t *testing.T) {
	for _, expr := range []string{
		"(x^(4*(-1+n))*(a+b*x^n))^(1/4)",
		"(x^(3*(-1+n))*(a+b*x^n))^(1/3)",
		"sqrt(x^(2*(-1+n))*(a+b*x^n))",
		"sqrt(x^(2*n)*(a+b*x^n))/x",
		"x^n*sqrt(a+b*x^n)/x",
	} {
		t.Run(expr, func(t *testing.T) {
			o, err := polynomial.IntegrateExpr(expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("no outcome: %v", err)
			}
			if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary ||
				o.Certificate == nil || !o.Certificate.Verification.Certifies() {
				t.Fatalf("want a certified primitive, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			// The certificate covers the field identity. The printed form must keep the branch too.
			checkRenderedPrimitive(t, bindMixedParameters(expr), bindMixedParameters(o.Formatted))
		})
	}
}

var mixedParameterName = regexp.MustCompile(`\b[abn]\b`)

// bindMixedParameters substitutes a = 6/5, b = 7/10, n = 23/10.
func bindMixedParameters(expr string) string {
	values := map[string]string{"a": "(6/5)", "b": "(7/10)", "n": "(23/10)"}
	return mixedParameterName.ReplaceAllStringFunc(expr, func(name string) string { return values[name] })
}
