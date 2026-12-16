package polynomial

import (
	"strings"
	"testing"
)

// The combined function-algebra answer for a perfect-square radicand to the 5/2 (RUBI 1.2.1.2) is
// correct but evaluates to 9e-7 relative agreement in float64 at one parameter binding, so the
// component route used to decline it and the pipeline shipped the branch-blind Euler form instead
// (wrong on the region where sqrt((a+b*x)^2) = -(a+b*x)). The flagged samples are now confirmed at
// 256 bits (Ferratica-uzrxh): the answer must carry the component indicator
// sqrt(a^2+2*a*b*x+b^2*x^2)/(a+x*b), and a 1% tampering must still be rejected.
func TestFunctionAlgebraComponentsConfirmFloatConditioningAt256Bits(t *testing.T) {
	for _, r := range []struct {
		integrand string
		params    []string
	}{
		{"1/((d+f*x)*(a^2+2*a*b*x+b^2*x^2)^(5/2))", []string{"a", "b", "d", "f"}},
		{"1/((d+e*x)*(a^2+2*a*b*x+b^2*x^2)^(5/2))", []string{"a", "b", "d", "e"}},
		{"1/((d+e*x)^3*(a^2+2*a*b*x+b^2*x^2)^(5/2))", []string{"a", "b", "d", "e"}},
	} {
		got, err := IntegrateStringWithParams(r.integrand, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.integrand, err)
		}
		if !strings.Contains(got, "sqrt(a^2 + 2*a*b*x + b^2*x^2)/(a + x*b)") {
			t.Fatalf("%s: expected the component indicator in the answer, got %s", r.integrand, got)
		}
		if !RubiResultEquivalent(r.integrand, "x", got, "0") {
			t.Fatalf("%s: answer not certified by the harness: %s", r.integrand, got)
		}
		if RubiResultEquivalent(r.integrand, "x", "(101/100)*("+got+")", "0") {
			t.Fatalf("%s: the tampered answer must not certify", r.integrand)
		}
	}
	// The same float64 conditioning made the radical transport of the exact core's answer for
	// (a+b*x+c*x^2)^(3/2)/(d+e*x)^6 (RUBI 1.2.1.2 line 2351, a 45,000-character answer) choose a
	// wrong radical sign: its derivative missed the integrand by a factor of up to 15 at generic
	// points. With the 256-bit confirmation the shipped answer differentiates to the integrand.
	{
		integrand, params := "(a+b*x+c*x^2)^(3/2)/(d+e*x)^6", []string{"a", "b", "c", "d", "e"}
		got, err := IntegrateStringWithParams(integrand, "x", params)
		if err != nil {
			t.Fatal(err)
		}
		if v := verifyAntiderivativeNumericVerdict(integrand, got, "x", params); v != numericDerivativePass {
			t.Fatalf("%s: numeric verdict %v on %.200s", integrand, v, got)
		}
		if v := verifyAntiderivativeNumericVerdict(integrand, "(101/100)*("+got+")", "x", params); v != numericDerivativeFail {
			t.Fatalf("%s: tampered answer must fail, got %v", integrand, v)
		}
	}
	// The arbiter accepts only agreement: a wrong combination is still rejected.
	if radicalTransportVerifies("x^2*sqrt(x+1)", "2*x*sqrt(x+1)", "x", radicalTransportBindings(nil)) {
		t.Fatalf("a wrong answer must not verify")
	}
}
