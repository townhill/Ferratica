package polynomial

import (
	"strings"
	"testing"
)

// RUBI 1.2.1.2 line 2587: two cube roots whose radicands multiply to the binomial e*(b^3-c^3*x^3)
// (Ferratica-uzrxh). The answer carries RUBI's unit, the quotient of the merged radical by
// the two radicals, and is certified by the harness's comparison; a 1% tampering is rejected.
func TestSameIndexRadicalMergeCubeRoots(t *testing.T) {
	for _, r := range []struct {
		integrand string
		params    []string
	}{
		{"1/((b*e-c*e*x)^(1/3)*(b^2+b*c*x+c^2*x^2)^(1/3))", []string{"b", "c", "e"}},
		{"1/((b*f-c*f*x)^(1/3)*(b^2+b*c*x+c^2*x^2)^(1/3))", []string{"b", "c", "f"}},
		{"1/((2-3*x)^(1/3)*(4+6*x+9*x^2)^(1/3))", nil},
	} {
		got, err := IntegrateStringWithParams(r.integrand, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.integrand, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: no answer: %s", r.integrand, got)
		}
		if !strings.Contains(got, "^(1/3)") && !strings.Contains(got, "cbrt(") {
			t.Fatalf("%s: expected cube roots in the answer, got %s", r.integrand, got)
		}
		if !RubiResultEquivalent(r.integrand, "x", got, "0") {
			t.Fatalf("%s: answer not certified: %s", r.integrand, got)
		}
		if RubiResultEquivalent(r.integrand, "x", "(101/100)*("+got+")", "0") {
			t.Fatalf("%s: tampered answer must not certify", r.integrand)
		}
	}
	// Declines: square roots (the transport's business), one radicand, mixed exponent signs.
	opts := DefaultIntegrateOptions()
	for _, in := range []string{"1/(sqrt(b-c*x)*sqrt(b+c*x))", "1/(b-c*x)^(1/3)", "(b-c*x)^(1/3)/(b^2+b*c*x+c^2*x^2)^(1/3)"} {
		e := mustParseForTest(t, in)
		opts.Params = collectFreeParams(e, "x")
		if res, ok := tryIntegrateSameIndexRadicalMerge(e, "x", opts); ok {
			t.Fatalf("%s: expected a decline, got %s", in, res)
		}
	}
}
