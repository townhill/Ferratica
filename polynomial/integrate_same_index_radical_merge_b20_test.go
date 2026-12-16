package polynomial

import "testing"

// RUBI 1.1.1.1 lines 1596, 1701, 1813 and 1.1.1.1 (binomial products) lines 3023-3027: same-index
// radicals written in the DENOMINATOR. The unit zeta = prod P_i^(k_i/n) / M^(s/n) must divide by
// those factors; it used to multiply by them, and the answer shipped because the last-resort
// refuter cannot evaluate the image's Hypergeometric2F1 / AppellF1 (Ferratica-b20d1).
func TestSameIndexRadicalMergeDenominatorUnitB20(t *testing.T) {
	for _, r := range []struct {
		integrand string
		params    []string
	}{
		{"1/((a+b*x)^(1/3)*(c+d*x)^(1/3))", []string{"a", "b", "c", "d"}},
		{"1/((a+b*x)^(1/4)*(c+d*x)^(1/4))", []string{"a", "b", "c", "d"}},
		{"1/((c+d*x)^(1/3)*(b*c+a*d+2*b*d*x)^(1/3))", []string{"a", "b", "c", "d"}},
		{"1/((a+b*x)^2*(c+d*x)^(1/3)*(b*c+a*d+2*b*d*x)^(1/3))", []string{"a", "b", "c", "d"}},
		// Variations outside the corpus: negative exponents written in the numerator, a mixed
		// placement and numeric coefficients.
		{"(a+b*x)^(-1/3)*(c+d*x)^(-1/3)", []string{"a", "b", "c", "d"}},
		{"(a+b*x)^(-1/3)/(c+d*x)^(1/3)", []string{"a", "b", "c", "d"}},
		{"1/((1+2*x)^(1/3)*(3-x)^(1/3))", nil},
		{"(a+b*x)^(1/3)*(c+d*x)^(1/3)", []string{"a", "b", "c", "d"}},
	} {
		got, err := IntegrateStringWithParams(r.integrand, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.integrand, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: no answer: %s", r.integrand, got)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(r.integrand, got, "x"); !ver.Certifies() {
			t.Fatalf("%s: answer not certified (%v): %s", r.integrand, ver.Error, got)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(r.integrand, "(11/10)*("+got+")", "x"); !ver.Refuted() {
			t.Fatalf("%s: tampered answer must be refuted", r.integrand)
		}
	}
}

// The unit itself: for radicals in the denominator the route's candidate, taken straight from the
// route (before any gate), must already differentiate to the integrand.
func TestSameIndexRadicalMergeRouteCandidateB20(t *testing.T) {
	opts := DefaultIntegrateOptions()
	for _, in := range []string{
		"1/((a+b*x)^(1/3)*(c+d*x)^(1/3))",
		"(a+b*x)^(-1/3)*(c+d*x)^(-1/3)",
		"(a+b*x)^(1/3)*(c+d*x)^(1/3)",
	} {
		e := mustParseForTest(t, in)
		opts.Params = collectFreeParams(e, "x")
		res, ok := tryIntegrateSameIndexRadicalMerge(e, "x", opts)
		if !ok {
			t.Fatalf("%s: route declined", in)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, res, "x"); !ver.Certifies() {
			t.Fatalf("%s: route candidate not certified (%v): %s", in, ver.Error, res)
		}
	}
}
