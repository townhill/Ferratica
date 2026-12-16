package polynomial

import (
	"strings"
	"testing"
)

// int x^b (1+x)^a dx = x^(b+1)/(b+1) 2F1(b+1, -a; b+2; -x). The first table set puts a = 2, b = -3, so
// the 2F1 parameter c = b+2 = -1 is a nonpositive integer and the ANSWER is undefined there while the
// integrand is defined.
const degenerateSetIntegrand = "x^b*(1+x)^a"
const degenerateSetAnswer = "x^(b+1)/(b+1)*Hypergeometric2F1(b+1, -a, b+2, -x)"

func TestDegenerateSetResampledAndCertified(t *testing.T) {
	ver := verifyHypergeometricAnswerByComplexAD(degenerateSetIntegrand, degenerateSetAnswer, "x")
	if !ver.Certifies() {
		t.Fatalf("correct answer not certified: %s", ver.Details)
	}
	if !strings.Contains(ver.Details, "re-sampled") || !strings.Contains(ver.Details, "set 1") {
		t.Errorf("details do not record the re-sampled set: %s", ver.Details)
	}
}

func TestDegenerateSetTamperStillRefuted(t *testing.T) {
	ver := verifyHypergeometricAnswerByComplexAD(degenerateSetIntegrand, "(11/10)*("+degenerateSetAnswer+")", "x")
	if ver.Certifies() {
		t.Fatalf("tampered answer certified: %s", ver.Details)
	}
	if ver.Valid {
		t.Errorf("tampered answer should be refuted, not skipped: %s", ver.Details)
	}
}

func TestDegenerateSetAnswerUndefinedEverywhereNotCertified(t *testing.T) {
	// c = 0 for every parameter value: undefined at every set and every retry.
	ver := verifyHypergeometricAnswerByComplexAD("1/(1-x)+a", "Hypergeometric2F1(1, 1, 0, x)+a*x", "x")
	if ver.Certifies() {
		t.Fatalf("an answer undefined at every set was certified: %s", ver.Details)
	}
}

func TestDegenerateSetIntegrandUndefinedIsUnchanged(t *testing.T) {
	// The integrand has an unbound symbol: it is undefined at every sample, so the retry condition
	// (integrandDefined > 0) is false and the verdict is exactly the old one.
	v, err := verifyByComplexADAt("Hypergeometric2F1(1, 1, 0, x)", "zz*x", "x", map[string]complex128{}, hypergeometricVerifyPoints)
	if err != nil {
		t.Fatal(err)
	}
	if v.checked != 0 || v.integrandDefined != 0 || v.answerUndefined != len(hypergeometricVerifyPoints) {
		t.Errorf("unexpected verdict %+v", v)
	}
	ver := verifyHypergeometricAnswerByComplexAD("zz*x", "Hypergeometric2F1(1, 1, 0, x)", "x")
	if ver.Certifies() || strings.Contains(ver.Details, "re-sampled") {
		t.Errorf("integrand-undefined case changed: %s", ver.Details)
	}
}
