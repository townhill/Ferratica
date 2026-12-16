package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-mdz9k: cdEval bound every symbol by its lower-cased name, so the parameters A
// and a of a RUBI row shared one value and hypergeometricFreeParams declined the row (the binding
// would be degenerate). Every AppellF1 answer of RUBI 4.2.2.1/4.2.4.1 with A, B, C next to a, b, c
// was therefore unverifiable. Names are now bound case-exactly.
func TestComplexADBindsCaseDistinctParametersMdz9k(t *testing.T) {
	if v := verifyHypergeometricAnswerByComplexAD("A*x+a", "A*x^2/2+a*x", "x"); !v.Certifies() {
		t.Fatalf("correct answer with A and a not certified: %s", v.Details)
	}
	// Swapping A and a is wrong unless A = a; under the old lower-cased binding it was certified.
	if v := verifyHypergeometricAnswerByComplexAD("A*x+a", "a*x^2/2+A*x", "x"); v.Certifies() {
		t.Fatalf("answer with A and a swapped was certified: %s", v.Details)
	}
	// Lower-case-only parameters bind as before.
	if v := verifyHypergeometricAnswerByComplexAD("a*x+b", "a*x^2/2+b*x", "x"); !v.Certifies() {
		t.Fatalf("lower-case parameters no longer bind: %s", v.Details)
	}

	integrand := "(a+b*cos(c+d*x))^(1/3)*(A+B*cos(c+d*x))"
	result, err := IntegrateStringWithParams(integrand, "x", []string{"A", "B", "a", "b", "c", "d"})
	if err != nil || !strings.Contains(result, "AppellF1") {
		t.Fatalf("expected an AppellF1 answer: %v %q", err, result)
	}
	if !RubiResultEquivalent(integrand, "x", result, "") {
		t.Fatalf("certified AppellF1 answer not accepted: %s", result)
	}
	if RubiResultEquivalent(integrand, "x", "(101/100)*("+result+")", "") {
		t.Fatalf("tampered AppellF1 answer accepted")
	}
}
