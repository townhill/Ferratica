package polynomial

import (
	"strings"
	"testing"
)

// RUBI Timofeev lines 682 and 688 (Ferratica-b20d4): for the reciprocal circular families the class 2
// radicand B = k*u^2*rho(u) is NOT u*r: sqrt(x^2-1)/(x*sqrt(1-1/x^2)) is the sign of x on the real axis. The
// substitution used to write the number 1 for it, so the image answer never certified and the rows stayed
// undecided. The unit is now carried as the locally constant ratio, as RUBI's sqrt(x^2)/x does.
func TestInverseTrigSubstitutionReciprocalUnitB20(t *testing.T) {
	for _, in := range []string{
		"asec(x)*sqrt(-1+x^2)/x^2",
		"x^6*asec(x)/(-1+x^2)^(5/2)",
		"asec(x)/sqrt(-1+x^2)",
		"acsc(x)*sqrt(-1+x^2)/x^2",
		"asec(2*x)*sqrt(-1+4*x^2)/x^2",
	} {
		answer, ver, _, ok := inverseTrigSubstitutionAnswerOnce(in, "x", nil)
		if !ok || ver == nil {
			t.Fatalf("%s: substitution declined", in)
		}
		if cert := verifyHypergeometricAnswerByComplexAD(in, answer, "x"); !cert.Certifies() {
			t.Fatalf("%s: answer not certified (%v): %s", in, cert.Error, answer)
		}
		if cert := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+answer+")", "x"); !cert.Refuted() {
			t.Fatalf("%s: tampered answer must be refuted", in)
		}
		if !strings.Contains(strings.ToLower(answer), "polylog") {
			t.Fatalf("%s: expected a dilogarithm answer, got %s", in, answer)
		}
	}
}

// The unit itself: the image of sqrt(x^2-1) beside asec(x) carries a kappa symbol whose value is the ratio
// sqrt(x^2-1)/(x*sqrt(1-1/x^2)); beside arcsin(x) the class 1 radicand sqrt(4-4*x^2) is still the number 2.
func TestInverseTrigSubstitutionKappaClassesB20(t *testing.T) {
	parsed := mustParseForTest(t, "asec(x)*sqrt(-1+x^2)/x^2")
	s, ok := newInvTrigSubstitution(parsed, "x")
	if !ok {
		t.Fatal("no substitution")
	}
	if _, ok := s.image(parsed, nil); !ok {
		t.Fatal("no image")
	}
	if len(s.kappas) != 1 {
		t.Fatalf("expected one unit symbol for the class 2 radicand, got %v", s.kappas)
	}
	val := strings.ReplaceAll(formatExpr(s.kappaVal[s.kappas[0]]), " ", "")
	if !strings.Contains(val, "sqrt(-1+x^2)") || !strings.Contains(val, "sqrt(1-1/x^2)") {
		t.Fatalf("unexpected unit %s", val)
	}
	parsed = mustParseForTest(t, "arcsin(x)*sqrt(4-4*x^2)")
	s, ok = newInvTrigSubstitution(parsed, "x")
	if !ok {
		t.Fatal("no substitution")
	}
	if _, ok := s.image(parsed, nil); !ok {
		t.Fatal("no image")
	}
	if len(s.kappas) != 0 {
		t.Fatalf("a positive rational square over a class 1 radicand needs no unit symbol, got %v", s.kappas)
	}
}
