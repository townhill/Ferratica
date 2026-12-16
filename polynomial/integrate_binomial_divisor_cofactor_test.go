package polynomial

import (
	"strings"
	"testing"
)

// The divisor test: the squarefree part of D divides x^n - rho exactly when x^n mod D0 is a constant.
func TestBinomialDivisorCofactorDivisorB20(t *testing.T) {
	for _, r := range []struct {
		den  string
		n    int
		rho  string
		k    int
		good bool
	}{
		{"(1+x+x^2)^2", 3, "1", 2, true},
		{"1+x+x^2", 3, "1", 1, true},
		{"(1-x+x^2)^2", 3, "-1", 2, true},
		{"1+x^2", 4, "1", 1, true},
		{"(1+x+x^2)*(1-x)", 3, "1", 1, true},
		{"2+x+x^2", 3, "", 0, false},
		{"1+x+x^2", 4, "", 0, false},
	} {
		den, ok := bdcPolyFromText(r.den, "x")
		if !ok {
			t.Fatalf("%s: no polynomial", r.den)
		}
		rho, k, quo, ok := bdcBinomialDivisor(den, r.n, "x")
		if ok != r.good {
			t.Fatalf("%s with n = %d: ok = %v, want %v", r.den, r.n, ok, r.good)
		}
		if !ok {
			continue
		}
		if strings.ReplaceAll(rho, " ", "") != r.rho || k != r.k {
			t.Fatalf("%s with n = %d: rho = %s, k = %d, want %s, %d", r.den, r.n, rho, k, r.rho, r.k)
		}
		// Q*D = (x^n - rho)^k, checked by multiplying back.
		binom, _ := bdcPolyFromText("x^"+string(rune('0'+r.n))+" - ("+rho+")", "x")
		power := NewPolyOverFieldConst(NewRationalOne())
		for i := 0; i < k; i++ {
			power = power.Mul(binom)
		}
		if !quo.Mul(den).Sub(power).IsZero() {
			t.Fatalf("%s with n = %d: Q*D differs from (x^n - rho)^k", r.den, r.n)
		}
	}
}

// RUBI Welz lines 102, 103, 108 and variations outside the corpus, through the route's computation.
func TestBinomialDivisorCofactorAnswersB20(t *testing.T) {
	for _, in := range []string{
		"(1-x^3)^(2/3)/(1+x+x^2)^2",
		"(1-x)/((1+x+x^2)*(1-x^3)^(1/3))",
		"(1-x^3)^(2/3)/(1-x+x^2)^2",
		"(1-x^4)^(1/3)/(1+x^2)^2",
		"x*(8-x^3)^(1/3)/(4+2*x+x^2)",
		"(2+x^3)^(1/3)/(1-x+x^2)",
	} {
		answer, ok := binomialDivisorCofactorAnswer(mustParseForTest(t, in), "x", nil)
		if !ok {
			t.Fatalf("%s: route declined", in)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, answer, "x"); !ver.Certifies() {
			t.Fatalf("%s: answer not certified (%v): %s", in, ver.Error, answer)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+answer+")", "x"); !ver.Refuted() {
			t.Fatalf("%s: tampered answer must be refuted", in)
		}
	}
}

// Outside the class: the denominator divides no binomial in x^n, two radicals, a non-binomial radicand, no
// denominator, an integer power.
func TestBinomialDivisorCofactorDeclinesB20(t *testing.T) {
	for _, in := range []string{
		"(1-x^3)^(2/3)/(2+x+x^2)^2",
		"(1-x^3)^(2/3)*(1+x^3)^(1/3)/(1+x+x^2)",
		"(1-x+x^3)^(2/3)/(1+x+x^2)",
		"(1-x^3)^(2/3)*(1+x)",
		"(1-x^3)^2/(1+x+x^2)",
	} {
		if answer, ok := binomialDivisorCofactorAnswer(mustParseForTest(t, in), "x", nil); ok {
			t.Fatalf("%s: expected a decline, got %s", in, answer)
		}
	}
}

func TestBinomialDivisorCofactorEndToEndB20(t *testing.T) {
	got := b20Certified(t, "(1-x)/((1+x+x^2)*(1-x^3)^(1/3))", nil)
	if !strings.Contains(got, "Hypergeometric2F1") {
		t.Fatalf("expected a 2F1 answer, got %s", got)
	}
}
