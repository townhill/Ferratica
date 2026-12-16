package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// RUBI 1.2.1.4 rows 379, 801, 802, 803 (Ferratica-0kki6): undecided before the conjugate
// linear merge and the quadratic pole split joined the Appell F1 fallback.
func TestAppellF1ConjugateLinearAndQuadraticPoleRubiRows0kki6(t *testing.T) {
	for _, tc := range []struct{ expr, params, rubi string }{
		{"(g*x)^m*(d+e*x)^n/(a+c*x^2)^2", "a, c, d, e, g, m, n", "1/4*(g*x)^(1+m)*(d+e*x)^n*AppellF1(1+m,-n,1,2+m,-e*x/d,-x*sqrt(c)/sqrt(-a))/(a^2*g*(1+m)*(1+e*x/d)^n)+1/4*(g*x)^(1+m)*(d+e*x)^n*AppellF1(1+m,-n,1,2+m,-e*x/d,x*sqrt(c)/sqrt(-a))/(a^2*g*(1+m)*(1+e*x/d)^n)+1/4*(g*x)^(1+m)*(d+e*x)^n*AppellF1(1+m,-n,2,2+m,-e*x/d,-x*sqrt(c)/sqrt(-a))/(a^2*g*(1+m)*(1+e*x/d)^n)+1/4*(g*x)^(1+m)*(d+e*x)^n*AppellF1(1+m,-n,2,2+m,-e*x/d,x*sqrt(c)/sqrt(-a))/(a^2*g*(1+m)*(1+e*x/d)^n)"},
		{"(1-e*x)^m*(1+e*x)^m*(a+c*x^2)^p", "a, c, e, m, p", "x*(a+c*x^2)^p*AppellF1(1/2,-p,-m,3/2,-c*x^2/a,e^2*x^2)/(1+c*x^2/a)^p"},
		{"(d-e*x)^m*(d+e*x)^m*(a+c*x^2)^p", "a, c, d, e, m, p", "x*(d-e*x)^m*(d+e*x)^m*(a+c*x^2)^p*AppellF1(1/2,-p,-m,3/2,-c*x^2/a,e^2*x^2/d^2)/((1+c*x^2/a)^p*(1-e^2*x^2/d^2)^m)"},
		{"(d+e*x)^m*(d*f-e*f*x)^m*(a+c*x^2)^p", "a, c, d, e, f, m, p", "x*(d+e*x)^m*(d*f-e*f*x)^m*(a+c*x^2)^p*AppellF1(1/2,-p,-m,3/2,-c*x^2/a,e^2*x^2/d^2)/((1+c*x^2/a)^p*(1-e^2*x^2/d^2)^m)"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", strings.Split(tc.params, ", "))
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an AppellF1 answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
		})
	}
}

// Direct calls spell the linear coefficient h: a bare e is Euler's number outside the
// parameter-declaring entry point.
// The merge candidate on its own: certified by complex AD, and a tampered copy is refuted.
func TestAppellF1ConjugateLinearMergeCandidate0kki6(t *testing.T) {
	for _, integrand := range []string{
		"(1-x)^(1/3)*(1+x)^(1/3)*sqrt(2+3*x^2)",
		"sqrt(2-3*x)*sqrt(2+3*x)*(1+x^2)^(1/3)",
		"(a+c*x^2)^p/((d-h*x)^(1/3)*(d+h*x)^(1/3))",
		"x^2*(d+h*x)^m*(d*f-h*f*x)^m*(a+c*x^2)^p",
		"(2*d-h*x)^m*(4*d+2*h*x)^m*sqrt(a+c*x^2)",
	} {
		parsed, _ := parser.Parse(integrand)
		ans, ok := appellF1ConjugateLinearMergeCandidate(parsed, "x")
		if !ok {
			t.Fatalf("%s: merge candidate declined", integrand)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, ans, "x"); !v.Certifies() {
			t.Fatalf("%s: merged answer %q not certified: %v", integrand, ans, v.Details)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+ans+")", "x"); v.Certifies() {
			t.Fatalf("%s: an 11/10 copy of the merged answer was certified", integrand)
		}
	}
	// Declines: the product keeps a linear term, the exponents differ, the exponents are integers,
	// and only one linear factor.
	for _, integrand := range []string{
		"(1-x)^(1/3)*(2+x)^(1/3)*sqrt(2+3*x^2)",
		"(1-x)^(1/3)*(1+x)^(2/3)*sqrt(2+3*x^2)",
		"(d-h*x)^m*(d+h*x)^n*(a+c*x^2)^p",
		"(1-x)^2*(1+x)^2*sqrt(2+3*x^2)",
		"(1-x)^(1/3)*sqrt(2+3*x^2)",
	} {
		parsed, _ := parser.Parse(integrand)
		if ans, ok := appellF1ConjugateLinearMergeCandidate(parsed, "x"); ok {
			t.Fatalf("%s: merge candidate should decline, got %q", integrand, ans)
		}
	}
}

// The pole split on its own, for pole orders 1 to 3 and numeric or symbolic coefficients. The
// (g*x)^m spelling of row 379 reaches it through the pipeline, which first pulls the unit
// (g*x)^m/(g^m*x^m) out (the row test above).
func TestAppellF1QuadraticPoleSplitCandidate0kki6(t *testing.T) {
	for _, integrand := range []string{
		"x^m*(d+h*x)^n/(a+c*x^2)",
		"x^m*(d+h*x)^n/(a+c*x^2)^3",
		"x^(1/3)*sqrt(1+x)/(2-3*x^2)^2",
		"x^m*(d+h*x)^(1/3)/(a+c*x^2)^2",
	} {
		parsed, _ := parser.Parse(integrand)
		ans, ok := appellF1QuadraticPoleSplitCandidate(parsed, "x")
		if !ok {
			t.Fatalf("%s: pole split candidate declined", integrand)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, ans, "x"); !v.Certifies() {
			t.Fatalf("%s: split answer %q not certified: %v", integrand, ans, v.Details)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+ans+")", "x"); v.Certifies() {
			t.Fatalf("%s: an 11/10 copy of the split answer was certified", integrand)
		}
	}
	// Declines: no quadratic pole, two of them, an order above the bound, and a quadratic numerator.
	for _, integrand := range []string{
		"x^(1/3)*sqrt(1+x)/(2-3*x)^2",
		"x^(1/3)*sqrt(1+x)/((2-3*x^2)*(1+x^2))",
		"x^(1/3)*sqrt(1+x)/(2-3*x^2)^4",
		"x^(1/3)*sqrt(1+x)*(2-3*x^2)^2",
	} {
		parsed, _ := parser.Parse(integrand)
		if ans, ok := appellF1QuadraticPoleSplitCandidate(parsed, "x"); ok {
			t.Fatalf("%s: pole split candidate should decline, got %q", integrand, ans)
		}
	}
}

// P^k*M^k = sum_i c_i*(P^i + M^i) with P = 1/(1-u), M = 1/(1+u), checked exactly at u = 1/3.
func TestQuadraticPoleSplitCoefficients0kki6(t *testing.T) {
	p, m := big.NewRat(3, 2), big.NewRat(3, 4)
	pow := func(b *big.Rat, n int) *big.Rat {
		out := big.NewRat(1, 1)
		for i := 0; i < n; i++ {
			out.Mul(out, b)
		}
		return out
	}
	for k := 1; k <= 5; k++ {
		coefs := quadraticPoleSplitCoefficients(int64(k))
		if len(coefs) != k+1 || coefs[0].Sign() != 0 {
			t.Fatalf("k=%d: coefficients %v", k, coefs)
		}
		sum := new(big.Rat)
		for i, c := range coefs {
			term := new(big.Rat).Add(pow(p, i), pow(m, i))
			sum.Add(sum, term.Mul(term, c))
		}
		if want := new(big.Rat).Mul(pow(p, k), pow(m, k)); sum.Cmp(want) != 0 {
			t.Fatalf("k=%d: sum %v, want %v", k, sum, want)
		}
	}
	if got := quadraticPoleSplitCoefficients(2); got[1].Cmp(big.NewRat(1, 4)) != 0 || got[2].Cmp(big.NewRat(1, 4)) != 0 {
		t.Fatalf("k=2: got %v, want 1/4, 1/4", got)
	}
}
