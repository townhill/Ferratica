package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

// RUBI batch 22, corpus row (a+b*log(c*(d+e*x^(2/3))^n))^2/x^6 (Ferratica-1y6g9 item 2). After x = t^3 the
// by-parts remainder has the denominator t^k*(e*t^2+d), irreducible over Q(params) in its quadratic factor.
// decomposeMonomialQuadratic used to reject it on TOTAL degree > 8; the limit that matters is the degree of the
// cofactor of t^k. The Laurent coefficients at 0 now come from an exact power-series quotient.

// The even pole orders reach the log-polylog engine (odd ones are answered earlier by w = t^2). k = 12 is the last
// order the structural reader takes; 14 and above use the partial-fraction fallback.
func TestLogPolylogHighPoleOverIrreducibleQuadratic(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "n"}
	for _, k := range []int{12, 14, 16, 18, 20} {
		expr := fmt.Sprintf("3*(a+b*log(c*(d+e*x^2)^n))^2/x^%d", k)
		t.Run(expr, func(t *testing.T) {
			answer := lpRoundThreeAnswer(t, expr, params)
			if !strings.Contains(answer, "polylog") {
				t.Fatalf("%s: expected a dilogarithm term, got %s", expr, answer)
			}
		})
	}
}

// Variations of the family: a linear cofactor, a first-power log, and a non-monomial numerator.
func TestLogPolylogHighPoleVariations(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"(a+b*log(c*(d+e*x^2)^n))/(x^14*(d+e*x^2))", []string{"a", "b", "c", "d", "e", "n"}},
		{"(a+b*log(c*(d+e*x)^n))^2/x^11", []string{"a", "b", "c", "d", "e", "n"}},
		{"(1+x)*(a+b*log(c*(d+e*x^2)^n))^2/x^14", []string{"a", "b", "c", "d", "e", "n"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) { lpRoundThreeAnswer(t, tc.expr, tc.params) })
	}
}

// The corpus row through the public pipeline: an answer that differentiates back to the integrand, not an
// undecided result. RubiResultEquivalent certifies against the integrand, so no reference answer is needed.
func TestLogPolylogHighPoleCorpusRow(t *testing.T) {
	expr := "(a+b*log(c*(d+e*x^(2/3))^n))^2/x^6"
	got, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d", "e", "n"})
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if strings.Contains(got, UndecidedIntegralText) || strings.Contains(got, "Non-elementary") {
		t.Fatalf("%s: no answer: %s", expr, got)
	}
	if !RubiResultEquivalent(expr, "x", got, "") {
		t.Fatalf("%s: answer does not certify against the integrand: %s", expr, got)
	}
}

// lpSeriesQuotient against a hand computation: (1+2x)/(1-x+x^2) = 1 + 3x + 2x^2 + O(x^3).
func TestLpSeriesQuotient(t *testing.T) {
	b := NewFieldBuilderWithParams("x", nil)
	build := func(s string) *PolyOverField {
		t.Helper()
		parsed, err := parseStandaloneExpr(s)
		if err != nil {
			t.Fatalf("parse %q: %v", s, err)
		}
		rf, err := b.BuildNormalized(parsed)
		if err != nil || rf == nil {
			t.Fatalf("build %q: %v", s, err)
		}
		return convertPolyMVToPolyOverField(rf.Simplify().Num, "x")
	}
	r := build("1+2*x")
	gs, ok := lpSeriesQuotient(r, build("x^3*(1-x+x^2)"), 3, 5)
	if !ok {
		t.Fatal("declined")
	}
	for j, w := range []string{"1", "3", "2"} {
		if got := gs[j].Simplify().String(); got != w {
			t.Fatalf("g_%d = %s, want %s", j, got, w)
		}
	}
	// Q(0) = 0 is outside the contract: the caller must have removed every power of x.
	if _, ok := lpSeriesQuotient(r, build("x^3*(x+x^2)"), 3, 5); ok {
		t.Fatal("accepted a cofactor vanishing at 0")
	}
}
