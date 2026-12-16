package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-3p5a: name what a non-elementary algebraic integral IS.
//
// For omega = P(x) dx / (D(x) sqrt(f)) on y^2 = f with f squarefree of degree d and
// g = floor((d-1)/2):
//
//	d odd  -- one ramified place at infinity: v(omega) = -2i + d - 3
//	d even -- two unramified places:          v(omega) = -i + d/2 - 2
//
// so x^i dx/y is holomorphic iff i <= g-1 in both cases.

func TestClassifyElllipticKindsOnOddDegree(t *testing.T) {
	cases := []struct{ expr, wantKind string }{
		// dx/y on a cubic is the classic first-kind elliptic integral.
		{"1/sqrt(x^3+x+1)", "first"},
		// x dx/y is the classic second-kind differential.
		{"x/sqrt(x^3+x+1)", "second"},
		{"x^2/sqrt(x^3+x+1)", "second"},
		// A finite pole with nonzero residue is third kind.
		{"1/((x-1)*sqrt(x^3+x+1))", "third"},
	}
	for _, tc := range cases {
		got, err := AlgebraicIntegralClassificationString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if !strings.Contains(got, "genus 1;") {
			t.Fatalf("%s: a cubic radicand gives genus 1; got %q", tc.expr, got)
		}
		if !strings.Contains(got, "of the "+tc.wantKind+" kind") {
			t.Fatalf("%s: got %q, want the %s kind", tc.expr, got, tc.wantKind)
		}
	}
}

// TestClassifyEvenDegreeInfinityIsThirdKind pins the case that is easy to get wrong. On a QUARTIC
// (deg f even) there are two places at infinity, and x dx/y has a simple pole at each with nonzero
// residue -- so it is third kind, NOT second, even though the same integrand over a cubic is
// second kind.
func TestClassifyEvenDegreeInfinityIsThirdKind(t *testing.T) {
	got, err := AlgebraicIntegralClassificationString("x/sqrt(x^4+x+1)", "x")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "of the third kind") {
		t.Fatalf("x dx/y on a quartic has residues at the two infinite places; got %q", got)
	}
	// The same shape over a cubic is second kind, which is the contrast worth pinning.
	got, err = AlgebraicIntegralClassificationString("x/sqrt(x^3+x+1)", "x")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "of the second kind") {
		t.Fatalf("x dx/y on a cubic has no residue at the single ramified infinite place; got %q", got)
	}
}

// TestFirstKindMonomialCountEqualsGenus is the structural oracle: the monomials x^i dx/y that
// classify as FIRST kind are exactly i = 0..g-1, so counting them must reproduce the genus. This
// ties the classifier to the same holomorphic-differential bound used for the superelliptic basis.
func TestFirstKindMonomialCountEqualsGenus(t *testing.T) {
	cases := []struct {
		radicand string
		wantG    int
	}{
		{"x^3+x+1", 1},
		{"x^4+x+1", 1},
		{"x^5+x+1", 2},
		{"x^6+x+1", 2},
		{"x^7+x+1", 3},
		{"x^8+x+1", 3},
	}
	for _, tc := range cases {
		first := 0
		for i := 0; i < 10; i++ {
			num := "1"
			if i == 1 {
				num = "x"
			} else if i > 1 {
				num = "x^" + itoaForTest(i)
			}
			got, err := AlgebraicIntegralClassificationString(num+"/sqrt("+tc.radicand+")", "x")
			if err != nil {
				continue // higher powers may decline; only the first-kind count matters here
			}
			if strings.Contains(got, "of the first kind") {
				first++
			}
		}
		if first != tc.wantG {
			t.Fatalf("y^2 = %s: %d monomials classify as first kind, want the genus %d",
				tc.radicand, first, tc.wantG)
		}
		// And the reported genus must agree.
		got, err := AlgebraicIntegralClassificationString("1/sqrt("+tc.radicand+")", "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.radicand, err)
		}
		if !strings.Contains(got, "genus "+itoaForTest(tc.wantG)+";") {
			t.Fatalf("y^2 = %s: got %q, want genus %d", tc.radicand, got, tc.wantG)
		}
	}
}

// TestClassifierNamesHyperellipticAboveGenusOne checks the naming, since "elliptic integral" is
// only correct at genus 1.
func TestClassifierNamesHyperellipticAboveGenusOne(t *testing.T) {
	got, err := AlgebraicIntegralClassificationString("1/sqrt(x^5+x+1)", "x")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "hyperelliptic Abelian integral") {
		t.Fatalf("genus 2 must not be called an elliptic integral; got %q", got)
	}
	got, err = AlgebraicIntegralClassificationString("1/sqrt(x^3+x+1)", "x")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "elliptic integral") || strings.Contains(got, "hyperelliptic") {
		t.Fatalf("genus 1 is an elliptic integral; got %q", got)
	}
}

// TestClassifierDeclinesOutsideItsProof: the classifier must refuse the cases it cannot prove
// rather than guess -- genus 0 (elementary), non-squarefree radicands (singular curve), several
// radicals, and the even-degree high-pole case whose residues need a Laurent expansion.
func TestClassifierDeclinesOutsideItsProof(t *testing.T) {
	cases := []struct{ expr, wantMsg string }{
		{"1/sqrt(x^2+1)", "genus 0"},
		// (x^2+1)^2 expanded, so it parses as a polynomial and reaches the squarefree check.
		{"1/sqrt(x^4+2*x^2+1)", "squarefree"},
		{"1/(sqrt(x^3+1)*sqrt(x^5+1))", "single hyperelliptic radical"},
		// deg f even with deg P > g: higher-order poles at infinity, residues undecided here.
		{"x^3/sqrt(x^4+x+1)", "Laurent"},
		{"1/(x+exp(x))", "no square root"},
	}
	for _, tc := range cases {
		_, err := AlgebraicIntegralClassificationString(tc.expr, "x")
		if err == nil {
			t.Fatalf("%s: expected a decline", tc.expr)
		}
		if !strings.Contains(err.Error(), tc.wantMsg) {
			t.Fatalf("%s: got %q, want a decline mentioning %q", tc.expr, err, tc.wantMsg)
		}
	}
}
