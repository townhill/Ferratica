package polynomial

import (
	"math/big"
	"testing"
	"time"
)

func compTestMinPoly(t *testing.T, s string) *PolyOverField {
	t.Helper()
	p, err := parseStandalonePoly(s, "x")
	if err != nil {
		t.Fatalf("parse %q: %v", s, err)
	}
	return p
}

// verifyEmbeddings re-checks (independently of Compositum's internal check) that the recovered
// generators satisfy their minimal polynomials in ℚ[t]/(MinPoly).
func verifyEmbeddings(t *testing.T, r *CompositumResult, pa, pb *PolyOverField) {
	t.Helper()
	aC, _, _ := rationalCoeffsByDegree(pa)
	bC, _, _ := rationalCoeffsByDegree(pb)
	L := &lField{g: r.MinPoly, tvar: "t"}
	if !L.evalRat(aC, r.AlphaRep).IsZero() {
		t.Errorf("α does not satisfy p_α in ℚ[t]/(MinPoly)")
	}
	if !L.evalRat(bC, r.BetaRep).IsZero() {
		t.Errorf("β does not satisfy p_β in ℚ[t]/(MinPoly)")
	}
}

// TestCompositum covers disjoint, nested, and overlapping field merges, verifying both the
// compositum degree and the exact embeddings.
func TestCompositum(t *testing.T) {
	cases := []struct {
		a, b    string
		wantDeg int
	}{
		{"x^2-2", "x^2-3", 4},   // Q(√2,√3)
		{"x^2-2", "x^3-2", 6},   // Q(√2, ∛2)
		{"x^3-2", "x^2+x+1", 6}, // Q(∛2, ζ₃) = splitting field of x³−2
		{"x^2-2", "x^2-8", 2},   // overlap: √8 = 2√2, compositum stays Q(√2)
		{"x^6-2", "x^6-3", 36},  // independent sextics
		{"x^4-2", "x^6-2", 12},  // shared ∛2/√2 structure: [Q(2^{1/4},2^{1/6}):Q]=12
	}
	for _, tc := range cases {
		t.Run(tc.a+"_"+tc.b, func(t *testing.T) {
			pa := compTestMinPoly(t, tc.a)
			pb := compTestMinPoly(t, tc.b)
			r, ok, err := Compositum(pa, pb, 1000)
			if err != nil || !ok {
				t.Fatalf("Compositum(%s,%s) ok=%v err=%v", tc.a, tc.b, ok, err)
			}
			if r.Degree != tc.wantDeg {
				t.Errorf("degree = %d, want %d", r.Degree, tc.wantDeg)
			}
			verifyEmbeddings(t, r, pa, pb)
		})
	}
}

// TestCompositum_OverlapEmbedding checks the exact dependency recovered in an overlap: for
// (x²−2)⋅(x²−8) the compositum is Q(√2) (degree 2) and β = ±2·α (i.e. √8 = 2√2).
func TestCompositum_OverlapEmbedding(t *testing.T) {
	pa := compTestMinPoly(t, "x^2-2")
	pb := compTestMinPoly(t, "x^2-8")
	r, ok, err := Compositum(pa, pb, 1000)
	if err != nil || !ok {
		t.Fatalf("ok=%v err=%v", ok, err)
	}
	if r.Degree != 2 {
		t.Fatalf("overlap degree = %d, want 2", r.Degree)
	}
	L := &lField{g: r.MinPoly, tvar: "t"}
	twoAlpha := L.mul(r.AlphaRep, L.cst(big.NewRat(2, 1)))
	if !r.BetaRep.Sub(twoAlpha).IsZero() && !r.BetaRep.Add(twoAlpha).IsZero() {
		t.Errorf("expected β = ±2·α (√8 = 2√2), got α=%s β=%s", r.AlphaRep.String(), r.BetaRep.String())
	}
}

// TestCompositum_StructuralBudgetDecline confirms the deterministic dimension bound is a
// clean typed decline. Scheduler time is intentionally absent from the primitive-element
// construction.
func TestCompositum_StructuralBudgetDecline(t *testing.T) {
	pa := compTestMinPoly(t, "x^6-2")
	pb := compTestMinPoly(t, "x^6-3")
	r, ok, err := Compositum(pa, pb, 10)
	if err != nil {
		t.Fatalf("structural decline must not error: %v", err)
	}
	if ok || r != nil {
		t.Fatalf("expected typed structural decline, got ok=%v", ok)
	}
}

func TestCompositumWithDeadlineDoesNotSelectResult(t *testing.T) {
	pa := compTestMinPoly(t, "x^2-2")
	pb := compTestMinPoly(t, "x^2-3")
	r, ok, err := CompositumWithDeadline(pa, pb, 16, time.Now().Add(-time.Hour))
	if err != nil || !ok || r == nil {
		t.Fatalf("expired compatibility deadline changed exact construction: ok=%v err=%v", ok, err)
	}
	if r.Degree != 4 {
		t.Fatalf("compositum degree: got %d, want 4", r.Degree)
	}
}
