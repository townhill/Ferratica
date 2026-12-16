package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// For y^2 - x^3 the characteristic polynomial is c^2-1 with roots ±1. Those two roots are the
// two DETERMINATIONS t -> ±t of a single ramified cycle, not two places: the cusp has exactly
// ONE place above x = 0, of ramification 2 (Ferratica-lk3l; Schultz,
// pdf/done/IntegrationOnCurves.md:54 — an expansion of ramification r "gives r solutions for y",
// and it is the cycles "whose values of r total n"). PuiseuxExpansion therefore emits one branch
// per cycle, and sum(e) over the branches must be deg_y(F) = 2.
func TestPuiseuxExpansion_LeadingTerms(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	constTerm := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(-1, 1))))
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	F := y2.Add(constTerm)

	branches, err := PuiseuxExpansion(F, "x", "y", 1)
	if err != nil {
		t.Fatalf("PuiseuxExpansion errored: %v", err)
	}
	if len(branches) == 0 {
		t.Fatalf("expected branches for cusp")
	}
	if len(branches) != 1 {
		got := make([]string, 0, len(branches))
		for _, b := range branches {
			if b != nil && len(b.Coefficients) > 0 {
				got = append(got, b.Coefficients[0].RatString())
			}
		}
		t.Fatalf("expected ONE cycle above the cusp, got %d branches with leading coefficients %v",
			len(branches), got)
	}
	b := branches[0]
	if b == nil || len(b.Coefficients) == 0 {
		t.Fatalf("empty branch")
	}
	// Either determination is an acceptable representative of the cycle; the codebase keeps the
	// first characteristic root, which is +1 here.
	if lead := b.Coefficients[0]; lead.Cmp(big.NewRat(1, 1)) != 0 && lead.Cmp(big.NewRat(-1, 1)) != 0 {
		t.Fatalf("leading coefficient %v, want a determination of the cycle (±1)", lead)
	}
	if b.Ramification != 2 {
		t.Fatalf("ramification %d, want 2 (sum of e over the cycles must be deg_y F = 2)", b.Ramification)
	}
	if b.InitialExp == nil || b.InitialExp.Cmp(big.NewRat(3, 2)) != 0 {
		t.Fatalf("initial exponent %v, want 3/2", b.InitialExp)
	}
}
