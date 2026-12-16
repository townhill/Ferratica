package polynomial

import (
	"math/big"
	"testing"
)

// TestToPolyMVOK_ExactCancellationAfterSimplify pins the fix for the
// ToPolyMV panic surfaced by IntegrateStringWithParams("x^3*(a+b*x)^(1/3)",
// "x", []string{"a","b"}): a coefficient can arrive at ToPolyMVOK as an
// UNSIMPLIFIED rational function, e.g. -a*b^3 / b^2, whose denominator is
// not (syntactically) constant even though it exactly cancels to the
// polynomial -a*b. Whether a coefficient is "polynomial" must be decided by
// exact division after canonical (GCD) simplification, not by the shape of
// the numerator/denominator it happened to be built from.
func TestToPolyMVOK_ExactCancellationAfterSimplify(t *testing.T) {
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	negOne := NewPolyConst(big.NewRat(-1, 1))

	// Build -a*b^3 / b^2 directly via struct literal, bypassing
	// NewRationalFunc (which would simplify it immediately) so the
	// RationalFunc genuinely carries a non-constant denominator (b^2).
	aTimesB3 := a.Mul(b).Mul(b).Mul(b) // a*b^3
	num := negOne.Mul(aTimesB3)        // -a*b^3
	den := b.Mul(b)                    // b^2
	unsimplified := &RationalFunc{Num: num, Den: den}

	if unsimplified.Den.IsConstant() {
		t.Fatalf("test setup: expected a non-constant denominator, got %v", unsimplified.Den)
	}

	// p = (-a*b^3/b^2) * x^1 — a PolyOverField in "x" whose sole coefficient
	// is the unsimplified rational function above.
	p := NewPolyOverFieldMonomial("x", unsimplified, 1)

	got, ok := p.ToPolyMVOK()
	if !ok {
		t.Fatalf("ToPolyMVOK should succeed after exact cancellation of -a*b^3/b^2 to -a*b")
	}

	x := NewPolyVar("x")
	want := negOne.Mul(a).Mul(b).Mul(x) // -a*b*x

	if diff := got.Sub(want); !diff.IsZero() {
		t.Fatalf("ToPolyMVOK result = %v, want %v (i.e. -a*b*x)", got.String(), want.String())
	}

	// Sanity check: a genuinely non-polynomial coefficient (a/b, no common
	// factor to cancel) must still decline rather than being accepted.
	genuinelyNonPoly := &RationalFunc{Num: a, Den: b}
	p2 := NewPolyOverFieldMonomial("x", genuinelyNonPoly, 1)
	if _, ok := p2.ToPolyMVOK(); ok {
		t.Fatalf("ToPolyMVOK should decline on genuinely non-polynomial coefficient a/b")
	}
}
