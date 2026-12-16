package polynomial

import "testing"

func TestReducedGroebnerBasis_TwistedCubic_Example21_32(t *testing.T) {
	// Source: pdf/done/Modern Computer Algebra.md Example 21.32 (L16727-L16733)
	// says G = { y - x^2, z - x^3 } is a Groebner basis for lex with y ≻ z ≻ x.
	order := MonomialOrder{Kind: MonomialOrderLex, Vars: []string{"y", "z", "x"}}

	x := NewPolyVar("x")
	y := NewPolyVar("y")
	z := NewPolyVar("z")

	f1 := y.Sub(x.Mul(x))        // y - x^2
	f2 := z.Sub(x.Mul(x).Mul(x)) // z - x^3

	basis, err := ReducedGroebnerBasis([]*PolyMV{f1, f2}, order)
	if err != nil {
		t.Fatalf("ReducedGroebnerBasis returned error: %v", err)
	}
	if len(basis) != 2 {
		t.Fatalf("expected basis size 2, got %d: %#v", len(basis), basis)
	}
	if !polyMVEqual(basis[0], f1) || !polyMVEqual(basis[1], f2) {
		t.Fatalf("unexpected reduced basis: got=[%v, %v] want=[%v, %v]", basis[0], basis[1], f1, f2)
	}
}

func TestReducedGroebnerBasis_AddsSPolynomial(t *testing.T) {
	// A small ideal where Buchberger must adjoin a polynomial:
	// I = <x*y - 1, y^2 - 1> in Q[x,y], lex with x ≻ y.
	order := MonomialOrder{Kind: MonomialOrderLex, Vars: []string{"x", "y"}}

	x := NewPolyVar("x")
	y := NewPolyVar("y")

	f1 := x.Mul(y).Sub(polyOne) // x*y - 1
	f2 := y.Mul(y).Sub(polyOne) // y^2 - 1

	basis, err := ReducedGroebnerBasis([]*PolyMV{f1, f2}, order)
	if err != nil {
		t.Fatalf("ReducedGroebnerBasis returned error: %v", err)
	}
	if len(basis) != 2 {
		t.Fatalf("expected basis size 2, got %d: %#v", len(basis), basis)
	}

	want1 := x.Sub(y)              // x - y
	want2 := y.Mul(y).Sub(polyOne) // y^2 - 1

	// Basis is sorted by leading term descending.
	if !polyMVEqual(basis[0], want1) || !polyMVEqual(basis[1], want2) {
		t.Fatalf("unexpected reduced basis: got=[%v, %v] want=[%v, %v]", basis[0], basis[1], want1, want2)
	}

	// Groebner basis check: all S-polynomials reduce to 0.
	observedVars := densePolysVarsUnion(polyMVsToDense(basis))
	normalizedOrder, err := order.normalizeVars(observedVars)
	if err != nil {
		t.Fatalf("normalize order: %v", err)
	}
	cache := make(map[string]map[string]int)

	s, err := polyMVSPolynomial(basis[0], basis[1], normalizedOrder, cache)
	if err != nil {
		t.Fatalf("S-polynomial failed: %v", err)
	}
	_, r, err := PolyMVDivisionWithRemainder(s, basis, normalizedOrder)
	if err != nil {
		t.Fatalf("division failed: %v", err)
	}
	if r != nil && !r.IsZero() {
		t.Fatalf("S-polynomial remainder should be 0; got %v", r)
	}
}
