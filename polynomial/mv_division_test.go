package polynomial

import (
	"math/big"
	"testing"
)

func TestMCAAlgorithm21_11_MultivariateDivisionWithRemainder_Example21_9(t *testing.T) {
	// Source: pdf/done/Modern Computer Algebra.md Example 21.9 (L16425-L16434),
	// with deterministic choice of smallest i when multiple divisors apply (L16476-L16480).
	//
	// Order: lex with x > y.
	order := MonomialOrder{Kind: MonomialOrderLex, Vars: []string{"x", "y"}}

	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// f = x*y^2 + 1
	f := x.Mul(y.Mul(y)).Add(polyOne)
	// f1 = x*y + 1
	f1 := x.Mul(y).Add(polyOne)
	// f2 = y + 1
	f2 := y.Add(polyOne)

	qs, r, err := PolyMVDivisionWithRemainder(f, []*PolyMV{f1, f2}, order)
	if err != nil {
		t.Fatalf("division returned error: %v", err)
	}
	if len(qs) != 2 {
		t.Fatalf("expected 2 quotients, got %d", len(qs))
	}

	wantQ1 := y
	wantQ2 := NewPolyConst(big.NewRat(-1, 1))
	wantR := NewPolyConst(big.NewRat(2, 1))

	if !polyMVEqual(qs[0], wantQ1) {
		t.Fatalf("q1 mismatch: got=%v want=%v", qs[0], wantQ1)
	}
	if !polyMVEqual(qs[1], wantQ2) {
		t.Fatalf("q2 mismatch: got=%v want=%v", qs[1], wantQ2)
	}
	if !polyMVEqual(r, wantR) {
		t.Fatalf("remainder mismatch: got=%v want=%v", r, wantR)
	}

	// Invariant check: f = q1*f1 + q2*f2 + r
	reconstructed := qs[0].Mul(f1).Add(qs[1].Mul(f2)).Add(r)
	if !polyMVEqual(reconstructed, f) {
		t.Fatalf("reconstruction failed: got=%v want=%v", reconstructed, f)
	}

	// Remainder property: no monomial in r divisible by any lt(fi)
	fDense := polyMVToDense(f)
	f1Dense := polyMVToDense(f1)
	f2Dense := polyMVToDense(f2)
	observed := densePolysVarsUnion([]densePoly{fDense, f1Dense, f2Dense})
	normalizedOrder, err := order.normalizeVars(observed)
	if err != nil {
		t.Fatalf("normalize order: %v", err)
	}
	cache := make(map[string]map[string]int)
	lt1, err := densePolyLeadingTerm(f1Dense, normalizedOrder, cache)
	if err != nil {
		t.Fatalf("lt(f1): %v", err)
	}
	lt2, err := densePolyLeadingTerm(f2Dense, normalizedOrder, cache)
	if err != nil {
		t.Fatalf("lt(f2): %v", err)
	}
	rDense := polyMVToDense(r)
	for k := range rDense {
		exp := decodeMonomialCached(k, cache)
		if expMapDivides(lt1.exp, exp) || expMapDivides(lt2.exp, exp) {
			t.Fatalf("remainder term %q is divisible by a divisor leading term", k)
		}
	}
}

func TestMCAAlgorithm21_11_MultivariateDivisionWithRemainder_Example21_10(t *testing.T) {
	// Source: pdf/done/Modern Computer Algebra.md Example 21.10 (L16435-L16439),
	// deterministic smallest-i choice yields:
	//   f = (x+y)*f1 + 1*f2 + (x+y+1)
	// with lex order x > y.
	order := MonomialOrder{Kind: MonomialOrderLex, Vars: []string{"x", "y"}}

	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// f = x^2*y + x*y^2 + y^2
	f := NewPolyMVTerm("x", 2).Mul(y).Add(x.Mul(y.Mul(y))).Add(y.Mul(y))
	// f1 = x*y - 1
	f1 := x.Mul(y).Sub(polyOne)
	// f2 = y^2 - 1
	f2 := y.Mul(y).Sub(polyOne)

	qs, r, err := PolyMVDivisionWithRemainder(f, []*PolyMV{f1, f2}, order)
	if err != nil {
		t.Fatalf("division returned error: %v", err)
	}
	if len(qs) != 2 {
		t.Fatalf("expected 2 quotients, got %d", len(qs))
	}

	wantQ1 := x.Add(y)
	wantQ2 := polyOne
	wantR := x.Add(y).Add(polyOne)

	if !polyMVEqual(qs[0], wantQ1) {
		t.Fatalf("q1 mismatch: got=%v want=%v", qs[0], wantQ1)
	}
	if !polyMVEqual(qs[1], wantQ2) {
		t.Fatalf("q2 mismatch: got=%v want=%v", qs[1], wantQ2)
	}
	if !polyMVEqual(r, wantR) {
		t.Fatalf("remainder mismatch: got=%v want=%v", r, wantR)
	}

	reconstructed := qs[0].Mul(f1).Add(qs[1].Mul(f2)).Add(r)
	if !polyMVEqual(reconstructed, f) {
		t.Fatalf("reconstruction failed: got=%v want=%v", reconstructed, f)
	}

	// Remainder property: no monomial in r divisible by any lt(fi)
	fDense := polyMVToDense(f)
	f1Dense := polyMVToDense(f1)
	f2Dense := polyMVToDense(f2)
	observed := densePolysVarsUnion([]densePoly{fDense, f1Dense, f2Dense})
	normalizedOrder, err := order.normalizeVars(observed)
	if err != nil {
		t.Fatalf("normalize order: %v", err)
	}
	cache := make(map[string]map[string]int)
	lt1, err := densePolyLeadingTerm(f1Dense, normalizedOrder, cache)
	if err != nil {
		t.Fatalf("lt(f1): %v", err)
	}
	lt2, err := densePolyLeadingTerm(f2Dense, normalizedOrder, cache)
	if err != nil {
		t.Fatalf("lt(f2): %v", err)
	}
	rDense := polyMVToDense(r)
	for k := range rDense {
		exp := decodeMonomialCached(k, cache)
		if expMapDivides(lt1.exp, exp) || expMapDivides(lt2.exp, exp) {
			t.Fatalf("remainder term %q is divisible by a divisor leading term", k)
		}
	}
}
