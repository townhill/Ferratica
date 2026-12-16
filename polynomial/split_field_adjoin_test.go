package polynomial

import (
	"math/big"
	"testing"
)

// Tests for AdjoinRootOfPolynomial (split_field_adjoin.go, Ferratica-y7kl).

func adjoinTestPoly(coeffs ...int64) *PolyOverField {
	p := NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == 0 {
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(c, 1)), i))
	}
	return p
}

// Q(w), w^2 + w + 1 = 0, adjoining a root of z^3 + 2: the field Q(w, 2^(1/3)) of dimension 6, a root
// that really satisfies z^3 + 2, and the carried residue (w) re-expressed so that it still satisfies
// z^2 + z + 1.
func TestAdjoinRootOfPolynomial_AdjoinsOneRootAndCarriesElements(t *testing.T) {
	quad := adjoinTestPoly(1, 1, 1)
	sf, ok, err := BuildSplitField(quad, "z", 24)
	if err != nil || !ok || sf == nil || sf.Dim != 2 {
		t.Fatalf("Q(w): ok=%v err=%v", ok, err)
	}
	cubic := adjoinTestPoly(2, 0, 0, 1)
	carry := [][]*big.Rat{sf.Roots[0], sf.Roots[1]}
	sf2, carried, root, ok, err := AdjoinRootOfPolynomial(cubic, sf, carry, 24)
	if err != nil || !ok || sf2 == nil {
		t.Fatalf("AdjoinRootOfPolynomial: ok=%v err=%v", ok, err)
	}
	if sf2.Dim != 6 {
		t.Fatalf("dimension %d, want 6 (ONE root adjoined, not the splitting field)", sf2.Dim)
	}
	if val, vok := sf2.EvalRationalPolyAtRoot(cubic, root); !vok || !sf2.IsZeroVec(val) {
		t.Errorf("the adjoined element is not a root of z^3 + 2")
	}
	if len(carried) != 2 {
		t.Fatalf("carried %d elements, want 2", len(carried))
	}
	for i, c := range carried {
		if val, vok := sf2.EvalRationalPolyAtRoot(quad, c); !vok || !sf2.IsZeroVec(val) {
			t.Errorf("carried element %d no longer satisfies z^2 + z + 1 in the extended field", i)
		}
	}
	for i, c := range sf2.Roots {
		if val, vok := sf2.EvalRationalPolyAtRoot(quad, c); !vok || !sf2.IsZeroVec(val) {
			t.Errorf("remapped root %d of the base field no longer satisfies z^2 + z + 1", i)
		}
	}
	// The relations survive: w and the new root generate cube roots of -2 (w*root is another one).
	prod, pok := sf2.Mul(carried[0], root)
	if !pok {
		t.Fatalf("field multiplication failed")
	}
	if val, vok := sf2.EvalRationalPolyAtRoot(cubic, prod); !vok || !sf2.IsZeroVec(val) {
		t.Errorf("w * root is not another root of z^3 + 2")
	}
}

// A polynomial that already has a root in the field adjoins nothing.
func TestAdjoinRootOfPolynomial_NoExtensionWhenARootExists(t *testing.T) {
	sf, ok, err := BuildSplitField(adjoinTestPoly(1, 1, 1), "z", 24)
	if err != nil || !ok {
		t.Fatalf("Q(w): %v", err)
	}
	p := adjoinTestPoly(-1, 0, 0, 1) // z^3 - 1
	sf2, _, root, ok, err := AdjoinRootOfPolynomial(p, sf, nil, 24)
	if err != nil || !ok || sf2 != sf {
		t.Fatalf("a root exists in Q(w): ok=%v err=%v sameField=%v", ok, err, sf2 == sf)
	}
	if val, vok := sf.EvalRationalPolyAtRoot(p, root); !vok || !sf.IsZeroVec(val) {
		t.Errorf("the returned element is not a root of z^3 - 1")
	}
}

// The dimension guard is a decline, not an error and not a wrong field.
func TestAdjoinRootOfPolynomial_RespectsTheDimensionBudget(t *testing.T) {
	sf, ok, err := BuildSplitField(adjoinTestPoly(1, 1, 1), "z", 24)
	if err != nil || !ok {
		t.Fatalf("Q(w): %v", err)
	}
	sf2, _, _, ok, err := AdjoinRootOfPolynomial(adjoinTestPoly(2, 0, 0, 1), sf, nil, 5)
	if err != nil || ok || sf2 != nil {
		t.Errorf("dimension 6 > budget 5 must be a decline: ok=%v err=%v", ok, err)
	}
	if _, _, _, ok, _ := AdjoinRootOfPolynomial(nil, sf, nil, 24); ok {
		t.Errorf("a nil polynomial must be a decline")
	}
	if _, _, _, ok, _ := AdjoinRootOfPolynomial(adjoinTestPoly(5), sf, nil, 24); ok {
		t.Errorf("a constant polynomial has no root to adjoin")
	}
}
