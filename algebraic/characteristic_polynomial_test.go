package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// polyMVEqual checks structural equality of two PolyMV polynomials.
func polyMVEqual(p, q *polynomial.PolyMV) bool {
	if p == nil || q == nil {
		return p == q
	}
	if p.Var != q.Var {
		return false
	}
	if (p.Const == nil) != (q.Const == nil) {
		return false
	}
	if p.Const != nil && q.Const != nil && p.Const.Cmp(q.Const) != 0 {
		return false
	}
	// Compare term lists
	for pt, qt := p.Head, q.Head; ; {
		if (pt == nil) != (qt == nil) {
			return false
		}
		if pt == nil {
			break
		}
		if pt.Exp != qt.Exp {
			return false
		}
		if !polyMVEqual(pt.Coeff, qt.Coeff) {
			return false
		}
		pt, qt = pt.Next, qt.Next
	}
	return true
}

// For y^2 - x^3 = 0, the edge characteristic polynomial should be c^2 - 1.
func TestCharacteristicPolynomial_Cusp(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	constTerm := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(-1, 1))))
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	F := y2.Add(constTerm)

	np := ComputeNewtonPolygon(F, "x", "y")
	if np == nil || len(np.Edges) == 0 {
		t.Fatalf("expected edge")
	}
	cp := np.Edges[0].CharacteristicPolynomial(F, "x", "y")
	if cp == nil {
		t.Fatalf("nil characteristic polynomial")
	}
	// Build c^2 - 1 manually
	c := polynomial.NewPolyVar("c")
	termC2 := c.Mul(c)
	expected := termC2.Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))
	if !polyMVEqual(cp, expected) && !polyMVEqual(cp, expected.Neg()) {
		t.Fatalf("expected ±%v, got %v", expected, cp)
	}
}
