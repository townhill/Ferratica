package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func bdrRF(num, den *polynomial.PolyMV) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(num, den)
}

// TestRewriteToStandardBaseDerivation pins the rewrite ∫f dx = ∫(f/D(u)) du: it fires only when
// D(u) and the integrand lie in K(u)(y) with K the constants, scales the denominator by D(u) and
// hands back d/du; a lower non-constant generator (x) in D(u) or in the integrand declines.
func TestRewriteToStandardBaseDerivation(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	u := polynomial.NewPolyVar("u")
	f := polynomial.NewPolyVar("f")
	x := polynomial.NewPolyVar("x")
	// D(u) = (f/2)(1+u²): tan half-angle of e + f·x.
	h := bdrRF(f.Mul(one.Add(u.Mul(u))), polynomial.NewPolyConst(big.NewRat(2, 1)))
	// y² = c(1+u²)
	c := polynomial.NewPolyVar("c")
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(bdrRF(c.Mul(one.Add(u.Mul(u))).Neg(), one)))
	fNum := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1)
	fDen := polynomial.NewPolyOverFieldConst(bdrRF(u.Sub(one), one))

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(), "u": h,
		"f": polynomial.NewRationalZero(), "c": polynomial.NewRationalZero(),
	}}
	rw, ok := rewriteToStandardBaseDerivation(fNum, fDen, minPoly, "u", "y", D, nil)
	if !ok {
		t.Fatal("rewrite declined on an integrand in K(u)(y)")
	}
	if got := rw.D.VarDeriv["u"]; got == nil || !got.IsOne() {
		t.Fatalf("D'(u) = %v, want 1", got)
	}
	if !rw.h.Sub(h).Simplify().IsZero() {
		t.Fatalf("h = %v, want %v", rw.h, h)
	}
	// fDen' = fDen·h: (u−1)·(f/2)(1+u²)
	wantDen := bdrRF(u.Sub(one).Mul(f).Mul(one.Add(u.Mul(u))), polynomial.NewPolyConst(big.NewRat(2, 1)))
	if rw.fDen.Const == nil || !rw.fDen.Const.Sub(wantDen).Simplify().IsZero() {
		t.Fatalf("scaled denominator = %v, want %v", rw.fDen, wantDen)
	}
	if rw.field == nil || rw.field.BaseVar != "u" || rw.field.DerivOp.VarDeriv["f"] == nil || !rw.field.DerivOp.VarDeriv["f"].IsZero() {
		t.Fatalf("field = %+v, want K(u) with f constant", rw.field)
	}

	// D(u) = 1 already: nothing to do.
	D1 := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"u": polynomial.NewRationalOne()}}
	if _, ok := rewriteToStandardBaseDerivation(fNum, fDen, minPoly, "u", "y", D1, nil); ok {
		t.Fatal("rewrite fired although D(u) = 1")
	}
	// D(u) = 2·x·u (u = exp(x²)): x is not a constant, so this is not Trager's setting.
	Dx := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(), "u": bdrRF(polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(x).Mul(u), one),
	}}
	if _, ok := rewriteToStandardBaseDerivation(fNum, fDen, minPoly, "u", "y", Dx, nil); ok {
		t.Fatal("rewrite fired although D(u) involves the non-constant x")
	}
	// The integrand carries x itself.
	fNumX := polynomial.NewPolyOverFieldMonomial("y", bdrRF(x, one), 1)
	if _, ok := rewriteToStandardBaseDerivation(fNumX, fDen, minPoly, "u", "y", D, nil); ok {
		t.Fatal("rewrite fired although the integrand involves the non-constant x")
	}
}
