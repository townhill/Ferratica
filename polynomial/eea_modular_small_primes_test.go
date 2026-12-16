package polynomial

import (
	"math/big"
	"testing"
)

func TestPolyExtendedGCDModularSmallPrimes_UnivariateQx(t *testing.T) {
	x := NewPolyOverFieldMonomial("x", rationalOne, 1)
	one := NewPolyOverFieldConst(rationalOne)
	two := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
	three := NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))

	gWant := x.Add(one)
	a := gWant.Mul(x.Mul(x).Add(two))
	b := gWant.Mul(x.Mul(x).Add(x).Add(three))

	s, tCoeff, g, err := PolyExtendedGCDModularSmallPrimes(a, b)
	if err != nil {
		t.Fatalf("PolyExtendedGCDModularSmallPrimes failed: %v", err)
	}
	assertBezoutIdentity(t, s, tCoeff, g, a, b)

	if g.Degree() != 1 {
		t.Fatalf("expected gcd degree 1, got %d", g.Degree())
	}
	if !normalizePolyOverFieldInput(g.Sub(gWant)).IsZero() {
		t.Fatalf("unexpected gcd: got %v want %v", g, gWant)
	}
}

func TestPolyMVExtendedGCDModularSmallPrimes_BivariateWrapper(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	one := NewPolyConst(big.NewRat(1, 1))

	aMV := x.Add(one).Mul(y.Add(one)) // (x+1)(y+1)
	bMV := x.Mul(aMV)                 // x(x+1)(y+1)

	s, tCoeff, g, err := PolyMVExtendedGCDModularSmallPrimes(aMV, bMV, "x")
	if err != nil {
		t.Fatalf("PolyMVExtendedGCDModularSmallPrimes failed: %v", err)
	}

	aPOF, err := PolyMVToPolyOverFieldSafe(aMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(a) failed: %v", err)
	}
	bPOF, err := PolyMVToPolyOverFieldSafe(bMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(b) failed: %v", err)
	}

	assertBezoutIdentity(t, s, tCoeff, g, aPOF, bPOF)
	if g.Degree() != 1 {
		t.Fatalf("expected gcd degree 1 in x, got %d", g.Degree())
	}
}

func TestPolyMVExtendedGCDModularSmallPrimesInterpolate_Bivariate(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	one := NewPolyConst(big.NewRat(1, 1))

	aMV := x.Add(one).Mul(y.Add(one)) // (x+1)(y+1)
	bMV := x.Mul(aMV)                 // x(x+1)(y+1)

	s, tCoeff, g, err := polyMVExtendedGCDModularSmallPrimesInterpolate(aMV, bMV, "x")
	if err != nil {
		t.Fatalf("polyMVExtendedGCDModularSmallPrimesInterpolate failed: %v", err)
	}

	aPOF, err := PolyMVToPolyOverFieldSafe(aMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(a) failed: %v", err)
	}
	bPOF, err := PolyMVToPolyOverFieldSafe(bMV, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(b) failed: %v", err)
	}
	assertBezoutIdentity(t, s, tCoeff, g, aPOF, bPOF)
}

func assertBezoutIdentity(t *testing.T, s, tCoeff, g, a, b *PolyOverField) {
	t.Helper()
	if s == nil || tCoeff == nil || g == nil {
		t.Fatalf("nil extended-gcd output")
	}
	lhs := normalizePolyOverFieldInput(s.Mul(a).Add(tCoeff.Mul(b)))
	diff := normalizePolyOverFieldInput(lhs.Sub(g))
	if !diff.IsZero() {
		t.Fatalf("bezout identity failed: s*a+t*b=%v, g=%v, diff=%v", lhs, g, diff)
	}
}
