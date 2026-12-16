package algebraic

// Ferratica-umy91: y/x on y^2 = a+b*x^2+c*x^4 (sqrt(a+b*x^2+c*x^4)/x) on rational curves,
// checked by EXACT differentiation in the function field (tyAssertExactPrimitive). The parametric
// cases and the printed forms are pinned in polynomial/even_quartic_radical_core_umy91_test.go.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestUmy91InfinitePlaceReductionOnDegreeTwo pins the reduction itself on a quadratic curve: the
// Hermite remainder y/x has a triple pole at each place over x = ∞ (Schultz bound N = 2), and
// h - D(y/2) = (2a + b*x^2)*y/(2x*q) has at most simple poles there.
func TestUmy91InfinitePlaceReductionOnDegreeTwo(t *testing.T) {
	ext := tyCurve(t, 2, 1, 0, 2, 0, 3) // y^2 = 1 + 2x^2 + 3x^4
	D := polynomial.CreateBaseDiffOperator("x")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
		polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x")), 1), ext)
	red, status, why := reduceInfinitePlacePoles(h, basis, D, nil)
	if status != infinitePlaceReductionApplied || red == nil {
		t.Fatalf("reduction status %v (%s), want applied", status, why)
	}
	if red.N != 2 {
		t.Errorf("Schultz bound N = %d, want 2", red.N)
	}
	half := tyElem(ext, nil, polynomial.NewPolyConst(big.NewRat(1, 2)))
	dExact, err := red.Exact.Add(half.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))).Deriv(D)
	if err != nil {
		t.Fatal(err)
	}
	if dExact.Rep != nil && !dExact.Rep.IsZero() {
		t.Fatalf("exact part %v differs from y/2 by a non-constant", red.Exact)
	}
	if _, st, _ := reduceInfinitePlacePoles(red.Remainder, basis, D, nil); st != infinitePlaceReductionNotNeeded {
		t.Fatalf("the remainder still has a multiple pole at infinity (status %v)", st)
	}
}

// TestUmy91EvenQuarticOverXIntegratesExactly integrates y/x and y/x^3 on even quartics over Q:
// lc = 3 (sqrt(3) not in Q, the Pell term is a RootSum over z^2 - 3), lc = 4 (a square, one
// logarithm), a = 2 (an irrational finite residue sqrt(2)), and the sign flip of b.
func TestUmy91EvenQuarticOverXIntegratesExactly(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")
	curves := []struct {
		name   string
		coeffs []int64
	}{
		{"1+2x^2+3x^4", []int64{1, 0, 2, 0, 3}},
		{"1+x^2+4x^4", []int64{1, 0, 1, 0, 4}},
		{"2+x^2+x^4", []int64{2, 0, 1, 0, 1}},
		{"1-2x^2+3x^4", []int64{1, 0, -2, 0, 3}},
	}
	for _, cv := range curves {
		for _, pole := range []int{1, 3} {
			ext := tyCurve(t, 2, cv.coeffs...)
			xPow := polynomial.NewPolyConst(big.NewRat(1, 1))
			for i := 0; i < pole; i++ {
				xPow = xPow.Mul(polynomial.NewPolyVar("x"))
			}
			h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
				polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xPow), 1), ext)
			res, err := IntegrateWithField(h, nil, D, nil)
			if err != nil {
				t.Fatalf("y^2 = %s, y/x^%d: %v", cv.name, pole, err)
			}
			tyAssertExactPrimitive(t, h, res, D)
		}
	}
}

// TestUmy91PellBlockScope pins the structural gate of the Pell block: y^2 = M with M of even degree
// >= 4 only. A conic has its own block (completeQuadraticLogPartAtInfinity), an odd-degree M has one
// ramified place over x = ∞, where an integrand odd in y has residue 0, and a curve of degree 3 is
// not hyperelliptic.
func TestUmy91PellBlockScope(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")
	in := []*AlgebraicExtension{
		tyCurve(t, 2, 1, 0, 2, 0, 3),
		tyCurve(t, 2, 1, 1, 0, 0, 0, 0, 1),
	}
	out := []*AlgebraicExtension{
		tyCurve(t, 2, 1, 0, 1),          // conic
		tyCurve(t, 2, 1, 0, 0, 1),       // odd degree 3
		tyCurve(t, 2, 1, 0, 0, 0, 0, 1), // odd degree 5
		tyCurve(t, 3, 2, 0, 0, 1),       // y^3 = x^3 + 2
	}
	for _, ext := range in {
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatal(err)
		}
		if _, _, ok := hyperellipticPellBlockModel(basis, D, nil); !ok {
			t.Errorf("%s: expected the Pell block's model gate to admit the curve", ext.MinimalPoly)
		}
	}
	for _, ext := range out {
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatal(err)
		}
		if _, _, ok := hyperellipticPellBlockModel(basis, D, nil); ok {
			t.Errorf("%s: expected the Pell block's model gate to decline the curve", ext.MinimalPoly)
		}
	}
	// No finite terms: the block is a completion and declines without them.
	ext := in[0]
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	h := tyElem(ext, nil, polynomial.NewPolyConst(big.NewRat(1, 1)))
	if _, _, ok := completeHyperellipticLogPartAtInfinity(h, nil, basis, D, nil); ok {
		t.Fatal("the Pell block completed a log part with no finite terms")
	}
}

// TestUmy91EllipticFirstKindStaysUndecided is the control: dx/y on y^2 = 1 + 2x^2 + 3x^4 is an
// elliptic integral of the first kind (no residues anywhere, not exact), and nothing here may answer
// it as elementary.
func TestUmy91EllipticFirstKindStaysUndecided(t *testing.T) {
	ext := tyCurve(t, 2, 1, 0, 2, 0, 3)
	D := polynomial.CreateBaseDiffOperator("x")
	inv, err := tyElem(ext, nil, polynomial.NewPolyConst(big.NewRat(1, 1))).Inv()
	if err != nil {
		t.Fatal(err)
	}
	res, err := IntegrateWithField(inv, nil, D, nil)
	if err == nil && res != nil && res.IsElementary {
		t.Fatalf("dx/y on an elliptic curve was answered as elementary: %+v", res)
	}
}
