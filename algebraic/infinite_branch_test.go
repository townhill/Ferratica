package algebraic

// Exact local expansions at the places over x = ∞.
//
// The valuations below are hand-computed on y³ = 1 − x³. With t = 1/x the three geometric
// branches have y = c(t)/t where c(0)³ = −1, so:
//
//	v_P(x) = v_P(y) = −1 at every infinite place;
//	x + y = x(1 + y/x) vanishes only on the branch with y/x → −1, and there to order 2,
//	  giving div(x+y) = 2Q_0 − Q_1 − Q_2 (degree 0, as it must be).
//
// Q_0 is ℚ-rational; Q_1 and Q_2 are conjugate and form a single place of residue degree 2.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func cubicFermatExt(t *testing.T) *AlgebraicExtension {
	t.Helper()
	return radicalExtension(t, 3,
		polynomial.NewPolyConst(big.NewRat(1, 1)).Add(xPow(big.NewRat(-1, 1), 3)))
}

// algFuncXPlusY builds x + y on the given extension.
func algFuncXPlusY(ext *AlgebraicExtension) *AlgebraicFunction {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	rep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), one)))
	return NewAlgebraicFunction(rep, ext)
}

func TestInfiniteBranches_CubicFermatStructure(t *testing.T) {
	ext := cubicFermatExt(t)
	brs, ok := computeInfiniteBranches(ext, 8)
	if !ok {
		t.Fatal("computeInfiniteBranches declined on y^3 = 1 - x^3")
	}
	if len(brs) != 2 {
		t.Fatalf("got %d branches, want 2 (residue degrees 1 and 2): %s", len(brs), describeInfiniteBranches(brs))
	}
	degs := map[int]int{}
	for _, b := range brs {
		degs[b.ResDeg]++
		if b.Scale != 1 {
			t.Errorf("scale = %d, want 1 (y ~ x at infinity)", b.Scale)
		}
	}
	if degs[1] != 1 || degs[2] != 1 {
		t.Errorf("residue degrees %v, want one of degree 1 and one of degree 2", degs)
	}
	// Σ e_P·f_P = n.
	total := 0
	for _, b := range brs {
		total += b.ResDeg
	}
	if total != 3 {
		t.Errorf("Σ f_P = %d, want 3", total)
	}
}

func TestInfiniteBranches_ExactValuations(t *testing.T) {
	ext := cubicFermatExt(t)
	brs, ok := computeInfiniteBranches(ext, 10)
	if !ok {
		t.Fatal("computeInfiniteBranches declined")
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xF := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), one)), ext)
	yF := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)

	// x and y each have a simple pole at EVERY infinite place.
	for i, b := range brs {
		for name, f := range map[string]*AlgebraicFunction{"x": xF, "y": yF} {
			v, ok := valuationAtInfiniteBranch(f, b, "x", 10)
			if !ok {
				t.Fatalf("P%d: valuation of %s failed", i, name)
			}
			if v != -1 {
				t.Errorf("P%d: v(%s) = %d, want -1", i, name, v)
			}
		}
	}

	// x + y: order 2 at the rational place, simple pole at the degree-2 place.
	sum := algFuncXPlusY(ext)
	got := map[int]int{}
	for i, b := range brs {
		v, ok := valuationAtInfiniteBranch(sum, b, "x", 10)
		if !ok {
			t.Fatalf("P%d: valuation of x+y failed", i)
		}
		got[b.ResDeg] = v
		t.Logf("P%d (f=%d): v(x+y) = %d", i, b.ResDeg, v)
	}
	if got[1] != 2 {
		t.Errorf("v(x+y) at the rational infinite place = %d, want 2", got[1])
	}
	if got[2] != -1 {
		t.Errorf("v(x+y) at the degree-2 infinite place = %d, want -1", got[2])
	}
	// Degree zero: Σ f_P·v_P = 0 because x+y has no finite poles or zeros.
	if s := 1*got[1] + 2*got[2]; s != 0 {
		t.Errorf("Σ f_P·v_P(x+y) = %d, want 0 (div(x+y) has degree 0)", s)
	}
}

// TestInfiniteBranches_HighMultiplicity exercises vanishing to order well past 1: (x+y)^k has a
// zero of order 2k at the rational infinite place, covering multiplicities through 6.
func TestInfiniteBranches_HighMultiplicity(t *testing.T) {
	ext := cubicFermatExt(t)
	brs, ok := computeInfiniteBranches(ext, 20)
	if !ok {
		t.Fatal("computeInfiniteBranches declined")
	}
	var rational *infiniteBranch
	for _, b := range brs {
		if b.ResDeg == 1 {
			rational = b
		}
	}
	if rational == nil {
		t.Fatal("no rational infinite place")
	}
	sum := algFuncXPlusY(ext)
	pow := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	for k := 1; k <= 3; k++ {
		pow = pow.Mul(sum)
		v, ok := valuationAtInfiniteBranch(pow, rational, "x", 20)
		if !ok {
			t.Fatalf("k=%d: valuation failed", k)
		}
		if v != 2*k {
			t.Errorf("v((x+y)^%d) = %d, want %d", k, v, 2*k)
		}
	}
}
