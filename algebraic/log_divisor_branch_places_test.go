package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// TestResidueDivisorWithPuiseux_BranchPlaceOrderOne pins the membership test at a BRANCH place
// (Ferratica-0y53q.6, review finding A3). Curve y^2 = x: the place P over x = 0 has e = 2
// (x = t^2, y = t). With D = x, D' = 1 and the legacy entry point (A already carries the place's
// eq (4.10) scaling), P belongs to D_c iff (A/D')(P) = c, i.e. ord_P(A - c D') >= 1 -- order ONE in
// the local uniformizer (Trager Thm 5.2 / Prop 5.3, printed pp.275, 277). This test used to pin
// the opposite ("y is not divisible by x, so P is excluded for A = y, c = 0"), i.e. the order-e
// requirement that dropped every ramified residue place.
func TestResidueDivisorWithPuiseux_BranchPlaceOrderOne(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV().Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	denom := polynomial.NewPolyOverFieldVar("x")
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)

	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(0, 1)))
	if err != nil || places == nil || len(places.Places) != 1 || !places.IsComplete() {
		t.Fatalf("expected the single complete place above x=0: %v", err)
	}
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	if pl := places.Places[0]; pl.Ramification != 2 {
		t.Fatalf("expected ramification e=2 at x=0, got %d", pl.Ramification)
	} else if val, err := pl.PuiseuxValuation(yF); err != nil || val != 1 {
		t.Fatalf("expected valuation(y)=1 at the branch place, got %d (%v)", val, err)
	}

	one := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	for _, tc := range []struct {
		name string
		A    *AlgebraicFunction
		c    int64
		want bool
	}{
		{"A = y, c = 0: ord_P(y) = 1", yF, 0, true},
		{"A = y, c = 1: ord_P(y - 1) = 0", yF, 1, false},
		{"A = 1, c = 1: A - c D' = 0", one, 1, true},
		{"A = 1, c = 2: ord_P(-1) = 0", one, 2, false},
	} {
		div, err := residueDivisorWithPuiseux(tc.A, DPrime, denom, basis, polynomial.NewRationalConst(big.NewRat(tc.c, 1)), D)
		if err != nil || div == nil {
			t.Fatalf("%s: residueDivisorWithPuiseux: %v", tc.name, err)
		}
		got := len(div.Coeffs) == 1 && div.Coeffs[Place{Kind: PlaceFinite, Prime: denom, BranchIdx: 0}] == 1
		if got != tc.want || (!tc.want && len(div.Coeffs) != 0) {
			t.Errorf("%s: divisor %v, want the branch place: %v", tc.name, div.Coeffs, tc.want)
		}
	}
}

func TestResiduePrimeCandidatesForDivisor_SeedsRamifiedDiscriminantPrimes(t *testing.T) {
	// Curve: y^2 = x(x-1). Ramified over x=0 and x=1.
	// If denominator support is only x, candidate collection should still include
	// x-1 from discriminant ramification data (Lemma 4.6-style D_i seed).
	x := polynomial.NewPolyOverFieldVar("x")
	oneRF := polynomial.NewRationalConst(big.NewRat(1, 1))
	xMinus1 := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	radicand := x.Mul(xMinus1)

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(radicand.ToPolyMV().Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	support := polynomial.NewPolyOverFieldVar("x")
	cands, err := residuePrimeCandidatesForDivisor(ext, basis, support)
	if err != nil {
		t.Fatalf("residuePrimeCandidatesForDivisor failed: %v", err)
	}

	var hasX, hasXMinus1 bool
	for _, c := range cands {
		if c.Prime == nil {
			continue
		}
		if c.Prime.Degree() == 1 {
			roots, err := extractRootsOfFactor(c.Prime)
			if err == nil && len(roots) == 1 && roots[0] != nil {
				if roots[0].Sub(polynomial.NewRationalConst(big.NewRat(0, 1))).IsZero() {
					hasX = true
				}
				if roots[0].Sub(polynomial.NewRationalConst(big.NewRat(1, 1))).IsZero() {
					hasXMinus1 = true
				}
			}
		}
	}
	if !hasX {
		t.Fatalf("expected candidate for x support prime")
	}
	if !hasXMinus1 {
		t.Fatalf("expected ramified discriminant prime x-1 to be seeded as candidate")
	}

	// The divisor builder consumes these candidates, but a seeded D_r prime carries NO pole, hence
	// no residue, so it never enters D_c (Ferratica-0y53q.6: with the order-one membership
	// test a zero of A - c*D' there would otherwise be read as a residue place). Here A = x - 1
	// vanishes at the ramified place over x = 1, which used to be added to the divisor of the
	// support x; over the pole prime x itself A - 0*D' = -1 at the place, so D_0 is empty.
	DPrime := polynomial.NewPolyOverFieldConst(oneRF)
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(xMinus1.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))), ext)
	c := polynomial.NewRationalConst(big.NewRat(0, 1))
	div, err := residueDivisorWithPuiseux(A, DPrime, support, basis, c, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux failed: %v", err)
	}
	if div == nil {
		t.Fatalf("expected a divisor")
	}
	if len(div.Coeffs) != 0 {
		t.Fatalf("expected the empty divisor, got %v", div.Coeffs)
	}
	foundXMinus1 := false
	for pl := range div.Coeffs {
		if !pl.IsFinite() || pl.Prime == nil || pl.Prime.Degree() != 1 {
			continue
		}
		roots, err := extractRootsOfFactor(pl.Prime)
		if err == nil && len(roots) == 1 && roots[0] != nil {
			if roots[0].Sub(polynomial.NewRationalConst(big.NewRat(1, 1))).IsZero() {
				foundXMinus1 = true
				break
			}
		}
	}
	if foundXMinus1 {
		t.Fatalf("a place over the non-pole prime x-1 entered the residue divisor")
	}
}
