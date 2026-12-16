package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-z5oz: a pole denominator whose primes ramify DIFFERENTLY has no single
// eq (4.10) factor r, because r is a property of a place. Measured over the algebraic suite,
// 102 of 345 denominators are mixed (91 of shape [1 2], 11 of [1 3]), so this is the common case
// and not a corner.
//
// The construction is therefore done one ramification class at a time: R(z) is the product of
// the per-class residue polynomials, and delta(c) is the union of the per-class place sets, each
// built from its own numerator r*A - c*D' and restricted to its own primes.
//
// FIXTURE. y^2 = x^3 + 7x^2 + x = x*(x^2+7x+1) is smooth of genus 1 and chosen so that BOTH
// classes are representable by the rational-only branch machinery:
//
//	x is a simple root of the radicand, so the place above x = 0 is RAMIFIED with e = 2, and
//	  its leading Puiseux coefficient is sqrt(g'(0)) = sqrt(1) = 1 -- rational, so the branch is
//	  actually produced (contrast y^2 = x^3+1 above x = -1, which needs sqrt(3) and is dropped
//	  silently; see TestIncompletePlaceSetsStillOccur and Ferratica-q4zy);
//	x - 1 is UNRAMIFIED and splits, since g(1) = 9 gives the two rational places (1,+3), (1,-3).
//
// A pole denominator x*(x-1) therefore mixes the classes with nothing else in the way.
//
// HAND DERIVATION for f = k1/x + k2/(x-1):
//
//	x = 0, class r = 2: the r = 1 formula gives k1, so the true residue is 2*k1. delta(2*k1) =
//	  {P_0}, and div(x) = 2*P_0 - 2*Q_inf gives l = 2, so the term is (2*k1)/2 * log(x) =
//	  k1*log(x).
//
//	x = 1, class r = 1: the residue is k2 at each of the two places. delta(k2) = {P_1+, P_1-},
//	  and div(x-1) = P_1+ + P_1- - 2*Q_inf gives l = 1, so the term is k2*log(x-1).
//
// Total k1*log(x) + k2*log(x-1), exactly the primitive of f. One scalar r cannot produce both:
// r = 2 would double the residue at x = 1 and r = 1 would halve the one at x = 0.

func mixedRamificationCurve(t *testing.T) (*AlgebraicExtension, *IntegralBasis) {
	t.Helper()
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	// x^3 + 7x^2 + x
	radicand := polynomial.PolyPow(x, 3).
		Add(polynomial.PolyPow(x, 2).Mul(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalConst(big.NewRat(7, 1))))).
		Add(x)
	_ = one
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			radicand.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	return ext, basis
}

// TestMixedRamificationSplitsThePoleDenominator pins the split against the hand values.
func TestMixedRamificationSplitsThePoleDenominator(t *testing.T) {
	ext, _ := mixedRamificationCurve(t)
	xv := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	denom := xv.Mul(xv.Sub(one)) // x*(x-1)
	groups := residuePolynomialRamificationGroups(denom, ext)
	if len(groups) != 2 {
		t.Fatalf("x*(x-1) on y^2 = x^3+7x^2+x has TWO ramification classes (x ramifies, x-1 "+
			"does not), got %d: %v", len(groups), groups)
	}
	if g, ok := groups[2]; !ok || g.String() != "x" {
		t.Fatalf("class r=2 must be exactly the prime x, got %v", groups[2])
	}
	if g, ok := groups[1]; !ok || g.String() != "x - 1" {
		t.Fatalf("class r=1 must be exactly the prime x-1, got %v", groups[1])
	}
	if !ramificationGroupsAreNontrivial(groups) {
		t.Fatalf("a mixed denominator must be treated as nontrivial")
	}
}

// TestMixedRamificationResiduePolynomialCarriesBothClasses pins that R(z) has the residue of
// EACH class -- 2 from the ramified prime x+1, 3 from the unramified prime x -- and that each is
// attributed to the right one. A single-scalar normalisation cannot produce both.
func TestMixedRamificationResiduePolynomialCarriesBothClasses(t *testing.T) {
	ext, basis := mixedRamificationCurve(t)
	xv := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	denom := xv.Mul(xv.Sub(one))
	// f = 1/x + 3/(x-1), i.e. A = (x-1) + 3x = 4x - 1.
	A := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(4, 1)), 1).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))), ext)

	_, Rz, parts, err := computeResiduePolynomialWithRamification(A, denom, basis, nil, nil)
	if err != nil {
		t.Fatalf("computeResiduePolynomialWithRamification: %v", err)
	}
	if Rz == nil || Rz.IsZero() {
		t.Fatalf("empty residue polynomial")
	}
	at := func(v int64) bool {
		val, e := evalPolyOverFieldAtRat(Rz, "z", big.NewRat(v, 1))
		return e == nil && val != nil && val.IsZero()
	}
	if !at(2) {
		t.Fatalf("R(2) != 0: the residue at the ramified place over x = 0 is 2*1 = 2 "+
			"(the r = 1 formula gives 1 there); R(z) = %v", Rz)
	}
	if !at(3) {
		t.Fatalf("R(3) != 0: the residue at the unramified places over x = 1 is 3; R(z) = %v", Rz)
	}
	if at(1) {
		t.Fatalf("R(1) = 0: 1 is the UNSCALED residue at x = 0 and must not survive the "+
			"ramification correction; R(z) = %v", Rz)
	}
	if at(6) {
		t.Fatalf("R(6) = 0: 6 is what a blanket r = 2 would report at the unramified prime "+
			"x-1, which is exactly the error the per-class split exists to avoid; R(z) = %v", Rz)
	}
	if r := parts.forValue(big.NewRat(2, 1), nil); r != 2 {
		t.Fatalf("residue 2 attributed to class %d, want 2", r)
	}
	if r := parts.forValue(big.NewRat(3, 1), nil); r != 1 {
		t.Fatalf("residue 3 attributed to class %d, want 1", r)
	}
}

// TestMixedRamificationLogPartIsExact is the end-to-end oracle over a family: the constructed
// log part must differentiate back to the integrand exactly, whichever generators the
// principality search happens to find.
func TestMixedRamificationLogPartIsExact(t *testing.T) {
	ext, basis := mixedRamificationCurve(t)
	D := polynomial.CreateBaseDiffOperator("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xp := polynomial.NewPolyVar("x")

	// f = sum_i k_i/(x - a_i), whose primitive is sum_i k_i*log(x - a_i).
	build := func(terms [][2]int64) *AlgebraicFunction {
		sum := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(0, 1)), one)
		for _, kv := range terms {
			k, a := kv[0], kv[1]
			den := xp.Sub(polynomial.NewPolyConst(big.NewRat(a, 1)))
			sum = sum.Add(polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(k, 1)), den))
		}
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(sum), ext)
	}

	for _, tc := range []struct {
		name  string
		terms [][2]int64
	}{
		// MIXED: x ramifies (e = 2), x-1 does not (it splits rationally).
		{"1/x + 3/(x-1)", [][2]int64{{1, 0}, {3, 1}}},
		{"3/x + 1/(x-1)", [][2]int64{{3, 0}, {1, 1}}},
		{"1/x + 1/(x-1)", [][2]int64{{1, 0}, {1, 1}}},
		{"2/x - 1/(x-1)", [][2]int64{{2, 0}, {-1, 1}}},
		{"-1/x + 2/(x-1)", [][2]int64{{-1, 0}, {2, 1}}},
		{"5/x + 2/(x-1)", [][2]int64{{5, 0}, {2, 1}}},
		// Controls: one class only, which must keep working unchanged.
		{"unramified only: 1/(x-1)", [][2]int64{{1, 1}}},
		{"ramified only: 1/x", [][2]int64{{1, 0}}},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			f := build(tc.terms)
			terms, err := IntegrateLogPart(f, basis, D, nil, nil)
			if err != nil {
				t.Fatalf("IntegrateLogPart: %v", err)
			}
			if len(terms) == 0 {
				t.Fatalf("no log terms for a pure sum of simple poles")
			}
			verified, mismatch, verr := verifyLogPartDerivative(f, terms, basis, D)
			if verr != nil || !verified || mismatch {
				t.Fatalf("log part %v failed exact derivative verification: verified=%v "+
					"mismatch=%v err=%v", terms, verified, mismatch, verr)
			}
		})
	}
}
