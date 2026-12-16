package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func denomPolyFromCoordinates(t *testing.T, f *AlgebraicFunction, basis *IntegralBasis) *polynomial.PolyOverField {
	t.Helper()
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("getCoordinates failed: %v", err)
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.Den == nil || c.Den.IsOne() {
			continue
		}
		d, err := polyMVToPolyOverField(c.Den, basis.Extension.BaseVar)
		if err != nil {
			t.Fatalf("denom conversion failed: %v", err)
		}
		if d != nil && d.Degree() > 0 {
			denoms = append(denoms, d)
		}
	}
	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil {
		denomPoly = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	return denomPoly
}

func assertOnlySimplePolesAbove(t *testing.T, f *AlgebraicFunction, basis *IntegralBasis, a *big.Rat) {
	t.Helper()
	if f == nil || basis == nil || basis.Extension == nil {
		t.Fatalf("assertOnlySimplePolesAbove: missing inputs")
	}
	places, err := ComputePuiseuxPlacesAbove(basis.Extension, polynomial.NewRationalConst(a))
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed at x=%v: %v", a, err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatalf("no places above x=%v", a)
	}
	for i, pl := range places.Places {
		val, err := pl.PuiseuxValuation(f)
		if err != nil {
			t.Fatalf("PuiseuxValuation failed at x=%v branch=%d: %v", a, i, err)
		}
		if val < -1 {
			t.Fatalf("expected only simple poles at x=%v; branch=%d has valuation %d", a, i, val)
		}
	}
}

func TestHermiteReduce_TragerAppendixA_CaseA21Like_COverV2Y(t *testing.T) {
	// Appendix A.2.1 pattern (Trager/images/Appendix/page_291.png):
	// Handle integrands with factors V^k*y in the denominator where gcd(V, f)=1.
	//
	// Use y^2 = x and f = 1/((x-1)^2*y) = y/(x*(x-1)^2).
	// Hermite reduction must produce h with squarefree denominator in x.

	baseVar := "x"
	extVar := "y"

	x := polynomial.NewPolyOverFieldVar(baseVar)
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator(baseVar)

	// f = y/(x*(x-1)^2)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	xMinus1 := polynomial.NewPolyOverFieldVar(baseVar).Sub(one)
	den := polynomial.PolyPow(xMinus1, 2).Mul(polynomial.NewPolyOverFieldVar(baseVar))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den.ToPolyMV())
	fRep := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	v, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("HermiteReduce failed: %v", err)
	}
	if v == nil || h == nil {
		t.Fatalf("expected non-nil v,h")
	}

	// Check f == v' + h
	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("v.Deriv failed: %v", err)
	}
	diff := dv.Add(h).Add(f.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("Hermite decomposition invalid: dv+h != f (diff=%v)", diff)
	}

	// Check h has squarefree denominator in x.
	assertOnlySimplePolesAbove(t, h, basis, big.NewRat(1, 1))
}

func TestHermiteReduce_TragerAppendixA_CaseA22Like_WDividesRadicand(t *testing.T) {
	// Appendix A.2.2 pattern (Trager/images/Appendix/page_291.png):
	// Handle integrands where a prime W divides the radicand f.
	//
	// Use y^2 = x(x+1). Then 1/y = y/(x(x+1)).
	// Take f = 1/(x^2*y) = y/(x^3*(x+1)).
	// Hermite reduction must reduce the x^3 factor down so h is squarefree in x.

	baseVar := "x"
	extVar := "y"

	xMV := polynomial.NewPolyVar(baseVar)
	fMV := xMV.Mul(xMV.Add(polynomial.NewPolyConst(big.NewRat(1, 1)))) // x(x+1)
	fOver := polynomial.NewRationalFunc(fMV, polynomial.NewPolyConst(big.NewRat(1, 1)))

	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(fOver))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator(baseVar)

	// f = y/(x^3*(x+1))
	xOver := polynomial.NewPolyOverFieldVar(baseVar)
	xPlus1 := xOver.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	den := polynomial.PolyPow(xOver, 3).Mul(xPlus1)
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den.ToPolyMV())
	fRep := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	v, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("HermiteReduce failed: %v", err)
	}

	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("v.Deriv failed: %v", err)
	}
	diff := dv.Add(h).Add(f.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("Hermite decomposition invalid: dv+h != f (diff=%v)", diff)
	}

	assertOnlySimplePolesAbove(t, h, basis, big.NewRat(0, 1))
}

func TestHermiteReduce_TragerAppendixA_CaseA23Like_COverY_DegreeReduction(t *testing.T) {
	// Appendix A.2.3 pattern (Trager/images/Appendix/page_291.png):
	// integrands of the form C/y should reduce degree while preserving decomposition.
	//
	// Use y^2 = x+1 and f = (x^3 + 2x + 1)/y.

	baseVar := "x"
	extVar := "y"

	xMV := polynomial.NewPolyVar(baseVar)
	fMV := xMV.Add(polynomial.NewPolyConst(big.NewRat(1, 1))) // x+1
	fOver := polynomial.NewRationalFunc(fMV, polynomial.NewPolyConst(big.NewRat(1, 1)))

	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(fOver))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator(baseVar)

	num := polynomial.NewPolyVar(baseVar).
		Mul(polynomial.NewPolyVar(baseVar)).
		Mul(polynomial.NewPolyVar(baseVar)).
		Add(polynomial.NewPolyVar(baseVar).Mul(polynomial.NewPolyConst(big.NewRat(2, 1)))).
		Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	coeff := polynomial.NewRationalFunc(num, fMV) // C/f so that (C/f)*y = C/y
	fRep := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	v, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("HermiteReduce failed: %v", err)
	}
	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("v.Deriv failed: %v", err)
	}
	diff := dv.Add(h).Add(f.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("Hermite decomposition invalid: dv+h != f (diff=%v)", diff)
	}
	assertOnlySimplePolesAbove(t, h, basis, big.NewRat(-1, 1))
}

func TestHermiteReduce_TragerAppendixA_TerminatesWithDecreasingMeasure(t *testing.T) {
	// High-multiplicity denominator to ensure the reduction loop terminates and
	// returns squarefree denominator in the remainder.
	//
	// Use y^2 = x and f = 1/((x-1)^5*y) = y/(x*(x-1)^5).

	baseVar := "x"
	extVar := "y"
	x := polynomial.NewPolyOverFieldVar(baseVar)
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator(baseVar)

	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	xMinus1 := polynomial.NewPolyOverFieldVar(baseVar).Sub(one)
	den := polynomial.PolyPow(xMinus1, 5).Mul(polynomial.NewPolyOverFieldVar(baseVar))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den.ToPolyMV())
	fRep := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	v, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("HermiteReduce failed: %v", err)
	}
	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("v.Deriv failed: %v", err)
	}
	diff := dv.Add(h).Add(f.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("Hermite decomposition invalid: dv+h != f (diff=%v)", diff)
	}

	denomPoly := denomPolyFromCoordinates(t, h, basis)
	sq, err := polynomial.Squarefree(denomPoly)
	if err != nil {
		t.Fatalf("squarefree factorization failed: %v", err)
	}
	if multiplicityMeasureFromSquarefreeFactors(sq) != 0 {
		t.Fatalf("expected squarefree final denominator, got measure=%d", multiplicityMeasureFromSquarefreeFactors(sq))
	}
}
