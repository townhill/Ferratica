package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

func TestFactorOverNumberField_PropagatesGCDError(t *testing.T) {
	origNorm := computeNormPolynomialFn
	origFactor := factorUnivariateQFn
	origGCD := polyGCDInNumberFieldFn
	origDiv := polyDivideInNumberField
	t.Cleanup(func() {
		computeNormPolynomialFn = origNorm
		factorUnivariateQFn = origFactor
		polyGCDInNumberFieldFn = origGCD
		polyDivideInNumberField = origDiv
	})

	computeNormPolynomialFn = func(f, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
		return NewPolyOverFieldMonomial(mainVar, rationalOne, 2).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))), nil
	}
	factorUnivariateQFn = func(f *PolyOverField) ([]*PolyOverField, error) {
		return []*PolyOverField{
			NewPolyOverFieldMonomial("x", rationalOne, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))),
		}, nil
	}
	polyGCDInNumberFieldFn = func(remaining, g, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
		return nil, fmt.Errorf("forced gcd failure")
	}

	f := NewPolyOverFieldMonomial("x", rationalOne, 2).
		Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t"), polyOne)))
	minPoly := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1))))

	_, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err == nil || !strings.Contains(err.Error(), "factor recovery failed") {
		t.Fatalf("expected propagated gcd error, got: %v", err)
	}
}

func TestFactorOverNumberField_PropagatesDivisionError(t *testing.T) {
	origNorm := computeNormPolynomialFn
	origFactor := factorUnivariateQFn
	origGCD := polyGCDInNumberFieldFn
	origDiv := polyDivideInKFullFn
	t.Cleanup(func() {
		computeNormPolynomialFn = origNorm
		factorUnivariateQFn = origFactor
		polyGCDInNumberFieldFn = origGCD
		polyDivideInKFullFn = origDiv
	})

	computeNormPolynomialFn = func(f, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
		return NewPolyOverFieldMonomial(mainVar, rationalOne, 2).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))), nil
	}
	factorUnivariateQFn = func(f *PolyOverField) ([]*PolyOverField, error) {
		return []*PolyOverField{
			NewPolyOverFieldMonomial("x", rationalOne, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))),
		}, nil
	}
	polyGCDInNumberFieldFn = func(remaining, g, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
		return NewPolyOverFieldMonomial("x", rationalOne, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))), nil
	}
	polyDivideInKFullFn = func(a, b, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, *PolyOverField, error) {
		return nil, nil, fmt.Errorf("forced divide failure")
	}

	f := NewPolyOverFieldMonomial("x", rationalOne, 2).
		Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t"), polyOne)))
	minPoly := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1))))

	_, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err == nil || !strings.Contains(err.Error(), "factor division failed") {
		t.Fatalf("expected propagated division error, got: %v", err)
	}
}

func TestPolyOverFieldExtGCD_VariableMismatchErrors(t *testing.T) {
	a := NewPolyOverFieldMonomial("x", rationalOne, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
	b := NewPolyOverFieldMonomial("t", rationalOne, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	_, _, _, err := polyOverFieldExtGCD(a, b)
	if err == nil {
		t.Fatalf("expected variable-mismatch error from polyOverFieldExtGCD, got nil")
	}
}

func TestPolyGCDInNumberFieldFull_NonDecreasingRemainderErrors(t *testing.T) {
	origDivKFull := polyDivideInKFullFn
	t.Cleanup(func() {
		polyDivideInKFullFn = origDivKFull
	})

	// Force a bogus division routine that never decreases the remainder degree.
	polyDivideInKFullFn = func(a, b *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, *PolyOverField, error) {
		return NewPolyOverFieldZero(), b, nil
	}

	f := NewPolyOverFieldMonomial("x", rationalOne, 3).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
	g := NewPolyOverFieldMonomial("x", rationalOne, 2).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
	minPoly := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	_, err := PolyGCDInNumberFieldFull(f, g, minPoly, "t", "x")
	if err == nil || !strings.Contains(err.Error(), "non-decreasing remainder degree") {
		t.Fatalf("expected non-decreasing remainder error, got: %v", err)
	}
}

func TestPolyDivideInK_NonLinearDivisorUsesKArithmetic(t *testing.T) {
	// minPoly: t^2 + t + 1 = 0 in K
	tVar := NewPolyVar("t")
	minPoly := convertPolyMVToPolyOverField(tVar.Mul(tVar).Add(tVar).Add(NewPolyConst(big.NewRat(1, 1))), "t")

	// coeff c = t^2 + t + 1 = 0 in K
	c := NewRationalFunc(tVar.Mul(tVar).Add(tVar).Add(NewPolyConst(big.NewRat(1, 1))), polyOne)

	// f = c*y^2 is identically zero in K.
	f := NewPolyOverFieldMonomial("y", c, 2)
	// Non-linear divisor to bypass synthetic division path.
	g := NewPolyOverFieldMonomial("y", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))

	q, r, err := PolyDivideInK(f, g, minPoly, "t", "y")
	if err != nil {
		t.Fatalf("PolyDivideInK returned error: %v", err)
	}
	if q == nil || !q.IsZero() {
		t.Fatalf("expected zero quotient in K, got: %v", q)
	}
	if r == nil || !r.IsZero() {
		t.Fatalf("expected zero remainder in K, got: %v", r)
	}
}
