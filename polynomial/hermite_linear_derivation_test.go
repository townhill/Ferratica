package polynomial

import (
	"errors"
	"testing"
)

func testHermiteIdentity(
	t *testing.T,
	A, D *PolyOverField,
	gNum, gDen, hNum, hDen *PolyOverField,
	deriv *DiffOperator,
) {
	t.Helper()

	orig, err := polyOverFieldFracToRationalFuncMultivariate(A, D)
	if err != nil {
		t.Fatalf("failed to build original rational function: %v", err)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(gNum, gDen)
	if err != nil {
		t.Fatalf("failed to build g rational function: %v", err)
	}
	h, err := polyOverFieldFracToRationalFuncMultivariate(hNum, hDen)
	if err != nil {
		t.Fatalf("failed to build h rational function: %v", err)
	}

	diff := deriv.DerivRationalFunc(g).Add(h).Sub(orig).Simplify()
	if !diff.IsZero() {
		t.Fatalf("Hermite identity failed: D(g)+h-A/D = %s", diff)
	}

	// h denominator must be square-free in the formal polynomial sense.
	dhDen, err := hDen.Differentiate()
	if err != nil {
		t.Fatalf("failed to differentiate h denominator: %v", err)
	}
	gcd, err := PolyGCD(hDen, dhDen)
	if err != nil {
		t.Fatalf("failed gcd(h_den, h_den'): %v", err)
	}
	if gcd != nil && gcd.Degree() > 0 {
		t.Fatalf("expected square-free h_den, got gcd(h_den, h_den')=%v", gcd)
	}
}

func buildXTPlusOneSquaredCase() (A, D *PolyOverField, deriv *DiffOperator) {
	// Integrand: t / (x*t+1)^2 with D(x)=1 and D(t)=0.
	// Since D(x*t+1)=t, we have t/(x*t+1)^2 = -D(1/(x*t+1)).
	A = NewPolyOverFieldVar("t")

	xCoeff := NewRationalFunc(NewPolyVar("x"), polyOne)
	v := NewPolyOverFieldMonomial("t", xCoeff, 1).Add(NewPolyOverFieldConst(rationalOne))
	D = v.Mul(v)

	deriv = &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalZero,
		},
	}
	return A, D, deriv
}

func TestHermiteReduceLinearWithDerivation_CoefficientDerivativeAware(t *testing.T) {
	A, D, deriv := buildXTPlusOneSquaredCase()

	gNum, gDen, hNum, hDen, err := HermiteReduceLinearWithDerivation(A, D, deriv)
	if err != nil {
		t.Fatalf("HermiteReduceLinearWithDerivation failed: %v", err)
	}

	testHermiteIdentity(t, A, D, gNum, gDen, hNum, hDen, deriv)
}

func TestHermiteReduce_FallbackToLinearWithDerivation(t *testing.T) {
	A, D, deriv := buildXTPlusOneSquaredCase()

	origSquarefree := hermiteSquarefree
	hermiteSquarefree = func(_ *PolyOverField) ([]*PolyOverField, error) {
		return nil, errors.New("forced squarefree failure for fallback test")
	}
	defer func() { hermiteSquarefree = origSquarefree }()

	gNum, gDen, hNum, hDen, err := HermiteReduce(A, D, deriv, NoOpTracer{})
	if err != nil {
		t.Fatalf("HermiteReduce fallback failed: %v", err)
	}

	testHermiteIdentity(t, A, D, gNum, gDen, hNum, hDen, deriv)
}
