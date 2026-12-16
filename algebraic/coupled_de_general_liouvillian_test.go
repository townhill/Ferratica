package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestEliminationMultiplierQ_UsesTowerFallbackForNonBaseRiccati(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")
	delta := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	ctx, err := newQuadraticRDEContext(D, "x", delta)
	if err != nil {
		t.Fatalf("newQuadraticRDEContext failed: %v", err)
	}

	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))

	theta := NewQuadraticExpr(zero, one, delta)    // √x
	twoTheta := NewQuadraticExpr(zero, two, delta) // 2√x
	zeroQ := NewQuadraticExpr(zero, zero, delta)

	// Coefficients define D(m) = a*m^2 + b*m + c with
	// a = √x, b = √x, c = -2√x. Both m=1 and m=-2 satisfy the equation.
	aij := theta
	aii := theta
	ajj := zeroQ
	aji := twoTheta

	// The base-R path alone should not solve this (it requires an equivalent
	// extension witness such as sqrt(9*x)), so the tower fallback is required.
	if m0, ok, _ := solveRiccatiEliminationQuadraticBaseR(aij, aii, ajj, aji, D, "x", delta, 1, 0); ok && m0 != nil {
		t.Fatalf("expected base-R solver to fail so fallback path is exercised, got %v", m0)
	}

	A := [][]*QuadraticExpr{
		{aii, aij},
		{aji, ajj},
	}

	m, err := eliminationMultiplierQ(A, 0, 1, D, ctx, "x", delta)
	if err != nil {
		t.Fatalf("eliminationMultiplierQ failed: %v", err)
	}
	if m == nil {
		t.Fatalf("expected non-nil elimination multiplier")
	}

	bExpr, err := aii.Sub(ajj)
	if err != nil {
		t.Fatalf("failed to compute b expression: %v", err)
	}
	cExpr := aji.Neg()

	ok, err := verifyRiccatiQuadraticSolution(m, aij, bExpr, cExpr, D)
	if err != nil {
		t.Fatalf("verification failed: %v", err)
	}
	if !ok {
		t.Fatalf("returned multiplier does not satisfy Riccati equation: m=%v", m)
	}
}
