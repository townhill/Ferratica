package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestHermiteCertifiedModInverseRequiresCoprimeUnit(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	mod := polynomial.PolyPow(x, 2)

	_, err := hermiteCertifiedModInverse(x, mod, "unit-test")
	if !errors.Is(err, ErrHermiteCoprimalityRequired) {
		t.Fatalf("expected ErrHermiteCoprimalityRequired, got %v", err)
	}
	if strings.Contains(err.Error(), "PolyModInverse") {
		t.Fatalf("expected pre-inversion coprimality decline, got raw inverse failure: %v", err)
	}
}

func TestHermiteCertifiedModInverseAcceptsProvedUnit(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	a := x.Add(one)

	inv, err := hermiteCertifiedModInverse(a, x, "unit-test")
	if err != nil {
		t.Fatalf("expected inverse of x+1 modulo x, got %v", err)
	}

	prodMinusOne := a.Mul(inv).Sub(one)
	_, rem, err := polynomial.PolyDivide(prodMinusOne, x)
	if err != nil {
		t.Fatalf("modular reduction failed: %v", err)
	}
	if !rem.IsZero() {
		t.Fatalf("inverse certificate failed: (a*inv)-1 rem x = %v", rem)
	}
}

func TestHermiteExactQuotientRejectsNonExactDenominatorSupport(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	_, err := hermiteExactQuotient(x.Mul(x).Add(one), x, "unit-test")
	if !errors.Is(err, ErrHermiteCoprimalityRequired) {
		t.Fatalf("expected ErrHermiteCoprimalityRequired for non-exact quotient, got %v", err)
	}

	q, err := hermiteExactQuotient(polynomial.PolyPow(x, 3), polynomial.PolyPow(x, 2), "unit-test")
	if err != nil {
		t.Fatalf("expected exact quotient, got %v", err)
	}
	want := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 1)
	if q.String() != want.String() {
		t.Fatalf("unexpected quotient: got %v want %v", q, want)
	}
}

func TestVerifyHermiteDecompositionExactInvariant(t *testing.T) {
	baseVar := "x"
	extVar := "y"

	x := polynomial.NewPolyOverFieldVar(baseVar)
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)
	D := polynomial.CreateBaseDiffOperator(baseVar)

	// f = 1/y = y/x, so v = 0 and h = f is a valid Hermite decomposition.
	fRep := polynomial.NewPolyOverFieldMonomial(extVar,
		polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), x.ToPolyMV()), 1)
	f := NewAlgebraicFunction(fRep, ext)
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)

	if err := verifyHermiteDecomposition(f, zero, f, D, nil); err != nil {
		t.Fatalf("expected exact decomposition certificate to pass, got %v", err)
	}
	if err := verifyHermiteDecomposition(f, zero, zero, D, nil); !errors.Is(err, ErrHermiteInvariantFailed) {
		t.Fatalf("expected ErrHermiteInvariantFailed for bad decomposition, got %v", err)
	}
}
