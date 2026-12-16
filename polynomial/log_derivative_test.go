package polynomial

import (
	"math/big"
	"testing"
)

func TestIsDerivativeOfLog_BaseField(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// f = 2/x = D(x^2)/x^2
	x := NewPolyVar("x")
	two := NewPolyConst(big.NewRat(2, 1))
	f := NewRationalFunc(two, x)

	u, ok := IsDerivativeOfLog(f, D)
	if !ok {
		t.Fatalf("expected f to be a logarithmic derivative, got ok=false")
	}
	if u == nil || u.IsZero() {
		t.Fatalf("expected nonzero u, got %v", u)
	}

	// Verify D(u)/u == f.
	got := D.DerivRationalFunc(u).Div(u).Simplify()
	if !got.Sub(f).Simplify().IsZero() {
		t.Fatalf("expected D(u)/u == f, got %v", got)
	}
}

func TestRischDEInKRecursive_LogDerivativeIntegratingFactor(t *testing.T) {
	D := CreateBaseDiffOperator("x")

	// Dy + (2/x) y = 1/x^2 has the rational solution y = 1/x:
	// integrating factor u = x^2 gives D(u*y) = u*c = 1.
	x := NewPolyVar("x")
	two := NewPolyConst(big.NewRat(2, 1))
	b := NewRationalFunc(two, x)

	x2 := x.Mul(x)
	one := NewPolyConst(big.NewRat(1, 1))
	c := NewRationalFunc(one, x2)

	y, hasSol, err := RischDEInKRecursive(b, c, D, 0)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !hasSol {
		t.Fatalf("expected a rational solution")
	}

	// Verify: D(y) + b*y == c.
	residual := D.DerivRationalFunc(y).Add(b.Mul(y)).Sub(c)
	if !residual.IsZero() && !IsZeroConstant(residual) {
		t.Fatalf("expected zero residual, got %v", residual)
	}
}
