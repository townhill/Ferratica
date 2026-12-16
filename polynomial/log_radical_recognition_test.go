package polynomial

import (
	"math/big"
	"testing"
)

func TestIsDerivativeOfLogRadical_DetectsRationalScale(t *testing.T) {
	x := NewPolyVar("x")
	twoX := NewPolyConst(big.NewRat(2, 1)).Mul(x)
	f := NewRationalFunc(polyOne, twoX).Simplify() // 1/(2x)
	D := CreatePrimitiveDiffOperator("x", rationalOne)

	u, n, ok := IsDerivativeOfLogRadical(f, D)
	if !ok {
		t.Fatalf("expected radical logarithmic derivative witness")
	}
	if n != 2 {
		t.Fatalf("expected n=2, got %d", n)
	}
	if u == nil || u.IsZero() {
		t.Fatalf("expected non-zero witness u")
	}

	got := D.DerivRationalFunc(u).Div(u).Simplify()
	want := NewRationalConst(big.NewRat(int64(n), 1)).Mul(f).Simplify()
	if !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("witness verification failed: got=%v want=%v", got, want)
	}
}

func TestPrimitiveCancellationIndex_EtaRadicalLogDerivativeIsAmbiguous(t *testing.T) {
	// eta = 1/(2x) is a logarithmic derivative of a k-radical:
	// 2*eta = D(x)/x.
	x := NewPolyVar("x")
	twoX := NewPolyConst(big.NewRat(2, 1)).Mul(x)
	eta := NewRationalFunc(polyOne, twoX).Simplify()
	alpha := rationalZero
	D := CreatePrimitiveDiffOperator("x", rationalOne)

	_, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if found {
		t.Fatalf("expected no finite cancellation index when eta is radical log-derivative")
	}
	if !ambiguous {
		t.Fatalf("expected ambiguous=true (unbounded shift family)")
	}
}
