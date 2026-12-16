package polynomial

import (
	"math/big"
	"testing"
)

func TestGosperDenominatorMultiple_Example2321(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	two := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))

	a := x.Add(two)        // x + 2
	b := x.Mul(x.Add(one)) // x(x+1)

	res, err := GosperDenominatorMultiple(a, b)
	if err != nil {
		t.Fatalf("GosperDenominatorMultiple failed: %v", err)
	}
	if res == nil || res.V == nil {
		t.Fatalf("expected non-nil denominator multiple result")
	}

	want := x.Add(one) // MCA Example 23.21: V = x+1
	if !res.V.Sub(want).IsZero() {
		t.Fatalf("expected V=%s, got %s", want, res.V)
	}
	if res.MaxRoot != 2 {
		t.Fatalf("expected d=2, got %d", res.MaxRoot)
	}
}

func TestGosperSummationFromRatio_Example2322(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)

	// sigma = (x+1)^2 / x
	a := x.Add(one).Mul(x.Add(one))
	b := x

	res, err := GosperSummationFromRatio(a, b)
	if err != nil {
		t.Fatalf("GosperSummationFromRatio failed: %v", err)
	}
	if res == nil || !res.HasSolution {
		t.Fatalf("expected solvable ratio from Example 23.22")
	}

	Eu, err := gosperShiftPolyByInt(res.U, 1)
	if err != nil {
		t.Fatalf("shift U failed: %v", err)
	}
	Ev, err := gosperShiftPolyByInt(res.V, 1)
	if err != nil {
		t.Fatalf("shift V failed: %v", err)
	}

	// Verify equation (16): a*E(u)*v - b*u*E(v) = b*v*E(v)
	lhs := a.Mul(Eu).Mul(res.V).Sub(b.Mul(res.U).Mul(Ev))
	rhs := b.Mul(res.V).Mul(Ev)
	if !lhs.Sub(rhs).IsZero() {
		t.Fatalf("solution does not satisfy equation (16): lhs-rhs=%s", lhs.Sub(rhs))
	}

	// Example 23.22 gives U=1 and V=x (up to units).
	wantV := x
	if !res.V.Sub(wantV).IsZero() {
		t.Fatalf("expected V=%s, got %s", wantV, res.V)
	}
	if !res.U.IsOne() {
		t.Fatalf("expected U=1, got %s", res.U)
	}
}

func TestGosperSummationFromRatio_Example2326Unsolvable(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)

	// sigma = x/(x+1): Example 23.26 is unsolvable.
	a := x
	b := x.Add(one)

	res, err := GosperSummationFromRatio(a, b)
	if err != nil {
		t.Fatalf("GosperSummationFromRatio failed: %v", err)
	}
	if res == nil {
		t.Fatalf("expected non-nil result")
	}
	if res.HasSolution {
		t.Fatalf("expected unsolvable case for Example 23.26")
	}
}

func TestGosperSummationForRationalTerm_VerifyForwardDifference(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	g := x // summand g(x)=x

	f, ok, err := GosperSummationForRationalTerm(g, "x")
	if err != nil {
		t.Fatalf("GosperSummationForRationalTerm failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected solvable rational term")
	}

	xPlusOne := x.Add(rationalOne)
	Ef := substituteVarInRationalFunc(f, "x", xPlusOne).Simplify()
	if !Ef.Sub(f).Sub(g).Simplify().IsZero() {
		t.Fatalf("forward-difference verification failed: E(f)-f-g = %s", Ef.Sub(f).Sub(g).Simplify())
	}
}
