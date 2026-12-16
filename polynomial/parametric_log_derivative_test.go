package polynomial

import (
	"math/big"
	"testing"
)

func TestParametricLogDerivativeCandidateRatio_BronsteinExample731(t *testing.T) {
	x := NewPolyVar("x")
	tVar := NewPolyVar("t")

	t2 := tVar.Mul(tVar)
	xT2 := x.Mul(t2)
	twoXT2 := NewPolyConst(big.NewRat(2, 1)).Mul(xT2)

	// f = (5 t^2 + t - 6)/(2 x t^2)
	fNum := NewPolyConst(big.NewRat(5, 1)).Mul(t2).Add(tVar).Sub(NewPolyConst(big.NewRat(6, 1)))
	f := NewRationalFunc(fNum, twoXT2).Simplify()

	// w = D(theta)/theta = -1/(x t^2)
	w := NewRationalFunc(NewPolyConst(big.NewRat(-1, 1)), xT2).Simplify()

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(polyOne, x), // Dt = 1/x
		},
	}

	c, state, err := parametricLogDerivativeCandidateRatio(f, w, D, "t")
	if err != nil {
		t.Fatalf("candidate extraction failed: %v", err)
	}
	if state != parametricCandidateUnique {
		t.Fatalf("expected unique candidate, got state=%v", state)
	}
	if c == nil || c.Cmp(big.NewRat(3, 1)) != 0 {
		t.Fatalf("expected c=3, got %v", c)
	}
}

func TestParametricLogarithmicDerivative_BronsteinExample731_Solved(t *testing.T) {
	x := NewPolyVar("x")
	tVar := NewPolyVar("t")

	t2 := tVar.Mul(tVar)
	xT2 := x.Mul(t2)
	twoXT2 := NewPolyConst(big.NewRat(2, 1)).Mul(xT2)

	fNum := NewPolyConst(big.NewRat(5, 1)).Mul(t2).Add(tVar).Sub(NewPolyConst(big.NewRat(6, 1)))
	f := NewRationalFunc(fNum, twoXT2).Simplify()
	w := NewRationalFunc(NewPolyConst(big.NewRat(-1, 1)), xT2).Simplify()

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(polyOne, x), // Dt = 1/x
		},
	}

	res, err := ParametricLogarithmicDerivative(f, w, D, "t")
	if err != nil {
		t.Fatalf("ParametricLogarithmicDerivative failed: %v", err)
	}
	if res == nil || res.Status != ParametricLogDerivativeSolved {
		t.Fatalf("expected solved status, got %+v", res)
	}
	if res.N != 2 || res.M != 6 {
		t.Fatalf("expected (n,m)=(2,6), got (%d,%d)", res.N, res.M)
	}
	assertParametricLogDerivativeWitness(t, f, w, D, res)
}

func TestParametricLogarithmicDerivative_BronsteinExample732_StructureFallback(t *testing.T) {
	// Example 7.3.2 shape: f and w both in the coefficient field, so z ∈ k and the
	// 7.3 heuristic is inconclusive. The structure-theorem fallback reduces to
	// the constant-field equation 11 = m.
	f := NewRationalConst(big.NewRat(11, 1))
	w := rationalOne
	D := CreatePrimitiveDiffOperator("t", rationalOne)

	res, err := ParametricLogarithmicDerivative(f, w, D, "t")
	if err != nil {
		t.Fatalf("ParametricLogarithmicDerivative failed: %v", err)
	}
	if res == nil || res.Status != ParametricLogDerivativeSolved {
		t.Fatalf("expected solved status, got %+v", res)
	}
	if res.N != 1 || res.M != 11 {
		t.Fatalf("expected (n,m)=(1,11), got (%d,%d)", res.N, res.M)
	}
	assertParametricLogDerivativeWitness(t, f, w, D, res)
}

func TestParametricLogarithmicDerivative_ExactRadicalScaleBeyondBound(t *testing.T) {
	x := NewPolyVar("x")
	scale := int64(65)
	f := NewRationalFunc(polyOne, NewPolyConst(big.NewRat(scale, 1)).Mul(x)).Simplify()
	w := rationalZero
	D := CreateBaseDiffOperator("x")

	res, err := ParametricLogarithmicDerivative(f, w, D, "x")
	if err != nil {
		t.Fatalf("ParametricLogarithmicDerivative failed: %v", err)
	}
	if res == nil || res.Status != ParametricLogDerivativeSolved {
		t.Fatalf("expected solved status, got %+v", res)
	}
	if res.N != int(scale) || res.M != 0 {
		t.Fatalf("expected (n,m)=(%d,0), got (%d,%d)", scale, res.N, res.M)
	}
	assertParametricLogDerivativeWitness(t, f, w, D, res)
}

func TestParametricLogarithmicDerivative_ProvesNoSolutionForConstantDerivative(t *testing.T) {
	f := rationalOne
	w := rationalZero
	D := CreateBaseDiffOperator("x")

	res, err := ParametricLogarithmicDerivative(f, w, D, "x")
	if err != nil {
		t.Fatalf("ParametricLogarithmicDerivative failed: %v", err)
	}
	if res == nil || res.Status != ParametricLogDerivativeNoSolution {
		t.Fatalf("expected no-solution status, got %+v", res)
	}
}

func TestIsDerivativeOfLogPlusMultiple_Chapter73CandidatePath(t *testing.T) {
	x := NewPolyVar("x")
	tVar := NewPolyVar("t")
	t2 := tVar.Mul(tVar)
	xT2 := x.Mul(t2)

	// eta = -1/(x t^2)
	eta := NewRationalFunc(NewPolyConst(big.NewRat(-1, 1)), xT2).Simplify()

	// f = 1/x + 3*eta = 1/x - 3/(x t^2)
	invX := NewRationalFunc(polyOne, x)
	f := invX.Add(NewRationalConst(big.NewRat(3, 1)).Mul(eta)).Simplify()

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(polyOne, x), // Dt = 1/x
		},
	}

	u, m, ok := IsDerivativeOfLogPlusMultiple(f, eta, D)
	if !ok {
		t.Fatalf("expected decomposition f = D(u)/u + m*eta")
	}
	if m != 3 {
		t.Fatalf("expected m=3, got %d", m)
	}
	if u == nil || u.IsZero() {
		t.Fatalf("expected non-zero u")
	}

	got := D.DerivRationalFunc(u).Div(u).Add(NewRationalConst(big.NewRat(int64(m), 1)).Mul(eta)).Simplify()
	if !got.Sub(f).Simplify().IsZero() {
		t.Fatalf("decomposition verification failed: got=%v want=%v", got, f)
	}
}

func assertParametricLogDerivativeWitness(t *testing.T, f, w *RationalFunc, D *DiffOperator, res *ParametricLogDerivativeResult) {
	t.Helper()
	if res == nil || res.Status != ParametricLogDerivativeSolved || res.N == 0 || res.V == nil || res.V.IsZero() {
		t.Fatalf("invalid solved witness: %+v", res)
	}
	nRF := NewRationalConst(big.NewRat(int64(res.N), 1))
	mRF := NewRationalConst(big.NewRat(int64(res.M), 1))
	lhs := nRF.Mul(f).Simplify()
	rhs := D.DerivRationalFunc(res.V).Div(res.V).Add(mRF.Mul(w)).Simplify()
	if !lhs.Sub(rhs).Simplify().IsZero() {
		t.Fatalf("witness verification failed: lhs=%v rhs=%v", lhs, rhs)
	}
}
