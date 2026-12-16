package polynomial

import "testing"

func TestRdeSpecialDenomExp_NegativeShiftProducesTMultiplier(t *testing.T) {
	fieldVar := "t"
	D := CreateHyperexponentialDiffOperator(fieldVar, rationalOne) // Dt = t

	a := NewPolyOverFieldConst(rationalOne)
	b := rationalOne
	c := rationalZero

	res, err := RdeSpecialDenomExp(a, b, c, D, fieldVar)
	if err != nil {
		t.Fatalf("RdeSpecialDenomExp failed: %v", err)
	}

	wantH := NewPolyOverFieldVar(fieldVar)
	if !res.H.Sub(wantH).IsZero() {
		t.Fatalf("unexpected H: got %v, want %v", res.H, wantH)
	}
	if !res.A.IsOne() {
		t.Fatalf("expected A=1, got %v", res.A)
	}
	if !res.B.IsZero() {
		t.Fatalf("expected B=0 after cancellation shift, got %v", res.B)
	}
	if !res.C.IsZero() {
		t.Fatalf("expected C=0, got %v", res.C)
	}

	// Invariant check: for q = 1/t, r=q*H=1 must satisfy transformed equation.
	q := NewRationalFunc(polyOne, NewPolyVar(fieldVar))
	r := q.Mul(NewRationalFunc(res.H.ToPolyMV(), polyOne))
	if !r.Den.IsOne() {
		t.Fatalf("expected polynomial r, got %v", r)
	}
	rPoly := convertPolyMVToPolyOverField(r.Num, fieldVar)
	Dr, derr := D.DerivPolyOverField(rPoly)
	if derr != nil {
		t.Fatalf("failed computing Dr: %v", derr)
	}
	lhs := res.A.Mul(Dr).Add(res.B.Mul(rPoly))
	if !lhs.Sub(res.C).IsZero() {
		t.Fatalf("transformed equation mismatch: lhs=%v rhs=%v", lhs, res.C)
	}
}

func TestParamRdeSpecialDenomExp_ScalesParametricTerms(t *testing.T) {
	fieldVar := "t"
	D := CreateHyperexponentialDiffOperator(fieldVar, rationalOne) // Dt = t

	a := NewPolyOverFieldConst(rationalOne)
	b := rationalOne
	g1 := NewRationalFunc(polyOne, NewPolyVar(fieldVar)) // 1/t

	res, err := ParamRdeSpecialDenomExp(a, b, []*RationalFunc{g1}, D, fieldVar)
	if err != nil {
		t.Fatalf("ParamRdeSpecialDenomExp failed: %v", err)
	}
	if len(res.G) != 1 {
		t.Fatalf("unexpected transformed term count: %d", len(res.G))
	}
	if !res.A.IsOne() {
		t.Fatalf("expected A=1, got %v", res.A)
	}
	if !res.B.IsZero() {
		t.Fatalf("expected B=0 after cancellation shift, got %v", res.B)
	}
	if !res.H.Sub(NewPolyOverFieldVar(fieldVar)).IsZero() {
		t.Fatalf("expected H=t, got %v", res.H)
	}
	if !res.G[0].Sub(rationalOne).Simplify().IsZero() {
		t.Fatalf("expected transformed g1=1, got %v", res.G[0])
	}
}

func TestRdeSpecialDenomTan_ClearsSpecialPole(t *testing.T) {
	fieldVar := "t"
	D := CreateHypertangentDiffOperator(fieldVar, rationalOne) // Dt = t^2 + 1

	tVar := NewPolyOverFieldVar(fieldVar)
	p := tVar.Mul(tVar).Add(NewPolyOverFieldConst(rationalOne))
	pRF := NewRationalFunc(p.ToPolyMV(), polyOne)

	a := NewPolyOverFieldConst(rationalOne)
	b := pRF.Inv() // 1/(t^2+1)
	c := rationalOne

	res, err := RdeSpecialDenomTan(a, b, c, D, fieldVar)
	if err != nil {
		t.Fatalf("RdeSpecialDenomTan failed: %v", err)
	}

	if !res.A.Sub(p).IsZero() {
		t.Fatalf("unexpected A: got %v, want %v", res.A, p)
	}
	if !res.B.IsOne() {
		t.Fatalf("expected B=1, got %v", res.B)
	}
	if !res.C.Sub(p).IsZero() {
		t.Fatalf("unexpected C: got %v, want %v", res.C, p)
	}
	if !res.H.IsOne() {
		t.Fatalf("expected H=1, got %v", res.H)
	}
}

func TestParamRdeSpecialDenomTan_ClearsSpecialPole(t *testing.T) {
	fieldVar := "t"
	D := CreateHypertangentDiffOperator(fieldVar, rationalOne) // Dt = t^2 + 1

	tVar := NewPolyOverFieldVar(fieldVar)
	p := tVar.Mul(tVar).Add(NewPolyOverFieldConst(rationalOne))
	pRF := NewRationalFunc(p.ToPolyMV(), polyOne)

	a := NewPolyOverFieldConst(rationalOne)
	b := pRF.Inv() // 1/(t^2+1)
	g1 := pRF.Inv()

	res, err := ParamRdeSpecialDenomTan(a, b, []*RationalFunc{g1}, D, fieldVar)
	if err != nil {
		t.Fatalf("ParamRdeSpecialDenomTan failed: %v", err)
	}

	if !res.A.Sub(p).IsZero() {
		t.Fatalf("unexpected A: got %v, want %v", res.A, p)
	}
	if !res.B.IsOne() {
		t.Fatalf("expected B=1, got %v", res.B)
	}
	if !res.H.IsOne() {
		t.Fatalf("expected H=1, got %v", res.H)
	}
	if len(res.G) != 1 {
		t.Fatalf("unexpected transformed term count: %d", len(res.G))
	}
	if !res.G[0].Sub(rationalOne).Simplify().IsZero() {
		t.Fatalf("expected transformed g1=1, got %v", res.G[0])
	}
}
