package polynomial

import (
	"math/big"
	"testing"
)

func TestSimplificationInvariants_RepeatedPartAndRadical_SignAndDeterminism(t *testing.T) {
	x := NewPolyVar("x")
	base := polyMVPow(x, 2).Mul(polyMVPow(x.Add(polyOne), 3))

	cases := []struct {
		name  string
		scale *PolyMV
	}{
		{name: "unit", scale: polyOne},
		{name: "minus_one", scale: NewPolyConst(big.NewRat(-1, 1))},
		{name: "plus_two", scale: NewPolyConst(big.NewRat(2, 1))},
		{name: "minus_three", scale: NewPolyConst(big.NewRat(-3, 1))},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := tc.scale.Mul(base)
			repeated1, radical1, ok := repeatedPartAndRadical(p)
			if !ok {
				t.Fatalf("repeatedPartAndRadical returned ok=false")
			}
			repeated2, radical2, ok := repeatedPartAndRadical(p)
			if !ok {
				t.Fatalf("repeatedPartAndRadical second call returned ok=false")
			}

			if repeated1 == nil || radical1 == nil {
				t.Fatalf("expected non-nil decomposition")
			}
			if repeated1.Sign() < 0 {
				t.Fatalf("expected canonical non-negative repeated part sign, got %s", repeated1)
			}
			if repeated1.Sub(repeated2).IsZero() == false || radical1.Sub(radical2).IsZero() == false {
				t.Fatalf("expected deterministic decomposition, got (%s,%s) then (%s,%s)", repeated1, radical1, repeated2, radical2)
			}
			if repeated1.Mul(radical1).Sub(p).IsZero() == false {
				t.Fatalf("decomposition invariant failed: repeated*radical != p; repeated=%s radical=%s p=%s", repeated1, radical1, p)
			}
		})
	}
}

func TestSimplificationInvariants_RdeNormalDenominator_DeterministicAcrossEquivalentForms(t *testing.T) {
	tVar := NewPolyVar("t")
	t2 := tVar.Mul(tVar)
	t2Plus1 := t2.Add(polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalFunc(t2Plus1, polyOne),
		},
	}

	fCanonical := NewRationalFunc(t2Plus1, polyOne)
	gCanonical := NewRationalFunc(polyOne, t2)

	negTwo := NewPolyConst(big.NewRat(-2, 1))
	fEquivalent := NewRationalFunc(t2Plus1.Mul(negTwo), negTwo)
	gEquivalent := NewRationalFunc(tVar, tVar.Mul(t2))

	resCanonical, err := RdeNormalDenominator(fCanonical, gCanonical, D, "t")
	if err != nil {
		t.Fatalf("RdeNormalDenominator canonical failed: %v", err)
	}
	if resCanonical == nil || resCanonical.NoSolution {
		t.Fatalf("expected transformed canonical result, got %+v", resCanonical)
	}

	resEquivalent, err := RdeNormalDenominator(fEquivalent, gEquivalent, D, "t")
	if err != nil {
		t.Fatalf("RdeNormalDenominator equivalent failed: %v", err)
	}
	if resEquivalent == nil || resEquivalent.NoSolution {
		t.Fatalf("expected transformed equivalent result, got %+v", resEquivalent)
	}

	resCanonicalAgain, err := RdeNormalDenominator(fCanonical, gCanonical, D, "t")
	if err != nil {
		t.Fatalf("RdeNormalDenominator canonical second call failed: %v", err)
	}

	if !resCanonical.A.Sub(resEquivalent.A).IsZero() || !resCanonical.A.Sub(resCanonicalAgain.A).IsZero() {
		t.Fatalf("expected deterministic/equivalent A, got canonical=%v equivalent=%v again=%v", resCanonical.A, resEquivalent.A, resCanonicalAgain.A)
	}
	if !resCanonical.H.Sub(resEquivalent.H).IsZero() || !resCanonical.H.Sub(resCanonicalAgain.H).IsZero() {
		t.Fatalf("expected deterministic/equivalent H, got canonical=%v equivalent=%v again=%v", resCanonical.H, resEquivalent.H, resCanonicalAgain.H)
	}
	if !resCanonical.B.Sub(resEquivalent.B).Simplify().IsZero() || !resCanonical.B.Sub(resCanonicalAgain.B).Simplify().IsZero() {
		t.Fatalf("expected deterministic/equivalent B, got canonical=%v equivalent=%v again=%v", resCanonical.B, resEquivalent.B, resCanonicalAgain.B)
	}
	if !resCanonical.C.Sub(resEquivalent.C).Simplify().IsZero() || !resCanonical.C.Sub(resCanonicalAgain.C).Simplify().IsZero() {
		t.Fatalf("expected deterministic/equivalent C, got canonical=%v equivalent=%v again=%v", resCanonical.C, resEquivalent.C, resCanonicalAgain.C)
	}
}

func TestSimplificationInvariants_PrimitiveCancellationResidueCongruence_Families(t *testing.T) {
	x := NewPolyVar("x")
	xRF := NewRationalFunc(x, polyOne)
	den := x.Mul(x).Add(polyOne) // x^2 + 1
	denRF := NewRationalFunc(den, polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalOne,
		},
	}

	eta := rationalOne.Div(denRF)
	logDeriv := NewRationalConst(big.NewRat(2, 1)).Mul(xRF).Div(denRF) // D(log(x^2+1))

	for _, mExpected := range []int{0, 1, 2, 3} {
		t.Run("solution_m_family_"+big.NewInt(int64(mExpected)).String(), func(t *testing.T) {
			alpha := NewRationalFuncFromInt(mExpected).Mul(eta).Add(logDeriv).Simplify()
			m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
			if ambiguous {
				t.Fatalf("expected decisive result for m=%d family", mExpected)
			}
			if !found || m != mExpected {
				t.Fatalf("expected m=%d, got m=%d found=%v", mExpected, m, found)
			}

			m2, found2, ambiguous2 := primitiveCancellationIndex(alpha, eta, D)
			if m2 != m || found2 != found || ambiguous2 != ambiguous {
				t.Fatalf("expected deterministic tuple, got (%d,%v,%v) then (%d,%v,%v)", m, found, ambiguous, m2, found2, ambiguous2)
			}
		})
	}

	noSolutionFractions := []*big.Rat{
		big.NewRat(1, 2),
		big.NewRat(1, 3),
		big.NewRat(2, 3),
	}
	for _, frac := range noSolutionFractions {
		t.Run("no_solution_frac_"+frac.RatString(), func(t *testing.T) {
			alpha := NewRationalConst(frac).Mul(eta).Add(logDeriv).Simplify()
			m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
			if ambiguous {
				t.Fatalf("expected decisive no-solution for residue fraction %s", frac.RatString())
			}
			if found {
				t.Fatalf("expected no cancellation index for residue fraction %s, got m=%d", frac.RatString(), m)
			}
		})
	}
}
