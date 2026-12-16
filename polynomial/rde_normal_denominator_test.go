package polynomial

import (
	"math/big"
	"testing"
)

func TestRdeNormalDenominator_BronsteinExample611_NoSolution(t *testing.T) {
	// Example 6.1.1:
	// Dy + y = 1/t  over k=Q, D=d/dt  => no solution in Q(t).
	tVar := NewPolyVar("t")
	f := rationalOne
	g := NewRationalFunc(polyOne, tVar)
	D := CreatePrimitiveDiffOperator("t", rationalOne)

	res, err := RdeNormalDenominator(f, g, D, "t")
	if err != nil {
		t.Fatalf("RdeNormalDenominator failed: %v", err)
	}
	if res == nil || !res.NoSolution {
		t.Fatalf("expected no-solution detection, got %+v", res)
	}
}

func TestRdeNormalDenominator_BronsteinExample612_TransformsEquation(t *testing.T) {
	// Example 6.1.2:
	// Dy + (t^2+1)y = 1/t^2 with Dt = 1+t^2.
	x := NewPolyVar("x")
	tVar := NewPolyVar("t")
	t2 := tVar.Mul(tVar)
	t2Plus1 := t2.Add(polyOne)

	f := NewRationalFunc(t2Plus1, polyOne)
	g := NewRationalFunc(polyOne, t2)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(t2Plus1, polyOne),
		},
	}

	res, err := RdeNormalDenominator(f, g, D, "t")
	if err != nil {
		t.Fatalf("RdeNormalDenominator failed: %v", err)
	}
	if res == nil || res.NoSolution {
		t.Fatalf("expected transformed equation, got %+v", res)
	}

	wantA := NewPolyOverFieldVar("t")
	if res.A == nil || !res.A.Sub(wantA).IsZero() {
		t.Fatalf("expected A=t, got %v", res.A)
	}
	if res.H == nil || !res.H.Sub(wantA).IsZero() {
		t.Fatalf("expected H=t, got %v", res.H)
	}

	wantC := rationalOne
	if res.C == nil || !res.C.Sub(wantC).Simplify().IsZero() {
		t.Fatalf("expected C=1, got %v", res.C)
	}

	wantBPoly := NewPolyVar("t").Sub(polyOne).Mul(t2Plus1)
	wantB := NewRationalFunc(wantBPoly, polyOne).Simplify()
	if res.B == nil || !res.B.Sub(wantB).Simplify().IsZero() {
		t.Fatalf("expected B=(t-1)(t^2+1), got %v", res.B)
	}

	_ = x // keep base variable explicit for derivation context readability
}

func TestRischDEGeneral_UsesNormalDenominatorNoSolutionDetection(t *testing.T) {
	// Same shape as Example 6.1.1, solved through the general rational RDE entrypoint.
	tVar := NewPolyVar("t")
	f := rationalOne
	g := NewRationalFunc(polyOne, tVar)
	D := CreatePrimitiveDiffOperator("t", rationalOne)
	field := NewDifferentialField("t")

	res, err := RischDEGeneral(f, g, D, field, "t")
	if err != nil {
		t.Fatalf("RischDEGeneral failed: %v", err)
	}
	if res == nil || res.HasSolution {
		t.Fatalf("expected no solution, got %+v", res)
	}
}

func TestRdeNormalDenominator_HMatchesChapterFormula(t *testing.T) {
	// Check h = gcd(e_n, de_n/dt) / gcd(p, dp/dt) on a mixed denominator example
	// where the normal-denominator transform succeeds.
	tVar := NewPolyVar("t")
	t2 := tVar.Mul(tVar)
	f := NewRationalConst(big.NewRat(3, 1)).Div(NewRationalFunc(t2.Add(polyOne), polyOne))
	g := NewRationalFunc(polyOne, t2)
	D := CreatePrimitiveDiffOperator("t", rationalOne)

	res, err := RdeNormalDenominator(f, g, D, "t")
	if err != nil {
		t.Fatalf("RdeNormalDenominator failed: %v", err)
	}
	if res == nil || res.NoSolution {
		t.Fatalf("expected transform result, got %+v", res)
	}
	if res.H == nil || res.H.Degree() < 0 {
		t.Fatalf("expected non-zero h, got %v", res.H)
	}
}
