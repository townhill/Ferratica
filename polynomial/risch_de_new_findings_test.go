package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

func TestRischDEGeneralDenominatorFallbackAvoidsDuplicateSolve(t *testing.T) {
	x := NewPolyVar("x")
	q := x.Add(polyOne)
	fullRepeated := q.Mul(q)

	t.Run("squarefree no-solution is solved once", func(t *testing.T) {
		calls := 0
		got, err := solveRischDEGeneralWithDenominatorFallback(q, q, func(*PolyMV) (*RischDEResultRational, error) {
			calls++
			return &RischDEResultRational{HasSolution: false}, nil
		})
		if err != nil || got == nil || got.HasSolution {
			t.Fatalf("unexpected result: got=%#v err=%v", got, err)
		}
		if calls != 1 {
			t.Fatalf("identical squarefree/full denominator was solved %d times, want 1", calls)
		}
	})

	t.Run("repeated denominator retains full fallback", func(t *testing.T) {
		calls := 0
		got, err := solveRischDEGeneralWithDenominatorFallback(q, fullRepeated, func(*PolyMV) (*RischDEResultRational, error) {
			calls++
			return &RischDEResultRational{HasSolution: calls == 2}, nil
		})
		if err != nil || got == nil || !got.HasSolution {
			t.Fatalf("full-denominator fallback was not retained: got=%#v err=%v", got, err)
		}
		if calls != 2 {
			t.Fatalf("distinct squarefree/full denominators used %d solves, want 2", calls)
		}
	})

	t.Run("squarefree success never falls back", func(t *testing.T) {
		calls := 0
		got, err := solveRischDEGeneralWithDenominatorFallback(q, fullRepeated, func(*PolyMV) (*RischDEResultRational, error) {
			calls++
			return &RischDEResultRational{HasSolution: true}, nil
		})
		if err != nil || got == nil || !got.HasSolution || calls != 1 {
			t.Fatalf("successful squarefree solve: got=%#v err=%v calls=%d", got, err, calls)
		}
	})

	t.Run("identical denominator preserves error", func(t *testing.T) {
		wantErr := errors.New("sentinel")
		calls := 0
		got, err := solveRischDEGeneralWithDenominatorFallback(q, q, func(*PolyMV) (*RischDEResultRational, error) {
			calls++
			return nil, wantErr
		})
		if got != nil || !errors.Is(err, wantErr) || calls != 1 {
			t.Fatalf("error propagation: got=%#v err=%v calls=%d", got, err, calls)
		}
	})
}

func TestSquarefreePartPolyMVInVar_RemovesRepeatedFactors(t *testing.T) {
	x := NewPolyVar("x")
	one := NewPolyConst(big.NewRat(1, 1))
	xMinus1 := x.Sub(one)
	den := xMinus1.Mul(xMinus1).Mul(x.Add(one))

	gotMV, err := squarefreePartPolyMVInVar(den, "x")
	if err != nil {
		t.Fatalf("squarefreePartPolyMVInVar failed: %v", err)
	}

	got := convertPolyMVToPolyOverField(gotMV, "x")
	want := convertPolyMVToPolyOverField(xMinus1.Mul(x.Add(one)), "x")

	gotMonic, _, err := PolyMonic(got)
	if err != nil {
		t.Fatalf("PolyMonic(got) failed: %v", err)
	}
	wantMonic, _, err := PolyMonic(want)
	if err != nil {
		t.Fatalf("PolyMonic(want) failed: %v", err)
	}

	if !gotMonic.Sub(wantMonic).IsZero() {
		t.Fatalf("unexpected squarefree part: got=%v want=%v", gotMonic, wantMonic)
	}
}

func TestRischDEGeneral_RepeatedDenominatorCase(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	x := NewPolyVar("x")
	one := NewPolyConst(big.NewRat(1, 1))
	den := x.Sub(one).Mul(x.Sub(one))
	g := NewRationalFunc(polyOne, den)

	res, err := RischDEGeneral(rationalZero, g, D, nil, "x")
	if err != nil {
		t.Fatalf("RischDEGeneral failed: %v", err)
	}
	if !res.HasSolution || res.Y == nil {
		t.Fatalf("expected solution for Dy=1/(x-1)^2")
	}

	diff := D.DerivRationalFunc(res.Y).Sub(g).Simplify()
	if !diff.IsZero() {
		t.Fatalf("solution does not satisfy DE: residual=%s", diff.String())
	}
}

func TestRischDEInKRecursive_FallbackToGeneralSolver(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Build a solvable equation Dy + b*y = c with nontrivial rational b,c.
	yExpected := x.Div(x.Add(rationalOne))
	b := x
	c := D.DerivRationalFunc(yExpected).Add(b.Mul(yExpected))

	y, hasSol, err := RischDEInKRecursive(b, c, D, 0)
	if err != nil {
		t.Fatalf("RischDEInKRecursive failed: %v", err)
	}
	if !hasSol || y == nil {
		t.Fatalf("expected solution from general fallback")
	}

	residual := D.DerivRationalFunc(y).Add(b.Mul(y)).Sub(c).Simplify()
	if !residual.IsZero() {
		t.Fatalf("computed y does not satisfy DE: residual=%s", residual.String())
	}
}

func TestRischDEInKRecursive_NoBaseVarUsesGeneralFallback(t *testing.T) {
	tVar := NewRationalFunc(NewPolyVar("t"), polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": tVar, // no variable with D(v)=1
		},
	}

	b := rationalOne
	c := tVar
	y, hasSol, err := RischDEInKRecursive(b, c, D, 0)
	if err != nil {
		t.Fatalf("RischDEInKRecursive failed: %v", err)
	}
	if !hasSol || y == nil {
		t.Fatalf("expected solution for Dy + y = t with D(t)=t")
	}

	residual := D.DerivRationalFunc(y).Add(b.Mul(y)).Sub(c).Simplify()
	if !residual.IsZero() {
		t.Fatalf("computed y does not satisfy DE: residual=%s", residual.String())
	}
}

func TestRischDEInK_NoBaseVar_BZeroUsesGeneralFallback(t *testing.T) {
	tVar := NewRationalFunc(NewPolyVar("t"), polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": tVar, // no variable with D(v)=1
		},
	}

	y, hasSol, err := RischDEInK(rationalZero, tVar, D)
	if err != nil {
		t.Fatalf("RischDEInK failed: %v", err)
	}
	if !hasSol || y == nil {
		t.Fatalf("expected solution for Dy=t with D(t)=t")
	}

	residual := D.DerivRationalFunc(y).Sub(tVar).Simplify()
	if !residual.IsZero() {
		t.Fatalf("computed y does not satisfy DE: residual=%s", residual.String())
	}
}

func TestExtractBetaForDegree_NonlinearLinearTermCorrection(t *testing.T) {
	tPoly := NewPolyVar("t")
	three := NewPolyConst(big.NewRat(3, 1))
	DtPoly := tPoly.Mul(tPoly).Add(tPoly.Mul(three)).Add(polyOne) // t^2 + 3t + 1
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalFunc(DtPoly, polyOne),
		},
	}

	bBar := NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1)))
	beta := extractBetaForDegree(bBar, D, "t", 2)

	want := NewRationalConst(big.NewRat(11, 1)) // 5 + 2*3
	if !beta.Sub(want).Simplify().IsZero() {
		t.Fatalf("unexpected beta: got=%s want=%s", beta.String(), want.String())
	}
}

func TestRischDEParametricRecursiveStep_UsesRDEBoundBeyondLegacyMargin(t *testing.T) {
	// Build a two-level field so recursive step solves in subfield top variable u:
	// K = Q(x, u, a), with D(u)=u and a algebraic over the coefficient field.
	// Equation in the subfield K0=Q(x,u): D(h) - 100*h = 0 has polynomial solution h=u^100.
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(x, "u"); err != nil {
		t.Fatalf("failed adding exp extension: %v", err)
	}
	minPolyA := NewPolyOverFieldMonomial("a", rationalOne, 2).
		Add(NewPolyOverFieldConst(rationalOne)) // a^2 + 1 = 0
	if err := field.AddAlgebraicExtension(minPolyA, "a"); err != nil {
		t.Fatalf("failed adding algebraic extension: %v", err)
	}

	beta := NewRationalConst(big.NewRat(-100, 1))
	rhsG := rationalZero
	rhsW := []*RationalFunc{}

	h, params, hasSol, err := RischDEParametricRecursiveStep(beta, rhsG, rhsW, field.DerivOp, field)
	if err != nil {
		t.Fatalf("RischDEParametricRecursiveStep failed: %v", err)
	}
	if !hasSol || h == nil {
		t.Fatalf("expected solution for D(h)-100h=0 in Q(x,u)")
	}
	if len(params) != 0 {
		t.Fatalf("expected no parameters, got %v", params)
	}

	residual := field.DerivOp.DerivRationalFunc(h).Add(beta.Mul(h)).Sub(rhsG).Simplify()
	if !residual.IsZero() {
		t.Fatalf("solution does not satisfy equation, residual=%s", residual.String())
	}
}

func TestSolveConstantFieldRDE_BetaZeroUsesParameters(t *testing.T) {
	beta := rationalZero
	rhsG := NewRationalConst(big.NewRat(5, 1))
	rhsW := []*RationalFunc{NewRationalConst(big.NewRat(2, 1))}

	h, params, hasSol, err := solveConstantFieldRDE(beta, rhsG, rhsW, nil)
	if err != nil {
		t.Fatalf("solveConstantFieldRDE failed: %v", err)
	}
	if !hasSol {
		t.Fatalf("expected parametric solution when beta=0 and rhsW nonzero")
	}
	if h == nil || !h.IsZero() {
		t.Fatalf("expected h=0, got %v", h)
	}
	if len(params) != 1 || params[0] == nil {
		t.Fatalf("expected one fixed parameter, got %v", params)
	}

	// Verify rhsG + c1*rhsW1 = 0.
	check := rhsG.Add(params[0].Mul(rhsW[0])).Simplify()
	if !check.IsZero() {
		t.Fatalf("parameter assignment does not satisfy equation, residual=%s", check.String())
	}
}

func TestCheckAllSpecialAreUnits_UsesIrreducibleSetEquality(t *testing.T) {
	tVar := NewPolyOverFieldVar("t")
	one := NewPolyOverFieldConst(rationalOne)
	tPlus1 := tVar.Add(one)
	tMinus1 := tVar.Sub(one)
	tPlus2 := tVar.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))

	// Same irreducible set {t+1, t-1} with different multiplicities.
	dS := tPlus1.Mul(tPlus1).Mul(tMinus1)
	eS := tPlus1.Mul(tPlus1).Mul(tPlus1).Mul(tMinus1).Mul(tMinus1)
	if !checkAllSpecialAreUnits(dS, []*PolyOverField{eS}) {
		t.Fatalf("expected matching special irreducible sets")
	}

	// Different irreducible set.
	eDifferent := tPlus1.Mul(tPlus2)
	if checkAllSpecialAreUnits(dS, []*PolyOverField{eDifferent}) {
		t.Fatalf("expected mismatch for different special irreducible sets")
	}
}

func TestSolveCoupledRDESystem_PreservesCoefficientDenominator(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
		},
		ConstantVars: map[string]bool{
			"u": true,
		},
	}

	u := NewPolyVar("u")
	g := NewRationalFunc(polyOne, u.Add(polyOne))

	A := [][]*RationalFunc{{rationalZero}}
	G := []*RationalFunc{g}

	sol, err := solveCoupledRDESystem(A, G, D, "x", nil)
	if err != nil {
		t.Fatalf("solveCoupledRDESystem failed: %v", err)
	}
	if len(sol) != 1 || sol[0] == nil {
		t.Fatalf("expected one solution component")
	}

	residual := D.DerivRationalFunc(sol[0]).Sub(g).Simplify()
	if !residual.IsZero() {
		t.Fatalf("solution lost coefficient denominator: residual=%s, sol=%s", residual.String(), sol[0].String())
	}
}
