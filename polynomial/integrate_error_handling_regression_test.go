package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// The early pure-(t^2+1)^m branch and its applyHypertangentEarlyPolynomialCorrection helper were
// removed by Ferratica-rhzgu (they discarded q2 and the k-remainder). The property this
// test guarded survives on the single remaining path: a failure of the IntegrateHypertangentPolynomial
// step must not be reported as elementary -- and, since a failure proves nothing, not as
// non-elementary either. It is a typed decline.
func TestIntegrateHypertangentEarlyPolynomialErrorHandled(t *testing.T) {
	origMain := integrateHypertangentPolynomialMainFn
	defer func() { integrateHypertangentPolynomialMainFn = origMain }()

	integrateHypertangentPolynomialMainFn = func(p *PolyOverField, D *DiffOperator, fieldVar string) (*IntegrateHypertangentPolynomialResult, error) {
		return nil, fmt.Errorf("forced polynomial-step failure")
	}

	field, fNum, fDen := rhzguTanField(t, "", "x/(t^2+1)")
	res, err := IntegrateHypertangent(fNum, fDen, field, "t")
	if err == nil {
		t.Fatalf("forced polynomial-step failure must decline, got result elementary=%v", res.IsElementary)
	}
	if !errors.Is(err, errHypertangentDeclined) {
		t.Fatalf("forced polynomial-step failure must be a typed decline, got %v", err)
	}
}

func TestIntegrateStringConversionFailureReturnsError(t *testing.T) {
	origSafe := polyMVToPolyOverFieldSafeFn
	defer func() { polyMVToPolyOverFieldSafeFn = origSafe }()

	polyMVToPolyOverFieldSafeFn = func(p *PolyMV, mainVar string) (*PolyOverField, error) {
		return nil, fmt.Errorf("forced conversion failure")
	}

	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("IntegrateString panicked on conversion failure: %v", r)
		}
	}()

	_, err := IntegrateString("x", "x")
	if err == nil {
		t.Fatalf("expected conversion error, got nil")
	}
	if !strings.Contains(err.Error(), "conversion error") {
		t.Fatalf("error %q does not contain conversion context", err.Error())
	}
}

// reduceToHypertangentElement was removed by Ferratica-rhzgu: it rejected EVERY
// denominator other than 1, because the cross-multiplied h - Dg2 was never reduced. Its successor
// cancels the gcd in k[t] first.
func TestHypertangentReduceFractionCancelsCommonFactor(t *testing.T) {
	fieldVar := "t"
	xPlusT := NewPolyOverFieldVar(fieldVar).Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	num := xPlusT.Mul(NewPolyOverFieldConst(NewRationalFuncFromInt(3)))
	den := xPlusT.Mul(NewPolyOverFieldConst(NewRationalFuncFromInt(2)))

	gotNum, gotDen, err := hypertangentReduceFraction(num, den)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if gotDen.Degree() != 0 || !gotDen.LeadingCoeff().IsOne() {
		t.Fatalf("expected denominator 1, got %v", gotDen)
	}
	want := NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 2)))
	if !gotNum.Sub(want).IsZero() {
		t.Fatalf("expected 3/2, got %v", gotNum)
	}

	// A genuine non-polynomial element keeps its denominator.
	n2, d2, err := hypertangentReduceFraction(NewPolyOverFieldConst(rationalOne), createTSquaredPlusOne(fieldVar))
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if d2.Degree() != 2 || n2.Degree() != 0 {
		t.Fatalf("1/(t^2+1) must stay a fraction, got (%v)/(%v)", n2, d2)
	}
}

func TestIntegrateHypertangentReducedRE_MaxIterationDoesNotClaimElementary(t *testing.T) {
	origCoupled := coupledDESystemHypertanFn
	defer func() { coupledDESystemHypertanFn = origCoupled }()

	coupledDESystemHypertanFn = func(
		f1, f2, g1, g2 *PolyOverField,
		field *DifferentialField,
		fieldVar string,
		depth int,
	) (*CoupledDESystemResult, error) {
		// Force a no-progress "solution" so the loop reaches its iteration cap.
		return &CoupledDESystemResult{
			Y1:          NewPolyOverFieldZero(),
			Y2:          NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	field := NewDifferentialField("x")
	field.DerivOp.VarDeriv["t"] = CreateHypertangentDiffOperator("t", rationalOne).VarDeriv["t"]
	p := NewReducedElement(NewPolyOverFieldConst(rationalOne), 1, "t")

	// A "solution" that does not lower the order at t^2+1 is not a solution of (5.20). Since
	// Ferratica-rhzgu that is detected on the first step and reported as an error (a
	// decline): it must neither claim elementary nor claim a proof of non-elementarity.
	result, err := IntegrateHypertangentReducedRE(p, field)
	if err == nil {
		t.Fatalf("no-progress CoupledDESystem solution must decline, got elementary=%v", result.IsElementary)
	}
}

func TestPolyMVToPolyOverFieldGeneralPreservesNestedCoefficient(t *testing.T) {
	coeff := NewPolyVar("x").Add(NewPolyConst(big.NewRat(1, 1)))
	input := &PolyMV{
		Var:  "t",
		Head: newTermMV(coeff, 2, nil),
	}

	got, err := polyMVToPolyOverFieldGeneral(input)
	if err != nil {
		t.Fatalf("polyMVToPolyOverFieldGeneral failed: %v", err)
	}

	want := NewPolyOverFieldMonomial("t", NewRationalFunc(coeff, polyOne), 2)
	if !got.Sub(want).IsZero() {
		t.Fatalf("conversion lost coefficient structure: got %v want %v", got, want)
	}
}

func TestPolyOverFieldToPolyMVRejectsNonPolynomialCoefficient(t *testing.T) {
	den := NewPolyVar("x").Add(NewPolyConst(big.NewRat(1, 1)))
	coeff := NewRationalFunc(polyOne, den)
	input := NewPolyOverFieldMonomial("t", coeff, 1)

	_, err := polyOverFieldToPolyMV(input)
	if err == nil {
		t.Fatalf("expected conversion error for rational coefficient")
	}
}

func TestIntegrateHypertangentReducedRE_NilInputNoPanic(t *testing.T) {
	field := NewDifferentialField("x")

	result, err := IntegrateHypertangentReducedRE(nil, field)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if result == nil || result.Q == nil {
		t.Fatalf("expected zero result for nil input")
	}
	if !result.IsElementary {
		t.Fatalf("nil input should return elementary zero result")
	}
}

// isKnownHypertangentHermiteObstruction mapped a Hermite failure on the SPECIAL part (t^2+1)^m to
// "non-elementary". Ferratica-rhzgu removed it: the special part never reaches Hermite
// (canonical representation, Bronstein p.139), and every remaining failure is a typed decline.
func TestHypertangentDeclineIsTyped(t *testing.T) {
	err := hypertangentDecline("step %d", 3)
	if !errors.Is(err, errHypertangentDeclined) {
		t.Fatalf("hypertangentDecline must wrap errHypertangentDeclined, got %v", err)
	}
	if !strings.Contains(err.Error(), "step 3") {
		t.Fatalf("decline message lost its detail: %v", err)
	}
}

func TestIsPowerOfTSquaredPlusOne(t *testing.T) {
	fieldVar := "t"
	t2p1 := createTSquaredPlusOne(fieldVar)
	if !isPowerOfTSquaredPlusOne(NewPolyOverFieldConst(rationalOne), fieldVar) {
		t.Fatalf("1 should be treated as (t^2+1)^0")
	}
	if !isPowerOfTSquaredPlusOne(polyPowHypertan(t2p1, 3), fieldVar) {
		t.Fatalf("expected true for (t^2+1)^3")
	}
	mixed := NewPolyOverFieldVar(fieldVar).Mul(t2p1)
	if isPowerOfTSquaredPlusOne(mixed, fieldVar) {
		t.Fatalf("expected false for mixed denominator t*(t^2+1)")
	}
	// Allow associates u*(t^2+1)^m with u ∈ k* (e.g. exponential generators).
	E := NewRationalFunc(NewPolyVar("E"), polyOne)
	withUnit := t2p1.Mul(NewPolyOverFieldConst(E))
	if !isPowerOfTSquaredPlusOne(withUnit, fieldVar) {
		t.Fatalf("expected true for E*(t^2+1), where E is a coefficient-field unit")
	}
}

func TestReducedElementFromFractionRejectsMixedDenominator(t *testing.T) {
	fieldVar := "t"
	num := NewPolyOverFieldConst(rationalOne)
	den := NewPolyOverFieldVar(fieldVar).Mul(createTSquaredPlusOne(fieldVar))

	_, err := ReducedElementFromFraction(num, den, fieldVar)
	if err == nil {
		t.Fatalf("expected error for denominator with non-(t^2+1) factor")
	}
}

func TestReducedElementFromFractionCancelsExtraFactorExactly(t *testing.T) {
	fieldVar := "t"
	num := NewPolyOverFieldVar(fieldVar)
	den := NewPolyOverFieldVar(fieldVar).Mul(createTSquaredPlusOne(fieldVar))

	re, err := ReducedElementFromFraction(num, den, fieldVar)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if re == nil {
		t.Fatalf("expected reduced element")
	}
	if re.DenPower != 1 {
		t.Fatalf("expected DenPower=1, got %d", re.DenPower)
	}
	if !re.Num.IsOne() {
		t.Fatalf("expected numerator 1 after exact cancellation, got %v", re.Num)
	}
}

func TestReducedElementFromFractionAcceptsConstantAssociateDenominator(t *testing.T) {
	fieldVar := "t"
	num := NewPolyOverFieldConst(rationalOne)
	two := NewRationalConst(big.NewRat(2, 1))
	den := createTSquaredPlusOne(fieldVar).Mul(NewPolyOverFieldConst(two))

	re, err := ReducedElementFromFraction(num, den, fieldVar)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if re == nil {
		t.Fatalf("expected reduced element")
	}
	if re.DenPower != 1 {
		t.Fatalf("expected DenPower=1, got %d", re.DenPower)
	}
	wantNum := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 2)))
	if !re.Num.Sub(wantNum).IsZero() {
		t.Fatalf("expected numerator 1/2 after constant normalization, got %v", re.Num)
	}
}

func TestCombineWithReducedElementPreservesDenominator(t *testing.T) {
	fieldVar := "t"
	gNum := NewPolyOverFieldConst(rationalOne)
	gDen := NewPolyOverFieldConst(rationalOne)
	q := NewReducedElement(NewPolyOverFieldConst(rationalOne), 1, fieldVar)

	gotNum, gotDen := combineWithReducedElement(gNum, gDen, q, fieldVar)

	wantDen := createTSquaredPlusOne(fieldVar)
	wantNum := wantDen.Add(NewPolyOverFieldConst(rationalOne))
	if !gotDen.Sub(wantDen).IsZero() {
		t.Fatalf("denominator mismatch: got %v want %v", gotDen, wantDen)
	}
	if !gotNum.Sub(wantNum).IsZero() {
		t.Fatalf("numerator mismatch: got %v want %v", gotNum, wantNum)
	}
}
