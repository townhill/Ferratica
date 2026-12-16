package polynomial

import (
	"math/big"
	"testing"
)

// createTestHyperexpField creates a test differential field Q(x)(t) where t = exp(x).
func createTestHyperexpField(fieldVar string) *DifferentialField {
	D := CreateHyperexponentialDiffOperator(fieldVar, rationalOne)
	return createMinimalField(D, fieldVar)
}

// TestIntegrateHyperexponential_PolynomialPart tests that the polynomial part
// of the integrand is correctly integrated.
// This was a critical bug: integrating t (where t = e^x) would return 0
// instead of t, because the polynomial part was dropped.
func TestIntegrateHyperexponential_PolynomialPart(t *testing.T) {
	// t represents exp(x), so Dt = t (η = 1)
	fieldVar := "t"
	field := createTestHyperexpField(fieldVar)

	// Test 1: Integrate t (should give t, since D(t) = t)
	// fNum = t, fDen = 1
	fNum := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1) // t
	fDen := NewPolyOverFieldConst(NewRationalOne())            // 1

	result, err := IntegrateHyperexponential(fNum, fDen, field, fieldVar)
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}

	if !result.IsElementary {
		t.Errorf("Expected elementary integral, got non-elementary")
	}

	// The polynomial part should be t (the integral of t when Dt = t is t)
	// Verify by checking D(result) = fNum/fDen
	verified, err := VerifyHyperexponentialIntegral(result, fNum, fDen, field.DerivOp)
	if err != nil {
		t.Fatalf("Verification failed: %v", err)
	}
	if !verified {
		t.Errorf("Integral verification failed: D(result) ≠ integrand")
		t.Logf("PolyPart: %v", result.PolyPart)
		t.Logf("GNum: %v", result.GNum)
		t.Logf("GDen: %v", result.GDen)
	}

	// The polynomial part should be non-zero
	if result.PolyPart.IsZero() {
		t.Errorf("Expected non-zero polynomial part, got zero")
	}
}

// TestIntegrateHyperexponential_t2 tests integrating t² where t = e^x.
// ∫t² dt = t²/2 (since D(t²/2) = t·t = t²)
func TestIntegrateHyperexponential_t2(t *testing.T) {
	fieldVar := "t"
	field := createTestHyperexpField(fieldVar)

	// fNum = t², fDen = 1
	fNum := NewPolyOverFieldMonomial(fieldVar, rationalOne, 2) // t²
	fDen := NewPolyOverFieldConst(NewRationalOne())            // 1

	result, err := IntegrateHyperexponential(fNum, fDen, field, fieldVar)
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}

	if !result.IsElementary {
		t.Errorf("Expected elementary integral, got non-elementary")
	}

	// Verify D(result) = t²
	verified, err := VerifyHyperexponentialIntegral(result, fNum, fDen, field.DerivOp)
	if err != nil {
		t.Fatalf("Verification failed: %v", err)
	}
	if !verified {
		t.Errorf("Integral verification failed: D(result) ≠ t²")
		t.Logf("PolyPart: %v", result.PolyPart)
		t.Logf("GNum: %v", result.GNum)
		t.Logf("GDen: %v", result.GDen)
	}
}

// TestIntegrateHyperexponential_AlgebraicConstantCoeff verifies constants in an algebraic tower.
func TestIntegrateHyperexponential_AlgebraicConstantCoeff(t *testing.T) {
	field := NewDifferentialField("x")

	// Add algebraic constant a with a^2 - 2 = 0.
	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	a := NewRationalFunc(NewPolyVar(aVar), polyOne)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(a.Mul(x), "t"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}

	fNum := NewPolyOverFieldMonomial("t", rationalOne, 1) // t
	fDen := NewPolyOverFieldConst(NewRationalOne())       // 1

	result, err := IntegrateHyperexponential(fNum, fDen, field, "t")
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}
	if result == nil || !result.IsElementary {
		t.Fatalf("expected elementary result, got %+v", result)
	}

	verified, err := VerifyHyperexponentialIntegral(result, fNum, fDen, field.DerivOp)
	if err != nil {
		t.Fatalf("verification failed: %v", err)
	}
	if !verified {
		t.Fatalf("D(result) did not match integrand for algebraic constant")
	}
}

// TestIntegrateHyperexponential_ProperFraction tests that proper fractions
// (where deg(num) < deg(den)) still work correctly.
func TestIntegrateHyperexponential_ProperFraction(t *testing.T) {
	fieldVar := "t"
	field := createTestHyperexpField(fieldVar)

	// Test: Integrate 1/t where t = e^x
	// Since D(t)=t, we have D(-1/t) = 1/t.
	fNum := NewPolyOverFieldConst(NewRationalOne())            // 1
	fDen := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1) // t

	result, err := IntegrateHyperexponential(fNum, fDen, field, fieldVar)
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}
	if result == nil || !result.IsElementary {
		t.Fatalf("expected elementary result for 1/t, got %+v", result)
	}
	if result.GNum == nil || result.GDen == nil {
		t.Fatalf("expected rational antiderivative part, got %+v", result)
	}
	ok, verifyErr := VerifyHyperexponentialIntegralSimple(result.GNum, result.GDen, fNum, fDen, field.DerivOp)
	if verifyErr != nil {
		t.Fatalf("verification errored: %v", verifyErr)
	}
	if !ok {
		t.Fatalf("expected rational antiderivative for 1/t; got G=%v/%v", result.GNum, result.GDen)
	}
}

// TestIntegrateHyperexponential_MixedPolynomialAndFraction tests integration
// of (t² + 1)/t = t + 1/t
func TestIntegrateHyperexponential_MixedPolynomialAndFraction(t *testing.T) {
	fieldVar := "t"
	field := createTestHyperexpField(fieldVar)

	// fNum = t² + 1, fDen = t
	// This equals t + 1/t
	one := NewRationalOne()
	fNum := NewPolyOverFieldMonomial(fieldVar, one, 2).Add(NewPolyOverFieldConst(one)) // t² + 1
	fDen := NewPolyOverFieldMonomial(fieldVar, one, 1)                                 // t

	result, err := IntegrateHyperexponential(fNum, fDen, field, fieldVar)
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}

	// Polynomial part should be non-zero (comes from integrating t)
	if result.PolyPart.IsZero() {
		t.Errorf("Expected non-zero polynomial part for (t² + 1)/t, got zero")
	}

	t.Logf("PolyPart: %v", result.PolyPart)
	t.Logf("GNum: %v", result.GNum)
	t.Logf("GDen: %v", result.GDen)
	t.Logf("IsElementary: %v", result.IsElementary)
}

// TestCoupledIntegrateTerm_SubfieldLogs ensures coupled integration can pick up
// log parts from the subfield (e.g., ∫(1/x)*t dt where t = exp(x)).
func TestCoupledIntegrateTerm_SubfieldLogs(t *testing.T) {
	field := NewDifferentialField("x")
	// Add t = exp(x)
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(xRat, "t"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}

	// c = 1/x, n = 1
	c := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), NewPolyVar("x"))

	res, err := CoupledIntegrateTerm(c, 1, field, "t", 5)
	if err != nil {
		t.Fatalf("CoupledIntegrateTerm errored: %v", err)
	}
	if res == nil {
		t.Fatalf("expected coupled result, got nil")
	}
	if res.IsElementary {
		t.Fatalf("expected non-elementary coupled result, got %+v", res)
	}
	if len(res.ExpLogParts) == 0 {
		t.Fatalf("expected exp-log parts from subfield integral, got none")
	}
}

func TestCoupledIntegrateTerm_SubfieldLogsNegativePowerNonElementary(t *testing.T) {
	field := NewDifferentialField("x")
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(xRat, "t"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}

	c := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), NewPolyVar("x"))

	res, err := CoupledIntegrateTerm(c, -1, field, "t", 5)
	if err != nil {
		t.Fatalf("CoupledIntegrateTerm errored: %v", err)
	}
	if res == nil {
		t.Fatalf("expected coupled result, got nil")
	}
	if res.IsElementary {
		t.Fatalf("expected non-elementary coupled result for negative exp power obstruction, got %+v", res)
	}
	if len(res.ExpLogParts) == 0 {
		t.Fatalf("expected exp-log obstruction for negative exp power, got none")
	}
}

// TestIntegrateHyperexponential_RationalCoeff ensures rational coefficients are handled by RischDEGeneral.
// Integrand: (1/x - 1/x^2) * e^x should integrate to e^x / x.
func TestIntegrateHyperexponential_RationalCoeff(t *testing.T) {
	field := NewDifferentialField("x")
	xVar := NewPolyVar("x")
	xRat := NewRationalFunc(xVar, polyOne)
	if err := field.AddExpExtension(xRat, "t"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}

	invX := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), xVar)
	x2 := xVar.Mul(xVar)
	invX2 := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x2)
	coeff := invX.Sub(invX2) // 1/x - 1/x^2

	fNum := NewPolyOverFieldMonomial("t", coeff, 1)    // (1/x - 1/x^2) * t
	fDen := NewPolyOverFieldConst(NewRationalOne())    // 1
	expected := NewPolyOverFieldMonomial("t", invX, 1) // t/x
	expectedRat, err := polyOverFieldFracToRationalFuncMultivariate(expected, NewPolyOverFieldConst(rationalOne))
	if err != nil {
		t.Fatalf("failed converting expected antiderivative: %v", err)
	}

	result, err := IntegrateHyperexponential(fNum, fDen, field, "t")
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}
	if result == nil || !result.IsElementary {
		t.Fatalf("expected elementary result, got %+v", result)
	}
	t.Logf("PolyPart=%v, GNum=%v, GDen=%v, LogParts=%v, ExpLogParts=%v", result.PolyPart, result.GNum, result.GDen, result.LogParts, result.ExpLogParts)

	verified, err := VerifyHyperexponentialIntegral(result, fNum, fDen, field.DerivOp)
	if err != nil {
		t.Fatalf("verification errored: %v", err)
	}
	if !verified {
		t.Fatalf("D(result) did not match integrand")
	}

	gotRF, err := polyOverFieldFracToRationalFuncMultivariate(result.GNum, result.GDen)
	if err != nil {
		t.Fatalf("failed converting rational part: %v", err)
	}
	if result.PolyPart != nil && !result.PolyPart.IsZero() {
		polyRF, err := PolyOverFieldToRationalFuncMultivariate(result.PolyPart)
		if err != nil {
			t.Fatalf("failed converting polynomial part: %v", err)
		}
		gotRF = gotRF.Add(polyRF).Simplify()
	}
	diffRF := gotRF.Sub(expectedRat).Simplify()
	if !diffRF.IsZero() {
		t.Fatalf("expected antiderivative %v, got %v (diff=%v)", expectedRat, gotRF, diffRF)
	}
}

// TestIntegrateHyperexponential_SpecialPoleResidualConsistency ensures that after
// special-pole extraction, residual correction is computed from the reduced
// remainder (not the original h denominator), avoiding double counting.
func TestIntegrateHyperexponential_SpecialPoleResidualConsistency(t *testing.T) {
	fieldVar := "t"
	field := createTestHyperexpField(fieldVar)
	one := NewPolyOverFieldConst(rationalOne)

	// f = 1/(t*(t-1)) has a special factor t in gcd(den, Dden) for D(t)=t.
	// The remaining factor (t-1) yields plain logarithmic residue terms.
	tPoly := NewPolyOverFieldVar(fieldVar)
	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := tPoly.Mul(tPoly.Sub(one))

	called := false
	var gotHNum, gotHDen *PolyOverField
	residualHook := func(hNum, hDen, dg2Num, dg2Den *PolyOverField) (*PolyOverField, *PolyOverField) {
		called = true
		gotHNum = hNum
		gotHDen = hDen
		return hyperexpResidualAfterLogs(hNum, hDen, dg2Num, dg2Den)
	}

	result, err := integrateHyperexponentialWithResidualAfterLogs(fNum, fDen, field, fieldVar, residualHook)
	if err != nil {
		t.Fatalf("IntegrateHyperexponential failed: %v", err)
	}
	if result == nil || result.LogParts == nil {
		t.Fatalf("expected non-nil result with residue processing, got %+v", result)
	}
	if !called {
		t.Fatalf("expected residual recomputation hook to be called")
	}
	if gotHNum == nil || gotHNum.IsZero() {
		t.Fatalf("expected non-zero residue numerator passed to residual recomputation")
	}
	if gotHDen == nil {
		t.Fatalf("expected residue denominator to be captured")
	}
	wantResidueDen := tPoly.Sub(one) // regularDen after removing special factor t
	if !gotHDen.Sub(wantResidueDen).IsZero() {
		t.Fatalf("expected residual denominator %v, got %v", wantResidueDen, gotHDen)
	}
	if gotHDen.Sub(fDen).IsZero() {
		t.Fatalf("residual denominator incorrectly used original h denominator %v", fDen)
	}
}
