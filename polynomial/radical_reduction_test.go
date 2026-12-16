package polynomial

import (
	"math/big"
	"testing"
)

func TestTiOperator_Quadratic(t *testing.T) {
	// Test Ti projection for y² = 1 - x²
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// f = 1 - x²
	f := NewRationalFunc(
		NewPolyConst(big.NewRat(1, 1)).Sub(x.Mul(x)),
		polyOne,
	)

	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: f,
	}

	// Test: α = 3 + 2y, T0(α) = 3, T1(α) = 2
	three := NewPolyConst(big.NewRat(3, 1))
	two := NewPolyConst(big.NewRat(2, 1))
	alpha := NewRationalFunc(three.Add(two.Mul(y)), polyOne)

	t0, err := TiOperator(alpha, 0, ext)
	if err != nil {
		t.Fatalf("TiOperator(α, 0) failed: %v", err)
	}

	t1, err := TiOperator(alpha, 1, ext)
	if err != nil {
		t.Fatalf("TiOperator(α, 1) failed: %v", err)
	}

	// Check T0 = 3
	if t0.Num.Const == nil || t0.Num.Const.Cmp(big.NewRat(3, 1)) != 0 {
		t.Errorf("Expected T0(α) = 3, got %v", t0)
	}

	// Check T1 = 2
	if t1.Num.Const == nil || t1.Num.Const.Cmp(big.NewRat(2, 1)) != 0 {
		t.Errorf("Expected T1(α) = 2, got %v", t1)
	}
}

func TestReduceRadicalPower(t *testing.T) {
	// Test power reduction for y³ = f
	f := NewRationalFunc(NewPolyVar("x"), polyOne)

	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: f,
	}

	tests := []struct {
		power    int
		expected [3]bool // Which coefficients are nonzero
	}{
		{0, [3]bool{true, false, false}}, // y^0 = 1
		{1, [3]bool{false, true, false}}, // y^1 = y
		{2, [3]bool{false, false, true}}, // y^2 = y²
		{3, [3]bool{true, false, false}}, // y^3 = f (in position 0)
	}

	for _, tc := range tests {
		coeffs, err := ReduceRadicalPower(tc.power, ext)
		if err != nil {
			t.Fatalf("ReduceRadicalPower(%d) failed: %v", tc.power, err)
		}

		for i := 0; i < 3; i++ {
			isNonzero := coeffs[i] != nil && !coeffs[i].IsZero()
			if isNonzero != tc.expected[i] {
				t.Errorf("ReduceRadicalPower(%d)[%d]: expected nonzero=%v, got %v",
					tc.power, i, tc.expected[i], isNonzero)
			}
		}
	}
}

func TestReduceRadicalPower_NegativeCubicPowers(t *testing.T) {
	x := NewPolyVar("x")
	f := NewRationalFunc(x, polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: f,
	}

	cases := []struct {
		power       int
		expectIndex int
		expectCoeff *RationalFunc
	}{
		{-1, 2, NewRationalFunc(polyOne, x)},        // y^-1 = y^2 / x
		{-2, 1, NewRationalFunc(polyOne, x)},        // y^-2 = y / x
		{-3, 0, NewRationalFunc(polyOne, x)},        // y^-3 = 1 / x
		{-4, 2, NewRationalFunc(polyOne, x.Mul(x))}, // y^-4 = y^2 / x^2
	}

	for _, tc := range cases {
		coeffs, err := ReduceRadicalPower(tc.power, ext)
		if err != nil {
			t.Fatalf("ReduceRadicalPower(%d) failed: %v", tc.power, err)
		}
		if len(coeffs) != 3 {
			t.Fatalf("ReduceRadicalPower(%d) returned %d coefficients, want 3", tc.power, len(coeffs))
		}
		for i, c := range coeffs {
			wantZero := i != tc.expectIndex
			gotZero := c == nil || c.IsZero()
			if wantZero != gotZero {
				t.Fatalf("ReduceRadicalPower(%d)[%d] zero-mismatch: wantZero=%v got=%v", tc.power, i, wantZero, c)
			}
		}
		got := coeffs[tc.expectIndex]
		if got == nil || got.Sub(tc.expectCoeff).Simplify().IsZero() == false {
			t.Fatalf("ReduceRadicalPower(%d) coeff[%d]=%v, want %v", tc.power, tc.expectIndex, got, tc.expectCoeff)
		}
	}
}

func TestNormalizeRadicalElement_Quadratic(t *testing.T) {
	// Test normalization for y² = x
	f := NewRationalFunc(NewPolyVar("x"), polyOne)

	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: f,
	}

	// Element that's already normalized: (1 + y) / 2
	y := NewPolyVar("y")
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))
	alpha := NewRationalFunc(one.Add(y), two)

	norm, err := NormalizeRadicalElement(alpha, ext)
	if err != nil {
		t.Fatalf("NormalizeRadicalElement failed: %v", err)
	}

	if norm == nil || norm.IsZero() {
		t.Error("Expected non-zero normalized element")
	}
}

func TestExtractRadicalCoeffs(t *testing.T) {
	// Test coefficient extraction for y² = f
	// Use polynomial where y is the main variable: 1 + 2*y (coefficient 1 for y^0, 2 for y^1)
	y := NewPolyVar("y")

	// p = 2 + 3*y (constructed as polynomial in y)
	two := NewPolyConst(big.NewRat(2, 1))
	three := NewPolyConst(big.NewRat(3, 1))
	p := two.Add(three.Mul(y)) // This creates 2 + 3*y with y as main variable

	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	coeffs := extractRadicalCoeffs(p, ext)

	// coeffs[0] should be 2, coeffs[1] should be 3
	if coeffs[0] == nil || coeffs[0].IsZero() {
		t.Error("Expected coeffs[0] to be non-zero (constant term)")
	}

	if coeffs[1] == nil || coeffs[1].IsZero() {
		t.Errorf("Expected coeffs[1] to be non-zero (y coefficient)")
	} else if coeffs[1].Num.Const != nil && coeffs[1].Num.Const.Cmp(big.NewRat(3, 1)) == 0 {
		// Correct!
	} else {
		t.Logf("coeffs[1] = %v (may be correct but different form)", coeffs[1])
	}
}

func TestTiOperator_CubicWithRadicalDenominator(t *testing.T) {
	// Extension y^3 = x.
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}

	// α = (1+y)/(1-y).
	one := NewPolyConst(big.NewRat(1, 1))
	y := NewPolyVar("y")
	alpha := NewRationalFunc(one.Add(y), one.Sub(y))

	t0, err := TiOperator(alpha, 0, ext)
	if err != nil {
		t.Fatalf("TiOperator cubic T0 failed: %v", err)
	}
	t1, err := TiOperator(alpha, 1, ext)
	if err != nil {
		t.Fatalf("TiOperator cubic T1 failed: %v", err)
	}
	t2, err := TiOperator(alpha, 2, ext)
	if err != nil {
		t.Fatalf("TiOperator cubic T2 failed: %v", err)
	}

	// (1+y)/(1-y) = ((1+x)+2y+2y^2)/(1-x) in Q(x,y)/(y^3-x).
	x := NewPolyVar("x")
	den := NewRationalFunc(one.Sub(x), polyOne)
	want0 := NewRationalFunc(one.Add(x), polyOne).Div(den)
	want1 := NewRationalConst(big.NewRat(2, 1)).Div(den)
	want2 := NewRationalConst(big.NewRat(2, 1)).Div(den)

	if !t0.Sub(want0).Simplify().IsZero() {
		t.Fatalf("T0 mismatch: got %v want %v", t0, want0)
	}
	if !t1.Sub(want1).Simplify().IsZero() {
		t.Fatalf("T1 mismatch: got %v want %v", t1, want1)
	}
	if !t2.Sub(want2).Simplify().IsZero() {
		t.Fatalf("T2 mismatch: got %v want %v", t2, want2)
	}
}

func TestNormalizeRadicalElement_CubicClearsRadicalDenominator(t *testing.T) {
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}

	// α = (1+y)/(1-y): denominator depends on y before normalization.
	one := NewPolyConst(big.NewRat(1, 1))
	y := NewPolyVar("y")
	alpha := NewRationalFunc(one.Add(y), one.Sub(y))
	if !polyMVContainsVar(alpha.Den, "y") {
		t.Fatalf("test setup error: expected original denominator to depend on y")
	}

	norm, err := NormalizeRadicalElement(alpha, ext)
	if err != nil {
		t.Fatalf("NormalizeRadicalElement cubic failed: %v", err)
	}
	if norm == nil || norm.IsZero() {
		t.Fatalf("expected non-zero normalized element")
	}
	if polyMVContainsVar(norm.Den, "y") {
		t.Fatalf("expected normalized denominator to be in base field, got denominator %v", norm.Den)
	}
}

func TestRadicalCase2Reduce_CubicZeroIntegrand(t *testing.T) {
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(NewRationalFuncFromInt(3).Mul(NewRationalFunc(NewPolyVar("y"), polyOne).Mul(NewRationalFunc(NewPolyVar("y"), polyOne)))),
		},
	}

	alg, rem, err := RadicalCase2Reduce(rationalZero, rationalOne, 2, ext, D)
	if err != nil {
		t.Fatalf("RadicalCase2Reduce cubic zero integrand failed: %v", err)
	}
	if alg == nil || !alg.IsZero() {
		t.Fatalf("expected zero algebraic part, got %v", alg)
	}
	if rem == nil || !rem.IsZero() {
		t.Fatalf("expected zero remainder, got %v", rem)
	}
}

func TestRadicalCase2Reduce_CubicConstructiveRecurrence(t *testing.T) {
	// y^3 = x, integrand 1/(x^2*y) is of Case 2 form C/(W^k y) with
	// C=1, W=x, k=2 and W|f.
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(
				NewRationalFuncFromInt(3).Mul(
					NewRationalFunc(NewPolyVar("y"), polyOne).
						Mul(NewRationalFunc(NewPolyVar("y"), polyOne)),
				),
			),
		},
	}

	C := rationalOne
	W := NewRationalFunc(NewPolyVar("x"), polyOne)
	k := 2

	alg, rem, err := RadicalCase2Reduce(C, W, k, ext, D)
	if err != nil {
		t.Fatalf("RadicalCase2Reduce cubic constructive recurrence failed: %v", err)
	}
	if alg == nil || rem == nil {
		t.Fatalf("expected non-nil outputs, got alg=%v rem=%v", alg, rem)
	}

	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	integrand := C.Div(W.Mul(W)).Div(y).Simplify()
	reduced := D.DerivRationalFunc(alg).Add(rem.Div(y)).Sub(integrand).Simplify()

	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	numPOF, err := polyMVToPolyOverFieldByVar(reduced.Num, "y")
	if err != nil {
		t.Fatalf("failed to convert residual numerator to polynomial over y: %v", err)
	}
	_, remPoly, err := PolyDivide(normalizePolyOverFieldInput(numPOF), normalizePolyOverFieldInput(minPoly))
	if err != nil {
		t.Fatalf("failed polynomial reduction by minimal polynomial: %v", err)
	}
	if !normalizePolyOverFieldInput(remPoly).IsZero() {
		t.Fatalf("constructive recurrence identity failed, residual=%v", reduced)
	}
}

func TestRadicalCase2Reduce_QuadraticConstructiveRecurrence(t *testing.T) {
	// y^2 = x, integrand 1/(x^2*y) is Case 2 with C=1, W=x, k=2 and W|f.
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(
				NewRationalFuncFromInt(2).Mul(NewRationalFunc(NewPolyVar("y"), polyOne)),
			),
		},
	}

	C := rationalOne
	W := NewRationalFunc(NewPolyVar("x"), polyOne)
	k := 2

	alg, rem, err := RadicalCase2Reduce(C, W, k, ext, D)
	if err != nil {
		t.Fatalf("RadicalCase2Reduce quadratic constructive recurrence failed: %v", err)
	}
	if alg == nil || rem == nil {
		t.Fatalf("expected non-nil outputs, got alg=%v rem=%v", alg, rem)
	}

	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	integrand := C.Div(W.Mul(W)).Div(y).Simplify()
	reduced := D.DerivRationalFunc(alg).Add(rem.Div(y)).Sub(integrand).Simplify()

	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	numPOF, err := polyMVToPolyOverFieldByVar(reduced.Num, "y")
	if err != nil {
		t.Fatalf("failed to convert residual numerator to polynomial over y: %v", err)
	}
	_, remPoly, err := PolyDivide(normalizePolyOverFieldInput(numPOF), normalizePolyOverFieldInput(minPoly))
	if err != nil {
		t.Fatalf("failed polynomial reduction by minimal polynomial: %v", err)
	}
	if !normalizePolyOverFieldInput(remPoly).IsZero() {
		t.Fatalf("constructive recurrence identity failed, residual=%v", reduced)
	}
}

func TestIntegrateSimpleRadical_DoesNotSilentlyDropNonIntegrableBaseComponent(t *testing.T) {
	// Extension y^2 = x, but integrand is purely in base field:
	//   a = 1/(x^2+1)
	// Base antiderivative is arctan(x), not rational; any "rational-only" base integration
	// failure must not be silently dropped while returning Elementary=true.
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(
				NewRationalFuncFromInt(2).Mul(NewRationalFunc(NewPolyVar("y"), polyOne)),
			),
		},
	}
	x := NewPolyVar("x")
	integrand := NewRationalFunc(polyOne, x.Mul(x).Add(polyOne))

	res, err := IntegrateSimpleRadical(integrand, D, ext, "x")
	if err != nil {
		// Accept explicit failure; the bug is silent successful return with dropped terms.
		return
	}
	if res == nil {
		t.Fatalf("IntegrateSimpleRadical returned nil result")
	}
	if res.Elementary {
		t.Fatalf("expected non-elementary result (or explicit failure), got Elementary=true with Integral=%v LogParts=%d", res.Integral, len(res.LogParts))
	}
}

func TestRadicalCase3Reduce_GeneralDegreeCanReturnAlgebraicPart(t *testing.T) {
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(
				NewRationalFuncFromInt(3).Mul(
					NewRationalFunc(NewPolyVar("y"), polyOne).Mul(NewRationalFunc(NewPolyVar("y"), polyOne)),
				),
			),
		},
	}

	res, err := RadicalCase3Reduce(rationalOne, ext, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res == nil || res.AlgebraicPart == nil || res.AlgebraicPart.IsZero() {
		t.Fatalf("expected nonzero algebraic part, got %+v", res)
	}
	target := rationalOne.Div(NewRationalFunc(NewPolyVar("y"), polyOne)).Simplify()
	got := derivRational(res.AlgebraicPart, D, ext).Simplify()
	// Compare in the field, i.e. modulo y^3 = x: the Trager App. A.2.3 solution B*f/y = (3/2)*x/y
	// differentiates to (3*y^3 - x)/(2*y^4), which IS 1/y there, but a bare Simplify cannot see it.
	diff, err := reduceGeneratorInRationalFuncGeneral(got.Sub(target), "y", 3, ext.Radicand)
	if err != nil {
		t.Fatalf("reduction modulo y^3 = x: %v", err)
	}
	if !diff.Simplify().IsZero() {
		t.Fatalf("expected D(algPart)=%v, got %v", target, got)
	}
}

func TestRadicalCase3Reduce_ZeroInputReturnsNoLogs(t *testing.T) {
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(
				NewRationalFuncFromInt(2).Mul(NewRationalFunc(NewPolyVar("y"), polyOne)),
			),
		},
	}

	res, err := RadicalCase3Reduce(rationalZero, ext, D)
	if err != nil {
		t.Fatalf("unexpected error on zero input: %v", err)
	}
	if res == nil {
		t.Fatalf("expected non-nil result for zero input")
	}
	if len(res.LogParts) != 0 {
		t.Fatalf("expected no log parts for zero input, got %d", len(res.LogParts))
	}
	if res.AlgebraicPart == nil || !res.AlgebraicPart.IsZero() {
		t.Fatalf("expected zero algebraic part for zero input, got %v", res.AlgebraicPart)
	}
}

func TestRadicalCase3Reduce_AlgebraicPartViaA23Equation(t *testing.T) {
	// y^2 = x^2 + 1, C = D(f) = 2x.
	// Since D(2y) = D(f)/y = 2x/y, Case 3 should produce an algebraic antiderivative.
	ext := &RadicalExtension{
		Var:    "y",
		Degree: 2,
		Radicand: NewRationalFunc(
			NewPolyVar("x").Mul(NewPolyVar("x")).Add(polyOne),
			polyOne,
		),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFunc(NewPolyVar("x"), NewPolyVar("y")),
		},
	}

	C := NewRationalFunc(
		NewPolyVar("x").Mul(NewPolyConst(big.NewRat(2, 1))),
		polyOne,
	)
	res, err := RadicalCase3Reduce(C, ext, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res == nil || res.AlgebraicPart == nil || res.AlgebraicPart.IsZero() {
		t.Fatalf("expected nonzero algebraic part, got %+v", res)
	}
	if len(res.LogParts) != 0 {
		t.Fatalf("expected no log parts for pure algebraic case, got %d", len(res.LogParts))
	}

	target := C.Div(NewRationalFunc(NewPolyVar("y"), polyOne)).Simplify()
	got := derivRational(res.AlgebraicPart, D, ext).Simplify()
	diff := reducePolyByQuadratic(got.Sub(target), "y", ext.Radicand).Simplify()
	if !diff.IsZero() && !IsZeroConstant(diff) {
		t.Fatalf("algebraic part derivative mismatch: got %v, expected %v, diff=%v", got, target, diff)
	}
}

func TestIntegrateSimpleRadical_CubicNonCase3ComponentUsesGeneralFallback(t *testing.T) {
	// y^3 = x, integrand = y (i=1 component). This is NOT Case 3 (which only applies to i=n-1=2).
	// A valid antiderivative is (3/4) * x * y since:
	//   D((3/4)xy) = (3/4)(y + x*y') = (3/4)(y + x/(3y^2)) = y.
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   3,
		Radicand: NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(
				NewRationalFuncFromInt(3).Mul(
					NewRationalFunc(NewPolyVar("y"), polyOne).
						Mul(NewRationalFunc(NewPolyVar("y"), polyOne)),
				),
			),
		},
	}

	integrand := NewRationalFunc(NewPolyVar("y"), polyOne)
	res, err := IntegrateSimpleRadical(integrand, D, ext, "x")
	if err != nil {
		t.Fatalf("IntegrateSimpleRadical(y) failed: %v", err)
	}
	if res == nil || !res.Elementary {
		t.Fatalf("expected elementary result for y^3=x integrand y, got %+v", res)
	}
	if res.Integral == nil || res.Integral.IsZero() {
		t.Fatalf("expected nonzero algebraic integral, got %+v", res)
	}
	got := derivRational(res.Integral, D, ext).Simplify()
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	diffRF := got.Sub(integrand).Simplify()
	reducedDiff, err := reduceRationalFuncModuloAlgebraic(diffRF, minPoly, "y", false, nil)
	if err != nil {
		t.Fatalf("failed reducing derivative residual modulo y^3-x: %v", err)
	}
	if !reducedDiff.Simplify().IsZero() {
		t.Fatalf("derivative check failed in k(y)/(y^3-x): residual=%v (raw %v)", reducedDiff, diffRF)
	}
}

func TestRadicalCase3Reduce_NonQuadraticResidualUsesGeneralFallback(t *testing.T) {
	prev := algebraicIntegrator
	defer RegisterAlgebraicIntegrator(prev)

	called := 0
	RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		called++
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldConst(NewRationalConst(big.NewRat(7, 1))),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    true,
		}, nil
	})

	// y^3 = x^2 + 1, C = 1. The direct A.2.3 polynomial RDE has no polynomial
	// solution here, so Case-3 should fall back to the general radical path.
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	ext := &RadicalExtension{
		Var:    "y",
		Degree: 3,
		Radicand: NewRationalFunc(
			x.Mul(x).Add(polyOne),
			polyOne,
		),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalConst(big.NewRat(2, 1)).
				Mul(NewRationalFunc(x, polyOne)).
				Div(NewRationalConst(big.NewRat(3, 1)).Mul(NewRationalFunc(y.Mul(y), polyOne))),
		},
	}

	res, err := RadicalCase3Reduce(rationalOne, ext, D)
	if err != nil {
		t.Fatalf("RadicalCase3Reduce failed: %v", err)
	}
	if called == 0 {
		t.Fatalf("expected general fallback to invoke registered algebraic integrator")
	}
	if res == nil || res.AlgebraicPart == nil {
		t.Fatalf("expected non-nil fallback result, got %+v", res)
	}
	expected := NewRationalConst(big.NewRat(7, 1))
	if !res.AlgebraicPart.Sub(expected).Simplify().IsZero() {
		t.Fatalf("unexpected fallback algebraic part: got %v want %v", res.AlgebraicPart, expected)
	}
}

func TestQuadraticCase3MaxQBoundHelpers(t *testing.T) {
	maxQ, err := quadraticCase3MaxQ(3)
	if err != nil {
		t.Fatalf("quadraticCase3MaxQ(3) failed: %v", err)
	}
	if maxQ != 24 {
		t.Fatalf("expected maxQ=24 for degF=3, got %d", maxQ)
	}

	if _, ok := safeAddInt(10, 20); !ok {
		t.Fatalf("safeAddInt should succeed for small values")
	}

	maxInt := int(^uint(0) >> 1)
	if _, ok := safeAddInt(maxInt, 1); ok {
		t.Fatalf("expected overflow detection in safeAddInt(maxInt,1)")
	}

	limit := (maxInt - 24) / 2
	if _, err := quadraticCase3MaxQ(limit + 1); err == nil {
		t.Fatalf("expected overflow error for degF=%d", limit+1)
	}
}
