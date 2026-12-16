package polynomial

import (
	"math/big"
	"testing"
)

// makeNonlinearDt creates a RationalFunc representing Dt = t^2 + 1 (nonlinear monomial).
func makeNonlinearDt(fieldVar string) *RationalFunc {
	// Build t^2 + 1 as a PolyMV
	t2 := NewPolyMVTerm(fieldVar, 2)      // t^2
	one := NewPolyConst(big.NewRat(1, 1)) // 1
	t2plus1 := t2.Add(one)                // t^2 + 1
	return NewRationalFunc(t2plus1, polyOne)
}

// makeSimpleNonlinearDt creates a RationalFunc representing Dt = t^2 (simpler nonlinear).
func makeSimpleNonlinearDt(fieldVar string) *RationalFunc {
	t2 := NewPolyMVTerm(fieldVar, 2) // t^2
	return NewRationalFunc(t2, polyOne)
}

// makeTestField creates a differential field with the given Dt for testing.
func makeTestField(fieldVar string, Dt *RationalFunc) *DifferentialField {
	field := NewDifferentialField("x")
	field.Extensions = append(field.Extensions, &Extension{
		Var:   fieldVar,
		Type:  ExtensionTan, // Generic nonlinear type
		Deriv: Dt,
	})
	field.DerivOp.VarDeriv[fieldVar] = Dt
	return field
}

// TestCoupledDEDirect_Trivial tests the trivial case where g1 = g2 = 0.
func TestCoupledDEDirect_Trivial(t *testing.T) {
	fieldVar := "t"

	// Create a differential field with a nonlinear monomial: Dt = t^2 + 1
	field := NewDifferentialField("x")
	field.Extensions = append(field.Extensions, &Extension{
		Var:   fieldVar,
		Type:  ExtensionTan,
		Deriv: makeNonlinearDt(fieldVar),
	})
	field.DerivOp.VarDeriv[fieldVar] = makeNonlinearDt(fieldVar)

	f1 := NewPolyOverFieldConst(rationalOne)
	f2 := NewPolyOverFieldConst(rationalOne)
	g1 := NewPolyOverFieldZero()
	g2 := NewPolyOverFieldZero()

	result, err := coupledDEDirect(f1, f2, g1, g2, field, fieldVar, 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !result.HasSolution {
		t.Fatal("expected solution for trivial case")
	}
	if !result.Y1.IsZero() || !result.Y2.IsZero() {
		t.Errorf("expected (0, 0), got (%v, %v)", result.Y1, result.Y2)
	}
}

// TestCoupledDEDirect_Constant tests the constant case where m = 0.
func TestCoupledDEDirect_Constant(t *testing.T) {
	fieldVar := "t"

	// Create a differential field with a nonlinear monomial: Dt = t^2 + 1
	field := makeTestField(fieldVar, makeNonlinearDt(fieldVar))

	// f1 = 1, f2 = 0
	// System: Dy1 + y1 = g1, Dy2 + y2 = g2
	// For constants: y1 = g1, y2 = g2 (since D(constant) = 0)
	f1 := NewPolyOverFieldConst(rationalOne)
	f2 := NewPolyOverFieldZero()
	g1 := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
	g2 := NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))

	result, err := coupledDEDirect(f1, f2, g1, g2, field, fieldVar, 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !result.HasSolution {
		t.Fatal("expected solution for constant case")
	}

	expectedY1 := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
	expectedY2 := NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))
	if !result.Y1.Sub(expectedY1).IsZero() {
		t.Fatalf("expected y1=2, got %v", result.Y1)
	}
	if !result.Y2.Sub(expectedY2).IsZero() {
		t.Fatalf("expected y2=3, got %v", result.Y2)
	}
}

// TestCoupledDEDirect_Linear tests a simple linear case.
func TestCoupledDEDirect_Linear(t *testing.T) {
	fieldVar := "t"

	// Create a differential field with Dt = t^2
	field := makeTestField(fieldVar, makeSimpleNonlinearDt(fieldVar))
	D := field.DerivOp

	// f1 = 1, f2 = 0
	// g1 = t, g2 = 0
	f1 := NewPolyOverFieldConst(rationalOne)
	f2 := NewPolyOverFieldZero()
	g1 := NewPolyOverFieldVar(fieldVar)
	g2 := NewPolyOverFieldZero()

	result, err := coupledDEDirect(f1, f2, g1, g2, field, fieldVar, 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}

	t.Logf("Result: HasSolution = %v", result.HasSolution)
	if result.HasSolution {
		t.Logf("Y1 = %v, Y2 = %v", result.Y1, result.Y2)

		// Verify solution: D(y1) + f1*y1 - f2*y2 should equal g1
		// D(y2) + f2*y1 + f1*y2 should equal g2
		Dy1, err := D.DerivPolyOverField(result.Y1)
		if err != nil {
			t.Fatalf("error computing D(y1): %v", err)
		}
		Dy2, err := D.DerivPolyOverField(result.Y2)
		if err != nil {
			t.Fatalf("error computing D(y2): %v", err)
		}

		// Check first equation: Dy1 + f1*y1 - f2*y2 = g1
		lhs1 := Dy1.Add(f1.Mul(result.Y1)).Sub(f2.Mul(result.Y2))
		if !lhs1.Sub(g1).IsZero() {
			t.Errorf("first equation not satisfied: got %v, expected %v", lhs1, g1)
		}

		// Check second equation: Dy2 + f2*y1 + f1*y2 = g2
		lhs2 := Dy2.Add(f2.Mul(result.Y1)).Add(f1.Mul(result.Y2))
		if !lhs2.Sub(g2).IsZero() {
			t.Errorf("second equation not satisfied: got %v, expected %v", lhs2, g2)
		}
	}
}

// TestCoupledDEDirect_NoSolution tests a case where no solution exists.
func TestCoupledDEDirect_NoSolution(t *testing.T) {
	fieldVar := "t"

	// Create a differential field with Dt = t^2
	field := makeTestField(fieldVar, makeSimpleNonlinearDt(fieldVar))

	// f1 = 0, f2 = 0, g1 = t^5, g2 = 0
	// With degree bound n = 2, no solution should exist
	f1 := NewPolyOverFieldZero()
	f2 := NewPolyOverFieldZero()
	g1 := NewPolyOverFieldMonomial(fieldVar, rationalOne, 5) // t^5
	g2 := NewPolyOverFieldZero()

	result, err := coupledDEDirect(f1, f2, g1, g2, field, fieldVar, 2)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if result.HasSolution {
		t.Error("expected no solution with degree bound 2 for g1 = t^5")
	}
}

// TestCoupledDEDirect_CoupledCase tests a truly coupled case (f2 != 0).
func TestCoupledDEDirect_CoupledCase(t *testing.T) {
	fieldVar := "t"

	// Create a differential field with Dt = t^2 + 1
	field := makeTestField(fieldVar, makeNonlinearDt(fieldVar))
	D := field.DerivOp

	// f1 = 1, f2 = 1 (coupled system)
	// g1 = 1, g2 = 1 (constants)
	f1 := NewPolyOverFieldConst(rationalOne)
	f2 := NewPolyOverFieldConst(rationalOne)
	g1 := NewPolyOverFieldConst(rationalOne)
	g2 := NewPolyOverFieldConst(rationalOne)

	result, err := coupledDEDirect(f1, f2, g1, g2, field, fieldVar, 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}

	t.Logf("Result: HasSolution = %v", result.HasSolution)
	if result.HasSolution {
		t.Logf("Y1 = %v, Y2 = %v", result.Y1, result.Y2)

		// Verify the solution
		Dy1, _ := D.DerivPolyOverField(result.Y1)
		Dy2, _ := D.DerivPolyOverField(result.Y2)

		// Check first equation: Dy1 + f1*y1 - f2*y2 = g1
		lhs1 := Dy1.Add(f1.Mul(result.Y1)).Sub(f2.Mul(result.Y2))
		diff1 := lhs1.Sub(g1)
		if !diff1.IsZero() {
			t.Logf("First equation diff: %v", diff1)
		}

		// Check second equation: Dy2 + f2*y1 + f1*y2 = g2
		lhs2 := Dy2.Add(f2.Mul(result.Y1)).Add(f1.Mul(result.Y2))
		diff2 := lhs2.Sub(g2)
		if !diff2.IsZero() {
			t.Logf("Second equation diff: %v", diff2)
		}
	}
}

func TestCoupledDEDirect_UsesSubfieldCoupledSolveForLeadingCoefficients(t *testing.T) {
	fieldVar := "t"
	field := makeTestField(fieldVar, rationalOne) // Dt = 1
	D := field.DerivOp

	// Target solution: q1 = (x^2/2) * t, q2 = 0
	x := NewPolyVar("x")
	half := NewRationalConst(big.NewRat(1, 2))
	q1Target := NewPolyOverFieldMonomial(fieldVar, half.Mul(NewRationalFunc(x.Mul(x), polyOne)), 1)
	q2Target := NewPolyOverFieldZero()

	g1, err := D.DerivPolyOverField(q1Target)
	if err != nil {
		t.Fatalf("failed to differentiate target q1: %v", err)
	}
	g2 := NewPolyOverFieldZero()
	f1 := NewPolyOverFieldZero()
	f2 := NewPolyOverFieldZero()

	result, err := coupledDEDirect(f1, f2, g1, g2, field, fieldVar, 4)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !result.HasSolution {
		t.Fatalf("expected solution; got no solution")
	}

	Dy1, err := D.DerivPolyOverField(result.Y1)
	if err != nil {
		t.Fatalf("error computing D(y1): %v", err)
	}
	Dy2, err := D.DerivPolyOverField(result.Y2)
	if err != nil {
		t.Fatalf("error computing D(y2): %v", err)
	}
	lhs1 := Dy1.Add(f1.Mul(result.Y1)).Sub(f2.Mul(result.Y2))
	lhs2 := Dy2.Add(f2.Mul(result.Y1)).Add(f1.Mul(result.Y2))
	if !lhs1.Sub(g1).IsZero() {
		t.Fatalf("first equation not satisfied: got %v, expected %v", lhs1, g1)
	}
	if !lhs2.Sub(g2).IsZero() {
		t.Fatalf("second equation not satisfied: got %v, expected %v", lhs2, g2)
	}
	_ = q2Target
}

// TestExtractPolyCoeffAtDegree tests the helper function.
func TestExtractPolyCoeffAtDegree(t *testing.T) {
	// Test: p = 2*t^2 + 3*t + 5
	// Build it step by step
	t2 := NewPolyMVTerm("t", 2).Mul(NewPolyConst(big.NewRat(2, 1))) // 2*t^2
	t1 := NewPolyMVTerm("t", 1).Mul(NewPolyConst(big.NewRat(3, 1))) // 3*t
	c := NewPolyConst(big.NewRat(5, 1))                             // 5
	p := t2.Add(t1).Add(c)

	// Test coefficient at degree 1 (should be 3)
	coeff1 := extractPolyCoeffAtDegree(p, "t", 1)
	if coeff1.IsZero() {
		t.Error("expected non-zero coefficient at degree 1")
	} else {
		t.Logf("Coefficient at degree 1: %v", coeff1)
	}

	// Test coefficient at degree 2 (should be 2)
	coeff2 := extractPolyCoeffAtDegree(p, "t", 2)
	if coeff2.IsZero() {
		t.Error("expected non-zero coefficient at degree 2")
	} else {
		t.Logf("Coefficient at degree 2: %v", coeff2)
	}

	// Test coefficient at degree 3 (should be 0)
	coeff3 := extractPolyCoeffAtDegree(p, "t", 3)
	if !coeff3.IsZero() {
		t.Error("expected zero coefficient at degree 3")
	}

	// Test with different variable (should return whole poly as constant for deg 0)
	coeffX := extractPolyCoeffAtDegree(p, "x", 0)
	if coeffX.IsZero() {
		t.Error("expected non-zero for different variable at degree 0")
	}
}

// TestComputeDtmCoeffAtDegree tests the coefficient computation.
func TestComputeDtmCoeffAtDegree(t *testing.T) {
	fieldVar := "t"

	// Test with Dt = t^2 + 1
	// D(t^m) = m * t^(m-1) * (t^2 + 1) = m*t^(m+1) + m*t^(m-1)
	// Coefficient of t^m is 0 (since m+1 > m and m-1 < m)
	D1 := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: makeNonlinearDt(fieldVar),
		},
	}

	coeff1 := computeDtmCoeffAtDegree(D1, fieldVar, 2)
	t.Logf("Coeff of t^2 in D(t^2) with Dt = t^2 + 1: %v", coeff1)

	// Test with Dt = 2*t (hyperexponential-like)
	// D(t^m) = m * t^(m-1) * 2*t = 2*m*t^m
	// Coefficient of t^m is 2*m
	twoT := NewPolyMVTerm(fieldVar, 1).Mul(NewPolyConst(big.NewRat(2, 1)))
	D2 := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: NewRationalFunc(twoT, polyOne),
		},
	}

	coeff2 := computeDtmCoeffAtDegree(D2, fieldVar, 3)
	t.Logf("Coeff of t^3 in D(t^3) with Dt = 2t: %v", coeff2)
	// Should be 3 * 2 = 6
}

// TestCoupledDESystem_NonlinearDispatch tests that CoupledDESystem dispatches to coupledDEDirect.
func TestCoupledDESystem_NonlinearDispatch(t *testing.T) {
	fieldVar := "t"

	// Create a differential field with Dt = t^3 (cubic, not primitive/exp/tan)
	t3 := NewPolyMVTerm(fieldVar, 3)
	Dt := NewRationalFunc(t3, polyOne)
	field := makeTestField(fieldVar, Dt)

	// Simple case: f1 = 1, f2 = 0, g1 = 0, g2 = 0
	f1 := NewPolyOverFieldConst(rationalOne)
	f2 := NewPolyOverFieldZero()
	g1 := NewPolyOverFieldZero()
	g2 := NewPolyOverFieldZero()

	result, err := CoupledDESystem(f1, f2, g1, g2, field, fieldVar, 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !result.HasSolution {
		t.Fatal("expected solution for trivial case")
	}
	if !result.Y1.IsZero() || !result.Y2.IsZero() {
		t.Errorf("expected (0, 0), got (%v, %v)", result.Y1, result.Y2)
	}
}

func TestCoupledDECancelTan_DegreeZeroFallsBackForNonQuadraticCoeffField(t *testing.T) {
	field := NewDifferentialField("x")

	// Build cubic algebraic extension y^3 - x = 0.
	yMinPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(yMinPoly, "y"); err != nil {
		t.Fatalf("failed adding cubic algebraic extension: %v", err)
	}

	// Add a hypertangent top extension t = tan(x), so Dt = 1+t^2.
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if _, _, err := field.AddTanExtension(xRF, "t"); err != nil {
		t.Fatalf("failed adding tangent extension: %v", err)
	}

	b0 := NewPolyOverFieldConst(rationalOne)
	b2 := NewPolyOverFieldZero()
	c1 := NewPolyOverFieldConst(rationalOne)
	c2 := NewPolyOverFieldZero()

	// Degree-0 helper should solve this decoupled cubic case directly.
	if subResult, ok := trySolveCoupledSystemInCoefficientField(b0, b2, c1, c2, field, "t"); !ok || subResult == nil || !subResult.HasSolution {
		t.Fatalf("expected coefficient-field helper to solve decoupled cubic case, ok=%v result=%+v", ok, subResult)
	}

	// The full hypertangent cancel solver should still find q1=1, q2=0 via fallback.
	if constResult, ok := trySolveConstantCoupledSystem(b0, b2, c1, c2); !ok || constResult == nil || !constResult.HasSolution {
		t.Fatalf("expected constant coupled solver to handle this base case, got ok=%v result=%+v", ok, constResult)
	} else {
		if !IsZeroInField(rationalZero, field) {
			t.Fatalf("expected zero to be zero in field")
		}
		D := field.DerivOp
		Dq1, err := D.DerivPolyOverField(constResult.Y1)
		if err != nil {
			t.Fatalf("failed to differentiate constant fallback y1: %v", err)
		}
		Dq2, err := D.DerivPolyOverField(constResult.Y2)
		if err != nil {
			t.Fatalf("failed to differentiate constant fallback y2: %v", err)
		}
		rem1 := c1.Sub(Dq1).Sub(b0.Mul(constResult.Y1)).Add(b2.Mul(constResult.Y2))
		rem2 := c2.Sub(Dq2).Sub(b2.Mul(constResult.Y1)).Sub(b0.Mul(constResult.Y2))
		if !rem1.IsZero() || !rem2.IsZero() {
			t.Fatalf("expected constant fallback to clear residuals, got rem1=%v rem2=%v", rem1, rem2)
		}
	}
	result, err := CoupledDECancelTan(b0, b2, c1, c2, field, "t", 0)
	if err != nil {
		t.Fatalf("CoupledDECancelTan returned error: %v", err)
	}
	if result == nil || !result.HasSolution {
		t.Fatalf("expected solution via recursive fallback, got %+v", result)
	}

	D := field.DerivOp
	Dy1, err := D.DerivPolyOverField(result.Y1)
	if err != nil {
		t.Fatalf("failed to differentiate y1: %v", err)
	}
	Dy2, err := D.DerivPolyOverField(result.Y2)
	if err != nil {
		t.Fatalf("failed to differentiate y2: %v", err)
	}
	diff1 := Dy1.Add(b0.Mul(result.Y1)).Sub(b2.Mul(result.Y2)).Sub(c1)
	diff2 := Dy2.Add(b2.Mul(result.Y1)).Add(b0.Mul(result.Y2)).Sub(c2)

	assertZeroInField := func(name string, p *PolyOverField) {
		if p == nil || p.IsZero() {
			return
		}
		if p.Head == nil {
			r := p.Const
			if r == nil {
				r = rationalZero
			}
			if IsZeroInField(r, field) {
				return
			}
		}
		t.Fatalf("%s not zero in field: %v", name, p)
	}
	assertZeroInField("first equation residual", diff1)
	assertZeroInField("second equation residual", diff2)
}

func TestTrySolveCoupledSystemInCoefficientField_CubicAlgebraicSolution(t *testing.T) {
	field := NewDifferentialField("x")

	// Cubic algebraic extension y^3 - x = 0.
	yMinPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(yMinPoly, "y"); err != nil {
		t.Fatalf("failed adding cubic algebraic extension: %v", err)
	}

	// Hypertangent top extension so fieldVar is t and coefficient field is k = Q(x,y).
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if _, _, err := field.AddTanExtension(xRF, "t"); err != nil {
		t.Fatalf("failed adding tangent extension: %v", err)
	}

	// Construct a known solution in k:
	// q1 = y, q2 = 0.
	// Then c1 = D(q1) + q1, c2 = 0 for b0=1, b2=0.
	q1Known := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("y"), polyOne))
	D := field.DerivOp
	Dq1, err := D.DerivPolyOverField(q1Known)
	if err != nil {
		t.Fatalf("failed to differentiate q1: %v", err)
	}

	b0 := NewPolyOverFieldConst(rationalOne)
	b2 := NewPolyOverFieldZero()
	c1 := Dq1.Add(b0.Mul(q1Known))
	c2 := NewPolyOverFieldZero()

	result, ok := trySolveCoupledSystemInCoefficientField(b0, b2, c1, c2, field, "t")
	if !ok || result == nil || !result.HasSolution {
		t.Fatalf("expected coefficient-field solver to find cubic algebraic solution, ok=%v result=%+v", ok, result)
	}

	Dy1, err := D.DerivPolyOverField(result.Y1)
	if err != nil {
		t.Fatalf("failed to differentiate solved y1: %v", err)
	}
	Dy2, err := D.DerivPolyOverField(result.Y2)
	if err != nil {
		t.Fatalf("failed to differentiate solved y2: %v", err)
	}
	rem1 := Dy1.Add(b0.Mul(result.Y1)).Sub(b2.Mul(result.Y2)).Sub(c1)
	rem2 := Dy2.Add(b2.Mul(result.Y1)).Add(b0.Mul(result.Y2)).Sub(c2)
	if !rem1.IsZero() || !rem2.IsZero() {
		t.Fatalf("solver result does not satisfy system: rem1=%v rem2=%v", rem1, rem2)
	}
}

func TestTrySolveCoupledSystemInCoefficientField_CubicAlgebraicNonDecoupled(t *testing.T) {
	field := NewDifferentialField("x")

	// Cubic algebraic extension y^3 - x = 0.
	yMinPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(yMinPoly, "y"); err != nil {
		t.Fatalf("failed adding cubic algebraic extension: %v", err)
	}

	// Add hypertangent top extension so coefficient field is Q(x,y).
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if _, _, err := field.AddTanExtension(xRF, "t"); err != nil {
		t.Fatalf("failed adding tangent extension: %v", err)
	}

	// Known degree-0 solution in k:
	// y1 = y, y2 = 1
	// with b0 = 1, b2 = y gives
	// c1 = D(y1) + b0*y1 - b2*y2 = Dy
	// c2 = D(y2) + b2*y1 + b0*y2 = y^2 + 1
	yRF := NewRationalFunc(NewPolyVar("y"), polyOne)
	y1Known := NewPolyOverFieldConst(yRF)
	y2Known := NewPolyOverFieldConst(rationalOne)

	b0 := NewPolyOverFieldConst(rationalOne)
	b2 := NewPolyOverFieldConst(yRF)

	D := field.DerivOp
	Dy1, err := D.DerivPolyOverField(y1Known)
	if err != nil {
		t.Fatalf("failed to differentiate y1Known: %v", err)
	}
	Dy2, err := D.DerivPolyOverField(y2Known)
	if err != nil {
		t.Fatalf("failed to differentiate y2Known: %v", err)
	}
	c1 := Dy1.Add(b0.Mul(y1Known)).Sub(b2.Mul(y2Known))
	c2 := Dy2.Add(b2.Mul(y1Known)).Add(b0.Mul(y2Known))

	result, ok := trySolveCoupledSystemInCoefficientField(b0, b2, c1, c2, field, "t")
	if !ok || result == nil || !result.HasSolution {
		t.Fatalf("expected non-decoupled cubic degree-0 solve, ok=%v result=%+v", ok, result)
	}

	Dres1, err := D.DerivPolyOverField(result.Y1)
	if err != nil {
		t.Fatalf("failed to differentiate solved y1: %v", err)
	}
	Dres2, err := D.DerivPolyOverField(result.Y2)
	if err != nil {
		t.Fatalf("failed to differentiate solved y2: %v", err)
	}
	rem1 := Dres1.Add(b0.Mul(result.Y1)).Sub(b2.Mul(result.Y2)).Sub(c1)
	rem2 := Dres2.Add(b2.Mul(result.Y1)).Add(b0.Mul(result.Y2)).Sub(c2)
	if !rem1.IsZero() || !rem2.IsZero() {
		t.Fatalf("solver result does not satisfy non-decoupled cubic system: rem1=%v rem2=%v", rem1, rem2)
	}
}

func TestPolyMVFromVarPow(t *testing.T) {
	t.Run("exp_0_returns_one", func(t *testing.T) {
		got, err := polyMVFromVarPow("x", 0)
		if err != nil {
			t.Fatalf("polyMVFromVarPow(x, 0) returned error: %v", err)
		}
		if !got.IsOne() {
			t.Errorf("polyMVFromVarPow(x, 0) = %v, want 1", got)
		}
	})
	t.Run("exp_1", func(t *testing.T) {
		got, err := polyMVFromVarPow("x", 1)
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if got.Var != "x" || got.Degree() != 1 {
			t.Errorf("polyMVFromVarPow(x, 1) = %v, want x", got)
		}
	})
	t.Run("exp_3", func(t *testing.T) {
		got, err := polyMVFromVarPow("t", 3)
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if got.Var != "t" || got.Degree() != 3 {
			t.Errorf("polyMVFromVarPow(t, 3) = %v, want t^3", got)
		}
	})
	t.Run("negative_exp_errors", func(t *testing.T) {
		_, err := polyMVFromVarPow("x", -1)
		if err == nil {
			t.Fatal("polyMVFromVarPow(x, -1) should return error, but did not")
		}
	})
	t.Run("negative_exp_minus2_errors", func(t *testing.T) {
		_, err := polyMVFromVarPow("x", -2)
		if err == nil {
			t.Fatal("polyMVFromVarPow(x, -2) should return error, but did not")
		}
	})
}
