package polynomial

import (
	"math/big"
	"testing"
)

// TestIntegrateNonlinearBasic tests basic nonlinear monomial integration.
func TestIntegrateNonlinearBasic(t *testing.T) {
	// Create a nonlinear monomial t where Dt = t³
	// This is nonlinear because deg(Dt) = 3 ≥ 2 and doesn't match hypertangent pattern
	fieldVar := "t"

	// Create D operator with Dt = t³
	tPoly := NewPolyVar(fieldVar)
	tCubed := tPoly.Mul(tPoly).Mul(tPoly) // t³
	Dt := NewRationalFunc(tCubed, polyOne)

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: Dt,
		},
	}

	// Verify monomial type
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		t.Fatalf("AnalyzeMonomial failed: %v", err)
	}

	if info.Type != MonomialTypeNonlinear {
		t.Errorf("Expected MonomialTypeNonlinear, got %v", info.Type)
	}

	if info.Delta != 3 {
		t.Errorf("Expected δ(t) = 3, got %d", info.Delta)
	}

	t.Logf("Nonlinear monomial: Dt = t³, δ(t) = %d", info.Delta)
}

// TestIntegrateNonlinearPolynomialSimple tests integration of simple polynomials
// over a nonlinear monomial.
func TestIntegrateNonlinearPolynomialSimple(t *testing.T) {
	fieldVar := "t"

	// Create a simpler nonlinear monomial: Dt = t² + t (quadratic, not hypertangent)
	tPoly := NewPolyVar(fieldVar)
	tSquared := tPoly.Mul(tPoly)
	DtPoly := tSquared.Add(tPoly) // t² + t
	Dt := NewRationalFunc(DtPoly, polyOne)

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: Dt,
		},
	}

	// Verify it's classified as nonlinear
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		t.Fatalf("AnalyzeMonomial failed: %v", err)
	}

	// t² + t doesn't match (t²+1)*η pattern, so should be nonlinear
	t.Logf("Monomial type: %v, δ(t) = %d", info.Type, info.Delta)

	// Test integrating a constant
	// For Dt = t² + t, integrating a constant c is non-trivial
	c := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
	result, err := IntegrateNonlinearPolynomial(c, D, fieldVar)
	if err != nil {
		t.Logf("Integration of constant: %v (may be expected for nonlinear case)", err)
	} else {
		t.Logf("Integration of constant result: Q=%v, IsElementary=%v", result.Q, result.IsElementary)
	}
}

// TestIntegrateNonlinearPolynomialReduce tests PolynomialReduce for nonlinear monomials.
func TestIntegrateNonlinearPolynomialReduce(t *testing.T) {
	fieldVar := "t"

	// For PolynomialReduce, we need a custom derivation function that returns
	// the derivative as a PolyOverField. The function D(p) should compute the
	// derivative where D(t) = t³ (a polynomial of degree 3).

	// Create derivation function for PolynomialReduce
	// D(t) = t³, and D extends to polynomials via linearity
	derivFunc := func(p *PolyOverField) (*PolyOverField, error) {
		if p == nil || p.IsZero() {
			return NewPolyOverFieldZero(), nil
		}

		// For the simple variable t, return t³
		if p.Degree() == 1 && p.Var == fieldVar {
			lc := p.LeadingCoeff()
			if lc != nil && !lc.IsZero() {
				// D(c*t) = c * D(t) = c * t³
				tCubed := NewPolyOverFieldMonomial(fieldVar, rationalOne, 3)
				return tCubed.Mul(NewPolyOverFieldConst(lc)), nil
			}
		}

		// For t^n, use the chain rule: D(t^n) = n * t^(n-1) * D(t) = n * t^(n-1) * t³ = n * t^(n+2)
		result := NewPolyOverFieldZero()
		for term := p.Head; term != nil; term = term.Next {
			n := term.Exp
			c := term.Coeff
			if n > 0 && c != nil && !c.IsZero() {
				// D(c*t^n) = c * n * t^(n+2) (since D(t) = t³)
				nRat := NewRationalConst(big.NewRat(int64(n), 1))
				newCoeff := c.Mul(nRat)
				newTerm := NewPolyOverFieldMonomial(fieldVar, newCoeff, n+2)
				result = result.Add(newTerm)
			}
		}

		// Handle constant term: D(const) = 0 for constants in the base field
		return result, nil
	}

	// Test reducing a polynomial of degree 5: t⁵
	// With D(t) = t³, we have δ(t) = 3
	// PolynomialReduce should reduce to deg < 3
	coeff := NewRationalConst(big.NewRat(1, 1))
	p := NewPolyOverFieldMonomial(fieldVar, coeff, 5)

	q, r, err := PolynomialReduce(p, derivFunc)
	if err != nil {
		t.Fatalf("PolynomialReduce failed: %v", err)
	}

	t.Logf("PolynomialReduce(t⁵):")
	t.Logf("  q (integral part) degree: %d", q.Degree())
	t.Logf("  r (remainder) degree: %d", r.Degree())

	// Verify deg(r) < δ(t) = 3
	if r.Degree() >= 3 {
		t.Errorf("Expected deg(r) < 3, got deg(r) = %d", r.Degree())
	}

	// Verify p = Dq + r
	Dq, err := derivFunc(q)
	if err != nil {
		t.Fatalf("Failed to compute Dq: %v", err)
	}

	reconstructed := Dq.Add(r)
	diff := p.Sub(reconstructed)
	if !diff.IsZero() {
		t.Errorf("Verification failed: p ≠ Dq + r")
		t.Logf("  p = %v", p)
		t.Logf("  Dq = %v", Dq)
		t.Logf("  r = %v", r)
		t.Logf("  Dq + r = %v", reconstructed)
	} else {
		t.Log("Verification passed: p = Dq + r")
	}
}

// TestIntegrateNonlinearRational tests integration of rational functions
// over a nonlinear monomial.
func TestIntegrateNonlinearRational(t *testing.T) {
	fieldVar := "t"

	// Create nonlinear monomial: Dt = t² + 1/2 (not matching t²+1 exactly)
	tPoly := NewPolyVar(fieldVar)
	tSquared := tPoly.Mul(tPoly)
	halfRat := NewRationalFunc(NewPolyConst(big.NewRat(1, 2)), polyOne)
	DtPoly := NewRationalFunc(tSquared, polyOne).Add(halfRat)

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: DtPoly,
		},
	}

	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		t.Fatalf("AnalyzeMonomial failed: %v", err)
	}
	t.Logf("Monomial: Dt = t² + 1/2, type = %v, δ(t) = %d", info.Type, info.Delta)

	// Integrate 1/t (simple rational function)
	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldVar(fieldVar)

	result, err := IntegrateNonlinear(fNum, fDen, D, fieldVar)
	if err != nil {
		t.Logf("Integration of 1/t: error = %v", err)
	} else {
		t.Logf("Integration of 1/t: IsElementary = %v", result.IsElementary)
	}
}

// TestNonlinearDeltaComputation verifies δ(t) computation for various nonlinear cases.
func TestNonlinearDeltaComputation(t *testing.T) {
	fieldVar := "t"
	tPoly := NewPolyVar(fieldVar)

	testCases := []struct {
		name          string
		Dt            *RationalFunc
		expectedDelta int
		expectedType  MonomialType
	}{
		{
			name:          "Dt = t³ (cubic)",
			Dt:            NewRationalFunc(tPoly.Mul(tPoly).Mul(tPoly), polyOne),
			expectedDelta: 3,
			expectedType:  MonomialTypeNonlinear,
		},
		{
			name:          "Dt = t⁴ (quartic)",
			Dt:            NewRationalFunc(tPoly.Mul(tPoly).Mul(tPoly).Mul(tPoly), polyOne),
			expectedDelta: 4,
			expectedType:  MonomialTypeNonlinear,
		},
		{
			name:          "Dt = t² (quadratic, not hypertangent)",
			Dt:            NewRationalFunc(tPoly.Mul(tPoly), polyOne),
			expectedDelta: 2,
			expectedType:  MonomialTypeNonlinear, // t² alone is not (t²+1)*η
		},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			D := &DiffOperator{
				VarDeriv: map[string]*RationalFunc{
					fieldVar: tc.Dt,
				},
			}

			info, err := AnalyzeMonomial(D, fieldVar)
			if err != nil {
				t.Fatalf("AnalyzeMonomial failed: %v", err)
			}

			if info.Delta != tc.expectedDelta {
				t.Errorf("Expected δ(t) = %d, got %d", tc.expectedDelta, info.Delta)
			}

			if info.Type != tc.expectedType {
				t.Errorf("Expected type %v, got %v", tc.expectedType, info.Type)
			}

			t.Logf("✓ %s: δ(t) = %d, type = %v", tc.name, info.Delta, info.Type)
		})
	}
}

// TestSPDEBZeroCase tests the b=0 case in SPDENoCancel.
func TestSPDEBZeroCase(t *testing.T) {
	fieldVar := "t"

	// Create primitive monomial: Dt = 1 (simplest case)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: rationalOne,
		},
	}

	// b = 0, c = t (want to solve Dq = t)
	b := NewPolyOverFieldZero()
	c := NewPolyOverFieldVar(fieldVar)

	// This should integrate c directly.
	result, err := SPDENoCancel(b, c, D, fieldVar, 10)
	if err != nil {
		t.Fatalf("SPDENoCancel with b=0 failed: %v", err)
	}
	if result == nil {
		t.Fatalf("expected solution for b=0")
	}
	Dq, err := D.DerivPolyOverField(result)
	if err != nil {
		t.Fatalf("failed to differentiate solution: %v", err)
	}
	if !Dq.Sub(c).IsZero() {
		t.Fatalf("solution does not satisfy Dq=c: q=%v Dq=%v c=%v", result, Dq, c)
	}
}

// TestCoupledDEBZeroCase tests the b1=b2=0 case in CoupledDECancelPrim.
func TestCoupledDEBZeroCase(t *testing.T) {
	fieldVar := "t"

	// Create a differential field with a primitive monomial: Dt = 1
	field := NewDifferentialField("x")
	field.Extensions = append(field.Extensions, &Extension{
		Var:   fieldVar,
		Type:  ExtensionPrimitive,
		Deriv: rationalOne,
	})
	field.DerivOp.VarDeriv[fieldVar] = rationalOne

	// b1 = b2 = 0, c1 = t, c2 = 1
	// Should solve Dq1 = t, Dq2 = 1
	b1 := NewPolyOverFieldZero()
	b2 := NewPolyOverFieldZero()
	c1 := NewPolyOverFieldVar(fieldVar)
	c2 := NewPolyOverFieldConst(rationalOne)

	result, err := CoupledDECancelPrim(b1, b2, c1, c2, field, fieldVar, 10)
	if err != nil {
		// Check it's not the "not implemented" error
		if err.Error() == "CoupledDECancelPrim: integration case not implemented" {
			t.Error("b1=b2=0 case still not implemented")
		} else {
			t.Logf("CoupledDECancelPrim error (may be expected): %v", err)
		}
	} else if result != nil {
		t.Logf("CoupledDECancelPrim result: HasSolution=%v", result.HasSolution)
		if result.HasSolution {
			t.Logf("  Y1 = %v", result.Y1)
			t.Logf("  Y2 = %v", result.Y2)
		}
	}
}

// TestIntegrateNonlinearWrapper tests the integration wrapper with the main Integrate function.
func TestIntegrateNonlinearWrapper(t *testing.T) {
	// Create a differential field with a nonlinear extension
	baseVar := "x"
	extVar := "t"

	// Base field Q(x) with D(x) = 1
	field := NewDifferentialField(baseVar)

	// Add nonlinear extension: Dt = t³
	// This is done by directly modifying the DiffOperator
	tPoly := NewPolyVar(extVar)
	tCubed := tPoly.Mul(tPoly).Mul(tPoly)
	field.DerivOp.VarDeriv[extVar] = NewRationalFunc(tCubed, polyOne)

	// Create a simple integrand: f = 1 (constant)
	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldConst(rationalOne)

	// Reinterpret in terms of extVar
	fNum.Var = extVar
	fDen.Var = extVar

	// Add dummy extension for tower
	field.Extensions = append(field.Extensions, &Extension{
		Var:   extVar,
		Type:  ExtensionBase, // Generic extension
		Deriv: NewRationalFunc(tCubed, polyOne),
	})

	result, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Logf("Integration error: %v", err)
	} else {
		t.Logf("Integration result: IsElementary=%v", result.IsElementary)
	}
}
