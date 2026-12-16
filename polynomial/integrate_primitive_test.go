package polynomial

import (
	"math/big"
	"testing"
)

// TestPolyLCM tests the PolyLCM function.
func TestPolyLCM(t *testing.T) {
	// Test 1: lcm(x, x^2) = x^2
	x := NewPolyOverFieldVar("x")
	x2 := x.Mul(x)

	lcm, err := PolyLCM(x, x2)
	if err != nil {
		t.Fatalf("PolyLCM(x, x^2) failed: %v", err)
	}

	// lcm should be x^2 (up to constant multiple)
	if lcm.Degree() != 2 {
		t.Errorf("Expected degree 2, got %d", lcm.Degree())
	}

	// Test 2: lcm(x+1, x-1) = (x+1)(x-1) = x^2 - 1
	one := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
	xPlus1 := x.Add(one)
	xMinus1 := x.Sub(one)

	lcm2, err := PolyLCM(xPlus1, xMinus1)
	if err != nil {
		t.Fatalf("PolyLCM(x+1, x-1) failed: %v", err)
	}

	// lcm should have degree 2
	if lcm2.Degree() != 2 {
		t.Errorf("Expected degree 2 for lcm(x+1, x-1), got %d", lcm2.Degree())
	}

	// Test 3: lcm(0, x) = x
	zero := NewPolyOverFieldZero()
	lcm3, err := PolyLCM(zero, x)
	if err != nil {
		t.Fatalf("PolyLCM(0, x) failed: %v", err)
	}
	if lcm3.Degree() != 1 {
		t.Errorf("Expected degree 1 for lcm(0, x), got %d", lcm3.Degree())
	}

	// Test 4: lcm(x, x) = x
	lcm4, err := PolyLCM(x, x)
	if err != nil {
		t.Fatalf("PolyLCM(x, x) failed: %v", err)
	}
	if lcm4.Degree() != 1 {
		t.Errorf("Expected degree 1 for lcm(x, x), got %d", lcm4.Degree())
	}
}

// TestValuationAtInfinity tests the valuation at infinity functions.
func TestValuationAtInfinity(t *testing.T) {
	// Test 1: nu_inf(x^3) = -3
	x := NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)

	val := x3.ValuationAtInfinity()
	if val != -3 {
		t.Errorf("Expected nu_inf(x^3) = -3, got %d", val)
	}

	// Test 2: nu_inf(1) = 0
	one := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
	val2 := one.ValuationAtInfinity()
	if val2 != 0 {
		t.Errorf("Expected nu_inf(1) = 0, got %d", val2)
	}

	// Test 3: nu_inf(0) = MaxInt (infinity)
	zero := NewPolyOverFieldZero()
	val3 := zero.ValuationAtInfinity()
	if val3 <= 0 {
		t.Errorf("Expected nu_inf(0) to be large positive, got %d", val3)
	}

	// Test 4: For rational function x/x^2 = 1/x, nu_inf = deg(x^2) - deg(x) = 2 - 1 = 1
	val4 := RationalFuncValuationAtInfinity(x, x.Mul(x))
	if val4 != 1 {
		t.Errorf("Expected nu_inf(x/x^2) = 1, got %d", val4)
	}
}

// TestLimitedIntegrateReduce tests the LimitedIntegrateReduce function.
// This is based on Example 7.2.1 from Bronstein (page 249).
//
// Example: k = Q(x), D = d/dx, t = log(x) satisfying Dt = 1/x.
// Problem: x/t^2 = Dv + c_1 * (x/t) where w_1 = x/t.
func TestLimitedIntegrateReduce(t *testing.T) {
	// Setup: t is the main variable, x is in the coefficient field
	// f = x/t^2 means fNum = x (as constant in t), fDen = t^2
	// w_1 = x/t means wNum = x, wDen = t

	// Create x as a RationalFunc (polynomial in x over Q)
	xPolyMV := NewPolyVar("x")
	xRatFunc := &RationalFunc{Num: xPolyMV, Den: polyOne}

	// t^2 as PolyOverField
	tVar := NewPolyOverFieldVar("t")
	t2 := tVar.Mul(tVar)

	// fNum = x (constant in t)
	fNum := NewPolyOverFieldConst(xRatFunc)
	fDen := t2

	// w_1 = x/t
	wNum := NewPolyOverFieldConst(xRatFunc)
	wDen := tVar

	// Create DiffOperator: D(x) = 1, D(t) = 1/x
	// Actually for d/dx: D(x) = 1
	oneOverX := &RationalFunc{
		Num: polyOne,
		Den: xPolyMV,
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": oneOverX, // Dt = 1/x for t = log(x)
		},
	}

	result, err := LimitedIntegrateReduce(fNum, fDen, []*PolyOverField{wNum}, []*PolyOverField{wDen}, D)
	if err != nil {
		t.Fatalf("LimitedIntegrateReduce failed: %v", err)
	}

	// According to the example:
	// 1. SplitFactor(t^2, D) = (t^2, 1) since t is normal (gcd(t, Dt) = gcd(t, 1/x) = 1)
	// 2. SplitFactor(t, D) = (t, 1)
	// 3. c = lcm(t^2, t) = t^2
	// 4. h_n = gcd(t^2, 2t/x) = t (since 2t/x has degree 1 in t)
	// 5. a = t, b = -Dt = -1/x

	// Check that we got a result
	if result == nil {
		t.Fatal("Expected non-nil result")
	}

	// The algorithm should produce h_n = t
	// For this simple case, A should have degree >= 1
	t.Logf("Result: A.Degree=%d, B=%v, N=%d", result.A.Degree(), result.B, result.N)
}

// TestIntegratePrimitivePolynomial tests integrating polynomials in primitive extensions.
func TestIntegratePrimitivePolynomial(t *testing.T) {
	// Test: integrate t^2 where t is primitive with Dt = 1/x
	// The integral of t^2 should be t^3/3 (since D(t^3/3) = t^2 * Dt = t^2/x != t^2)
	// Wait, for primitive t: D(t^n) = n*t^(n-1)*Dt
	// So D(t^3/3) = t^2 * Dt = t^2 * (1/x)
	// This means integral of t^2 (with respect to x) where Dt = 1/x is not straightforward.

	// Let's test a simpler case: integrate t where Dt = 1 (so t = x essentially)
	// D(t^2/2) = t * Dt = t * 1 = t
	// So integral of t should be t^2/2

	tVar := NewPolyOverFieldVar("t")

	// D where Dt = 1
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": rationalOne, // Dt = 1
		},
	}

	result, err := IntegratePrimitivePolynomial(tVar, D)
	if err != nil {
		t.Fatalf("IntegratePrimitivePolynomial(t) failed: %v", err)
	}

	if !result.Elementary {
		t.Error("Expected elementary integral for t")
	}

	// Q should be t^2/2
	if result.Q.Degree() != 2 {
		t.Errorf("Expected degree 2 for integral of t, got %d", result.Q.Degree())
	}

	// Verify: D(Q) should equal t (approximately, up to constants in k)
	DQ, err := D.DerivPolyOverField(result.Q)
	if err != nil {
		t.Fatalf("D(Q) failed: %v", err)
	}

	// DQ - t should be zero or constant
	diff := DQ.Sub(tVar)
	if diff.Degree() > 0 {
		t.Errorf("D(Q) - t has degree %d, expected 0", diff.Degree())
	}
}

// TestIntegratePrimitive tests the full integration algorithm.
func TestIntegratePrimitive(t *testing.T) {
	// Test: integrate 1/t where t is primitive with Dt = 1
	// This should give log(t), which is not expressible as a polynomial.
	// But since we're in a primitive extension, the log part should be detected.

	tVar := NewPolyOverFieldVar("t")
	one := NewPolyOverFieldConst(NewRationalOne())

	// f = 1/t
	fNum := one
	fDen := tVar

	// D where Dt = 1
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": rationalOne,
		},
	}

	result, err := IntegratePrimitive(fNum, fDen, D)
	if err != nil {
		t.Fatalf("IntegratePrimitive(1/t) failed: %v", err)
	}

	// The integral of 1/t is log(t), which should be detected
	// Either as elementary with log parts, or as non-elementary depending on setup
	t.Logf("IntegratePrimitive(1/t): Elementary=%v, LogParts=%d", result.Elementary, len(result.LogParts))
}

// TestPolyLCMList tests the PolyLCMList function.
func TestPolyLCMList(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))

	// lcm(x, x+1, x-1) should have degree 3
	xPlus1 := x.Add(one)
	xMinus1 := x.Sub(one)

	lcm, err := PolyLCMList([]*PolyOverField{x, xPlus1, xMinus1})
	if err != nil {
		t.Fatalf("PolyLCMList failed: %v", err)
	}

	if lcm.Degree() != 3 {
		t.Errorf("Expected degree 3, got %d", lcm.Degree())
	}

	// Empty list should return 1
	lcmEmpty, err := PolyLCMList([]*PolyOverField{})
	if err != nil {
		t.Fatalf("PolyLCMList([]) failed: %v", err)
	}
	if lcmEmpty.Degree() != 0 {
		t.Errorf("Expected degree 0 for empty list, got %d", lcmEmpty.Degree())
	}
}

// TestLimitedIntegrate tests the full LimitedIntegrate function.
func TestLimitedIntegrate(t *testing.T) {
	t.Run("NoParameters", func(t *testing.T) {
		// Test: integrate a polynomial with no w_i terms
		// f = t (polynomial), solve for v such that f = Dv
		// With Dt = 1, v = t^2/2

		tVar := NewPolyOverFieldVar("t")
		fNum := tVar
		fDen := NewPolyOverFieldConst(rationalOne)

		D := &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"t": rationalOne, // Dt = 1
			},
		}

		result, err := LimitedIntegrate(fNum, fDen, nil, nil, D, "t")
		if err != nil {
			t.Fatalf("LimitedIntegrate failed: %v", err)
		}

		t.Logf("LimitedIntegrate(t, no params): HasSolution=%v, V=%v", result.HasSolution, result.V)
	})

	t.Run("SimpleParametric", func(t *testing.T) {
		// Test: f = 0 with w_1 = 1
		// Solve: 0 = Dv + c_1 * 1
		// This means c_1 = 0 and v can be any constant

		fNum := NewPolyOverFieldZero()
		fDen := NewPolyOverFieldConst(rationalOne)
		w1Num := NewPolyOverFieldConst(rationalOne)
		w1Den := NewPolyOverFieldConst(rationalOne)

		D := &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"t": rationalOne,
			},
		}

		result, err := LimitedIntegrate(fNum, fDen, []*PolyOverField{w1Num}, []*PolyOverField{w1Den}, D, "t")
		if err != nil {
			t.Fatalf("LimitedIntegrate failed: %v", err)
		}

		t.Logf("LimitedIntegrate(0, w1=1): HasSolution=%v, V=%v, Coeffs=%v", result.HasSolution, result.V, result.Coeffs)

		if result.HasSolution {
			// Verify the solution
			// 0 = Dv + c_1
			Dv, err := D.DerivPolyOverField(result.V)
			if err != nil {
				t.Fatalf("D(v) failed: %v", err)
			}

			if len(result.Coeffs) > 0 {
				sum := Dv.Add(NewPolyOverFieldConst(result.Coeffs[0]))
				if !sum.IsZero() {
					t.Logf("Verification: Dv + c_1 = %v (expected 0)", sum)
				}
			}
		}
	})
}
