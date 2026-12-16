package polynomial

import (
	"math/big"
	"testing"
)

func TestLogToReal(t *testing.T) {
	t.Run("EmptyInput", func(t *testing.T) {
		result, err := LogToReal(nil, "x")
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if len(result) != 0 {
			t.Error("Empty input should give empty output")
		}
	})

	t.Run("SingleRealLog", func(t *testing.T) {
		// log(x) with coefficient 1
		logParts := []LogPart{
			{
				CoeffPoly: NewPolyOverFieldConst(rationalOne),
				ArgPoly:   NewPolyOverFieldVar("x"),
			},
		}

		result, err := LogToReal(logParts, "x")
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if len(result) != 1 {
			t.Errorf("Expected 1 term, got %d", len(result))
		}
		if result[0].IsArctan {
			t.Error("Real log should not become arctan")
		}
	})
}

func TestAreConjugatePair(t *testing.T) {
	t.Run("BothArctan", func(t *testing.T) {
		// Already arctan terms can't be conjugate pairs
		t1 := &RealLogTerm{
			Coeff:    rationalOne,
			Arg:      NewRationalFunc(NewPolyVar("x"), polyOne),
			IsArctan: true,
		}
		t2 := &RealLogTerm{
			Coeff:    rationalOne,
			Arg:      NewRationalFunc(NewPolyVar("x"), polyOne),
			IsArctan: true,
		}

		if areConjugatePair(t1, t2, "x") {
			t.Error("Arctan terms should not form conjugate pairs")
		}
	})

	t.Run("OppositeConstants", func(t *testing.T) {
		// log(x + i) and log(x - i) pattern
		// arg1 = x + 1, arg2 = x - 1 (using 1 as proxy for i)
		x := NewPolyVar("x")
		one := polyOne

		arg1 := NewRationalFunc(x.Add(one), polyOne) // x + 1
		arg2 := NewRationalFunc(x.Sub(one), polyOne) // x - 1

		// Coefficients that are negatives (like 1/2i and -1/2i)
		coeff1 := rationalOne
		coeff2 := NewRationalConst(big.NewRat(-1, 1))

		t1 := &RealLogTerm{Coeff: coeff1, Arg: arg1, IsArctan: false}
		t2 := &RealLogTerm{Coeff: coeff2, Arg: arg2, IsArctan: false}

		// These should potentially be recognized as related
		result := areConjugatePair(t1, t2, "x")
		t.Logf("areConjugatePair result: %v", result)
	})
}

func TestExtractLinearCoeffs(t *testing.T) {
	t.Run("SimpleLinear", func(t *testing.T) {
		// x + 2
		x := NewPolyVar("x")
		two := NewPolyConst(big.NewRat(2, 1))
		sum := x.Add(two)
		r := NewRationalFunc(sum, polyOne)

		t.Logf("Polynomial x + 2: Var=%q, Const=%v, Head=%+v", sum.Var, sum.Const, sum.Head)

		a, b := extractLinearCoeffs(r, "x")

		if a == nil {
			t.Error("Leading coefficient should exist")
		} else {
			t.Logf("Leading coeff a = %v", a)
		}
		if b == nil {
			t.Error("Constant term should exist")
		} else {
			t.Logf("Constant term b = %v", b)
		}
	})

	t.Run("JustVariable", func(t *testing.T) {
		// Just x (no constant)
		x := NewPolyVar("x")
		r := NewRationalFunc(x, polyOne)

		a, b := extractLinearCoeffs(r, "x")

		if a == nil || a.IsZero() {
			t.Errorf("Linear coefficient should be 1, got %v", a)
		}
		// Constant should be 0
		if b != nil && !b.IsZero() {
			t.Logf("Constant term b = %v (expected 0)", b)
		}
	})

	t.Run("JustConstant", func(t *testing.T) {
		// 3 (constant, not linear)
		three := NewPolyConst(big.NewRat(3, 1))
		r := NewRationalFunc(three, polyOne)

		a, b := extractLinearCoeffs(r, "x")

		// For a constant, the polynomial has Var = ""
		// So extractLinearCoeffs returns (nil, r) for the constant case
		t.Logf("For constant 3: a=%v, b=%v", a, b)
	})
}

func TestConvertToArctan(t *testing.T) {
	t.Run("EmptyInput", func(t *testing.T) {
		result := ConvertToArctan(nil, "x")
		if len(result) != 0 {
			t.Error("Empty input should give empty output")
		}
	})

	t.Run("NoConjugates", func(t *testing.T) {
		// Single term with no conjugate
		terms := []*RealLogTerm{
			{
				Coeff:    rationalOne,
				Arg:      NewRationalFunc(NewPolyVar("x"), polyOne),
				IsArctan: false,
			},
		}

		result := ConvertToArctan(terms, "x")
		if len(result) != 1 {
			t.Errorf("Expected 1 term, got %d", len(result))
		}
		if result[0].IsArctan {
			t.Error("Single log should stay as log")
		}
	})
}

func TestRecognizeXSquaredPlusOneLog(t *testing.T) {
	t.Run("XSquaredPlusOne", func(t *testing.T) {
		// log(x² + 1)
		x := NewPolyVar("x")
		xSquared := x.Mul(x)
		xSquaredPlusOne := xSquared.Add(polyOne)

		// Convert to PolyOverField
		argPoly := testConvertPolyMVToPolyOverField(xSquaredPlusOne)

		lp := LogPart{
			CoeffPoly: NewPolyOverFieldConst(rationalOne),
			ArgPoly:   argPoly,
		}

		result := recognizeXSquaredPlusOneLog(lp, rationalOne, "x")
		if result == nil {
			t.Error("Should recognize x² + 1 pattern")
		}
		if result != nil && result.IsArctan {
			t.Error("log(x²+1) is a real log, not arctan")
		}
	})

	t.Run("XSquaredPlusTwo", func(t *testing.T) {
		// log(x² + 2) - not x² + 1
		x := NewPolyVar("x")
		xSquared := x.Mul(x)
		two := NewPolyConst(big.NewRat(2, 1))
		xSquaredPlusTwo := xSquared.Add(two)

		argPoly := testConvertPolyMVToPolyOverField(xSquaredPlusTwo)

		lp := LogPart{
			CoeffPoly: NewPolyOverFieldConst(rationalOne),
			ArgPoly:   argPoly,
		}

		result := recognizeXSquaredPlusOneLog(lp, rationalOne, "x")
		if result != nil {
			t.Error("Should not recognize x² + 2 as x² + 1 pattern")
		}
	})
}

func TestStandardArctanIntegral(t *testing.T) {
	t.Run("UnitCoefficient", func(t *testing.T) {
		// ∫ 1/(1 + x²) dx = arctan(x)
		a := rationalOne
		result := StandardArctanIntegral(a, "x")

		if result == nil {
			t.Fatal("Should return arctan term")
		}
		if !result.IsArctan {
			t.Error("Should be arctan")
		}
		if !result.Coeff.IsOne() {
			t.Errorf("Coefficient should be 1, got %v", result.Coeff)
		}
	})

	t.Run("GeneralCoefficient", func(t *testing.T) {
		// ∫ 1/(4 + x²) dx = (1/2)*arctan(x/2)
		a := NewRationalConst(big.NewRat(2, 1)) // √4 = 2
		result := StandardArctanIntegral(a, "x")

		if result == nil {
			t.Fatal("Should return arctan term")
		}
		if !result.IsArctan {
			t.Error("Should be arctan")
		}
		// Coefficient should be 1/2
		expectedCoeff := NewRationalConst(big.NewRat(1, 2))
		diff := result.Coeff.Sub(expectedCoeff)
		if !diff.IsZero() {
			t.Errorf("Coefficient should be 1/2, got %v", result.Coeff)
		}
	})
}

func TestCompleteSquare(t *testing.T) {
	t.Run("SimpleQuadratic", func(t *testing.T) {
		// x² + 2x + 2 = (x + 1)² + 1
		a := big.NewRat(1, 1)
		b := big.NewRat(2, 1)
		c := big.NewRat(2, 1)

		newA, d, e := CompleteSquare(a, b, c)

		// newA should be 1
		if newA.Cmp(big.NewRat(1, 1)) != 0 {
			t.Errorf("newA should be 1, got %v", newA)
		}

		// d should be 1 (from b/(2a) = 2/2 = 1)
		if d.Cmp(big.NewRat(1, 1)) != 0 {
			t.Errorf("d should be 1, got %v", d)
		}

		// e should be 1 (from c - b²/(4a) = 2 - 4/4 = 2 - 1 = 1)
		if e.Cmp(big.NewRat(1, 1)) != 0 {
			t.Errorf("e should be 1, got %v", e)
		}
	})

	t.Run("PureSquare", func(t *testing.T) {
		// x² + 1 = (x + 0)² + 1
		a := big.NewRat(1, 1)
		b := big.NewRat(0, 1)
		c := big.NewRat(1, 1)

		newA, d, e := CompleteSquare(a, b, c)

		if d.Sign() != 0 {
			t.Errorf("d should be 0, got %v", d)
		}
		if e.Cmp(big.NewRat(1, 1)) != 0 {
			t.Errorf("e should be 1, got %v", e)
		}
		_ = newA
	})
}

func TestIntegrateRationalQuadratic(t *testing.T) {
	t.Run("NegativeDiscriminant", func(t *testing.T) {
		// ∫ 1/(x² + 1) dx = arctan(x)
		// Discriminant = 0 - 4 = -4 < 0
		a := big.NewRat(1, 1)
		b := big.NewRat(0, 1)
		c := big.NewRat(1, 1)

		result, err := IntegrateRationalQuadratic(a, b, c, "x")
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}

		if len(result) == 0 {
			t.Error("Should return arctan result")
		}

		if len(result) > 0 && !result[0].IsArctan {
			t.Error("Result should be arctan for negative discriminant")
		}
	})

	t.Run("PositiveDiscriminant", func(t *testing.T) {
		// ∫ 1/(x² - 1) dx uses partial fractions (log form)
		// Discriminant = 0 + 4 = 4 > 0
		a := big.NewRat(1, 1)
		b := big.NewRat(0, 1)
		c := big.NewRat(-1, 1)

		result, err := IntegrateRationalQuadratic(a, b, c, "x")
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}

		// For positive discriminant, result is empty (uses different method)
		// or contains log terms
		for _, term := range result {
			if term.IsArctan {
				t.Error("Positive discriminant should not give arctan")
			}
		}
	})
}

// Helper function to convert PolyMV to PolyOverField for tests
func testConvertPolyMVToPolyOverField(p *PolyMV) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	if p.IsConstant() {
		return NewPolyOverFieldConst(NewRationalConst(p.Const))
	}

	result := NewPolyOverFieldZero()

	// Add constant term
	if p.Const != nil && p.Const.Sign() != 0 {
		result = result.Add(NewPolyOverFieldConst(NewRationalConst(p.Const)))
	}

	// Add terms
	for t := p.Head; t != nil; t = t.Next {
		coeff := testConvertPolyMVToRationalFunc(t.Coeff)
		term := NewPolyOverFieldMonomial(p.Var, coeff, t.Exp)
		result = result.Add(term)
	}

	return result
}

func testConvertPolyMVToRationalFunc(p *PolyMV) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}
	if p.IsConstant() {
		return NewRationalConst(p.Const)
	}
	return NewRationalFunc(p, polyOne)
}
