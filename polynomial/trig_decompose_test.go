package polynomial

import (
	"math/big"
	"testing"
)

func TestDecomposeTrigNumerator(t *testing.T) {
	// Test case: (2*sin(x) - 3*cos(x)) / (5 + 4*sin(x))
	// Expected: A = 2/4 = 1/2, B = -3/4, K = -2*5/4 = -5/2

	numSin := big.NewRat(2, 1)   // 2*sin(x)
	numCos := big.NewRat(-3, 1)  // -3*cos(x)
	denConst := big.NewRat(5, 1) // 5
	denSin := big.NewRat(4, 1)   // 4*sin(x)

	result := DecomposeTrigNumerator(numSin, numCos, denConst, denSin)
	if result == nil {
		t.Fatal("DecomposeTrigNumerator returned nil")
	}

	// A = numSin/denSin = 2/4 = 1/2
	expectedA := big.NewRat(1, 2)
	if result.PolynomialCoeff.Cmp(expectedA) != 0 {
		t.Errorf("PolynomialCoeff: expected %v, got %v", expectedA, result.PolynomialCoeff)
	}

	// B = numCos/denSin = -3/4
	expectedB := big.NewRat(-3, 4)
	if result.LogCoeff.Cmp(expectedB) != 0 {
		t.Errorf("LogCoeff: expected %v, got %v", expectedB, result.LogCoeff)
	}

	// K = -numSin*denConst/denSin = -2*5/4 = -10/4 = -5/2
	expectedK := big.NewRat(-5, 2)
	if result.RemainderCoeff.Cmp(expectedK) != 0 {
		t.Errorf("RemainderCoeff: expected %v, got %v", expectedK, result.RemainderCoeff)
	}
}

func TestExtractTrigCoefficients(t *testing.T) {
	testCases := []struct {
		name          string
		expr          string
		trigVar       string
		expectedSin   *big.Rat
		expectedCos   *big.Rat
		expectedConst *big.Rat
		expectedOk    bool
	}{
		{
			name:          "2*sin(x)",
			expr:          "2*sin(x)",
			trigVar:       "x",
			expectedSin:   big.NewRat(2, 1),
			expectedCos:   big.NewRat(0, 1),
			expectedConst: big.NewRat(0, 1),
			expectedOk:    true,
		},
		{
			name:          "2*sin(x) - 3*cos(x)",
			expr:          "2*sin(x) - 3*cos(x)",
			trigVar:       "x",
			expectedSin:   big.NewRat(2, 1),
			expectedCos:   big.NewRat(-3, 1),
			expectedConst: big.NewRat(0, 1),
			expectedOk:    true,
		},
		{
			name:          "5 + 4*sin(x)",
			expr:          "5 + 4*sin(x)",
			trigVar:       "x",
			expectedSin:   big.NewRat(4, 1),
			expectedCos:   big.NewRat(0, 1),
			expectedConst: big.NewRat(5, 1),
			expectedOk:    true,
		},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			sin, cos, const_, ok := ExtractTrigCoefficients(tc.expr, tc.trigVar)
			if ok != tc.expectedOk {
				t.Errorf("ok: expected %v, got %v", tc.expectedOk, ok)
				return
			}
			if !ok {
				return
			}

			if sin.Cmp(tc.expectedSin) != 0 {
				t.Errorf("sin: expected %v, got %v", tc.expectedSin, sin)
			}
			if cos.Cmp(tc.expectedCos) != 0 {
				t.Errorf("cos: expected %v, got %v", tc.expectedCos, cos)
			}
			if const_.Cmp(tc.expectedConst) != 0 {
				t.Errorf("const: expected %v, got %v", tc.expectedConst, const_)
			}
		})
	}
}

func TestTryTrigDecomposition(t *testing.T) {
	// Test case: (2*sin(x) - 3*cos(x)) / (5 + 4*sin(x))
	polyCoeff, logArg, logCoeff, remCoeff, ok := TryTrigDecomposition(
		"2*sin(x) - 3*cos(x)",
		"5 + 4*sin(x)",
		"x",
	)

	if !ok {
		t.Fatal("TryTrigDecomposition failed")
	}

	// polyCoeff = 1/2
	expectedPoly := big.NewRat(1, 2)
	if polyCoeff.Cmp(expectedPoly) != 0 {
		t.Errorf("polyCoeff: expected %v, got %v", expectedPoly, polyCoeff)
	}

	// logArg should be the denominator expression
	if logArg != "5 + 4*sin(x)" {
		t.Errorf("logArg: expected '5 + 4*sin(x)', got '%s'", logArg)
	}

	// logCoeff = -3/4
	expectedLog := big.NewRat(-3, 4)
	if logCoeff.Cmp(expectedLog) != 0 {
		t.Errorf("logCoeff: expected %v, got %v", expectedLog, logCoeff)
	}

	// remCoeff = -5/2
	expectedRem := big.NewRat(-5, 2)
	if remCoeff.Cmp(expectedRem) != 0 {
		t.Errorf("remCoeff: expected %v, got %v", expectedRem, remCoeff)
	}
}

func TestTryTrigDecompositionWithSinCosDenominator(t *testing.T) {
	polyCoeff, logArg, logCoeff, remCoeff, ok := TryTrigDecomposition(
		"sin(x)",
		"1 + cos(x) + sin(x)",
		"x",
	)
	if !ok {
		t.Fatal("TryTrigDecomposition failed for denominator with sin and cos")
	}
	if want := big.NewRat(1, 2); polyCoeff.Cmp(want) != 0 {
		t.Fatalf("polyCoeff = %s, want %s", polyCoeff, want)
	}
	if logArg != "1 + cos(x) + sin(x)" {
		t.Fatalf("logArg = %q", logArg)
	}
	if want := big.NewRat(-1, 2); logCoeff.Cmp(want) != 0 {
		t.Fatalf("logCoeff = %s, want %s", logCoeff, want)
	}
	if want := big.NewRat(-1, 2); remCoeff.Cmp(want) != 0 {
		t.Fatalf("remCoeff = %s, want %s", remCoeff, want)
	}
}

func TestIntegrateString_TrigDecomposition_SinOverOnePlusSin(t *testing.T) {
	integrand := "sin(x)/(1+sin(x))"
	got, err := IntegrateString(integrand, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary result, got: %s", got)
	}
	ver := VerifyByDifferentiation(integrand, got, "x")
	if ver == nil || !ver.Valid {
		if ver == nil {
			t.Fatalf("verification returned nil for result: %s", got)
		}
		t.Fatalf("verification failed: %s (result=%s)", ver.Details, got)
	}
}
