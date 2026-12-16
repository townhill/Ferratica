package polynomial

import (
	"testing"
)

func TestSquarefree(t *testing.T) {
	recompose := func(factors []*PolyOverField) *PolyOverField {
		if len(factors) == 0 {
			return NewPolyOverFieldZero()
		}
		res := factors[0]
		one := NewPolyOverFieldConst(rationalOne)
		for i := 1; i < len(factors); i++ {
			fi := factors[i]
			if fi == nil || fi.IsZero() || fi.IsOne() {
				continue
			}
			pow := one
			for k := 0; k < i; k++ {
				pow = pow.Mul(fi)
			}
			res = res.Mul(pow)
		}
		return res
	}

	t.Run("SimpleSquareFree", func(t *testing.T) {
		// A = (x+1) * (x+2)^2 = (x+1)(x^2+4x+4) = x^3 + 5x^2 + 8x + 4
		polyA, err := BuildPolyOverField(mustParse(t, "x^3 + 5*x^2 + 8*x + 4"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial A: %v", err)
		}

		factors, err := Squarefree(polyA)
		if err != nil {
			t.Fatalf("Squarefree failed: %v", err)
		}

		// Expected result: [content, A_1, A_2]
		// content = 1
		// A_1 = x+1
		// A_2 = x+2
		if len(factors) != 3 {
			t.Fatalf("Expected 3 factors (content, A_1, A_2), got %d", len(factors))
		}

		// Check content
		if !factors[0].IsOne() {
			t.Errorf("Expected content to be 1, got %s", factors[0].String())
		}

		// Check A_1
		expectedA1, _ := BuildPolyOverField(mustParse(t, "x+1"), "x")
		normalizedA1, _ := factors[1].DivByCoeff(factors[1].LeadingCoeff())
		if !normalizedA1.Sub(expectedA1).IsZero() {
			t.Errorf("Expected A_1 to be proportional to x+1, got %s", factors[1].String())
		}

		// Check A_2
		expectedA2, _ := BuildPolyOverField(mustParse(t, "x+2"), "x")
		normalizedA2, _ := factors[2].DivByCoeff(factors[2].LeadingCoeff())
		if !normalizedA2.Sub(expectedA2).IsZero() {
			t.Errorf("Expected A_2 to be proportional to x+2, got %s", factors[2].String())
		}

		// Recomposition must match the input exactly.
		recomposed := recompose(factors)
		if !recomposed.Sub(polyA).IsZero() {
			t.Fatalf("Recomposition mismatch: got %s, want %s", recomposed.String(), polyA.String())
		}
	})

	t.Run("WithContent", func(t *testing.T) {
		// A = 2 * (x+1)^2 = 2x^2 + 4x + 2
		polyA, err := BuildPolyOverField(mustParse(t, "2*x^2 + 4*x + 2"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial A: %v", err)
		}

		factors, err := Squarefree(polyA)
		if err != nil {
			t.Fatalf("Squarefree failed: %v", err)
		}

		// Expected result: [content, A_1, A_2]
		// content = 2
		// A_1 = 1
		// A_2 = x+1
		if len(factors) != 3 {
			t.Fatalf("Expected 3 factors (content, A_1, A_2), got %d", len(factors))
		}

		// Check content
		expectedContent, _ := BuildPolyOverField(mustParse(t, "2"), "x")
		if !factors[0].Sub(expectedContent).IsZero() {
			t.Errorf("Expected content to be 2, got %s", factors[0].String())
		}

		// Check A_1
		if !factors[1].IsOne() {
			// In this case, A_1 can be any constant.
			// The algorithm produces a constant, but it might not be 1.
			// Let's check if it's a constant.
			if factors[1].Degree() != 0 {
				t.Errorf("Expected A_1 to be a constant, got %s", factors[1].String())
			}
		}

		// Check A_2
		expectedA2, _ := BuildPolyOverField(mustParse(t, "x+1"), "x")
		normalizedA2, _ := factors[2].DivByCoeff(factors[2].LeadingCoeff())
		if !normalizedA2.Sub(expectedA2).IsZero() {
			t.Errorf("Expected A_2 to be proportional to x+1, got %s", factors[2].String())
		}

		// Recomposition must match the input exactly.
		recomposed := recompose(factors)
		if !recomposed.Sub(polyA).IsZero() {
			t.Fatalf("Recomposition mismatch: got %s, want %s", recomposed.String(), polyA.String())
		}
	})

	t.Run("CubicWithDoubleRoot", func(t *testing.T) {
		// A = x^2*(x+1) = x^3 + x^2 (has a double root at x=0).
		polyA, err := BuildPolyOverField(mustParse(t, "x^3 + x^2"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial A: %v", err)
		}

		factors, err := Squarefree(polyA)
		if err != nil {
			t.Fatalf("Squarefree failed: %v", err)
		}

		recomposed := recompose(factors)
		if !recomposed.Sub(polyA).IsZero() {
			t.Fatalf("Recomposition mismatch: got %s, want %s", recomposed.String(), polyA.String())
		}
	})

	t.Run("HighDegreeSparse_NoCoefficientExplosion", func(t *testing.T) {
		polyA, err := BuildPolyOverField(mustParse(t, "x^15 - 4*x^2 + 57"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial A: %v", err)
		}

		factors, err := Squarefree(polyA)
		if err != nil {
			t.Fatalf("Squarefree failed: %v", err)
		}

		if len(factors) != 2 {
			t.Fatalf("Expected [content, A1] for square-free polynomial, got %d factors", len(factors))
		}
		if !factors[0].IsOne() {
			t.Fatalf("Expected content 1, got %s", factors[0].String())
		}

		recomposed := recompose(factors)
		if !recomposed.Sub(polyA).IsZero() {
			t.Fatalf("Recomposition mismatch: got %s, want %s", recomposed.String(), polyA.String())
		}
	})
}
