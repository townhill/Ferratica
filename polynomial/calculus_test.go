package polynomial

import (
	"math/big"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func TestDifferentiate(t *testing.T) {
	t.Run("SimplePolynomial", func(t *testing.T) {
		// A = 3x^2 + 2x + 1
		polyA, err := BuildPolyOverField(mustParse(t, "3*x^2 + 2*x + 1"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial A: %v", err)
		}

		// Derivative: 6x + 2
		expected, err := BuildPolyOverField(mustParse(t, "6*x + 2"), "x")
		if err != nil {
			t.Fatalf("Failed to build expected polynomial: %v", err)
		}

		actual, err := polyA.Differentiate()
		if err != nil {
			t.Fatalf("Differentiate failed: %v", err)
		}

		if !actual.Sub(expected).IsZero() {
			t.Errorf("Incorrect derivative.\nGot: %s\nExp: %s", actual.String(), expected.String())
		}
	})

	t.Run("SymbolicCoefficients", func(t *testing.T) {
		// B = t*x^3 + 5*x^2 + u*x
		polyB, err := BuildPolyOverField(mustParse(t, "t*x^3 + 5*x^2 + u*x"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial B: %v", err)
		}

		// Derivative: 3*t*x^2 + 10*x + u
		expected, err := BuildPolyOverField(mustParse(t, "3*t*x^2 + 10*x + u"), "x")
		if err != nil {
			t.Fatalf("Failed to build expected polynomial: %v", err)
		}

		actual, err := polyB.Differentiate()
		if err != nil {
			t.Fatalf("Differentiate failed: %v", err)
		}

		if !actual.Sub(expected).IsZero() {
			t.Errorf("Incorrect derivative for symbolic coefficients.\nGot: %s\nExp: %s", actual.String(), expected.String())
		}
	})

	t.Run("ConstantPolynomial", func(t *testing.T) {
		// C = 10 (a constant)
		polyC := NewPolyOverFieldConst(NewRationalConst(big.NewRat(10, 1)))

		actual, err := polyC.Differentiate()
		if err != nil {
			t.Fatalf("Differentiate failed: %v", err)
		}

		if !actual.IsZero() {
			t.Errorf("Derivative of a constant should be zero.\nGot: %s", actual.String())
		}
	})
}

// mustParse is a helper for tests to reduce boilerplate.
func mustParse(t *testing.T, s string) ast.Expr {
	t.Helper()
	expr, errs := parser.Parse(s)
	if len(errs) > 0 {
		t.Fatalf("Failed to parse expression '%s': %v", s, errs)
	}
	return expr
}
