package polynomial

import (
	"math"
	"math/big"
	"testing"

	"ferratica/ast"
)

func TestFieldBuilderExtractIntExponent_RejectsOverflow(t *testing.T) {
	builder := NewFieldBuilder("x")
	tooLarge := new(big.Int).Add(big.NewInt(0).SetUint64(^uint64(0)>>1), big.NewInt(2))
	lit := &ast.NumberLiteral{Value: new(big.Rat).SetInt(tooLarge)}

	if _, err := builder.extractIntExponent(lit); err == nil {
		t.Fatalf("expected overflow error for exponent %s", tooLarge.String())
	}
}

func TestFieldBuilderExtractRationalExponent_RejectsOverflow(t *testing.T) {
	builder := NewFieldBuilder("x")
	tooLarge := new(big.Int).Add(big.NewInt(0).SetUint64(^uint64(0)>>1), big.NewInt(2))
	lit := &ast.NumberLiteral{Value: new(big.Rat).SetInt(tooLarge)}

	if _, _, err := builder.extractRationalExponent(lit); err == nil {
		t.Fatalf("expected overflow error for rational exponent %s", tooLarge.String())
	}
}

func TestGcdInt_NegativeInputs(t *testing.T) {
	cases := []struct {
		a, b, want int
	}{
		{0, -5, 5},
		{-5, 0, 5},
		{0, 5, 5},
		{5, 0, 5},
		{-12, 8, 4},
		{12, -8, 4},
		{-12, -8, 4},
		{12, 8, 4},
		{0, 0, 0},
		{-1, -1, 1},
		{7, 13, 1},
		{-7, 13, 1},
		{6, 15, 3},
		{-6, -15, 3},
	}
	for _, tc := range cases {
		got := gcdInt(tc.a, tc.b)
		if got != tc.want {
			t.Errorf("gcdInt(%d, %d) = %d, want %d", tc.a, tc.b, got, tc.want)
		}
		if got < 0 {
			t.Errorf("gcdInt(%d, %d) = %d, GCD must be non-negative", tc.a, tc.b, got)
		}
	}
}

func TestExtractIntMultipleOfBaseVar_Overflow(t *testing.T) {
	// A coefficient larger than int64 should return (0, false), not a truncated value
	huge := new(big.Int).SetUint64(^uint64(0)) // 2^64 - 1
	huge.Add(huge, big.NewInt(1))              // 2^64
	hugeRat := new(big.Rat).SetInt(huge)
	expr := &ast.BinaryExpr{
		Op:    ast.BinaryMul,
		Left:  &ast.NumberLiteral{Value: hugeRat},
		Right: &ast.Symbol{Name: "x"},
	}
	k, ok := extractIntMultipleOfBaseVar(expr, "x")
	if ok {
		t.Errorf("expected (0, false) for overflow coefficient, got (%d, true)", k)
	}

	// Normal case should still work
	expr2 := &ast.BinaryExpr{
		Op:    ast.BinaryMul,
		Left:  &ast.NumberLiteral{Value: big.NewRat(7, 1)},
		Right: &ast.Symbol{Name: "x"},
	}
	k2, ok2 := extractIntMultipleOfBaseVar(expr2, "x")
	if !ok2 || k2 != 7 {
		t.Errorf("expected (7, true), got (%d, %v)", k2, ok2)
	}

	// Reversed order: x * 3
	expr3 := &ast.BinaryExpr{
		Op:    ast.BinaryMul,
		Left:  &ast.Symbol{Name: "x"},
		Right: &ast.NumberLiteral{Value: big.NewRat(3, 1)},
	}
	k3, ok3 := extractIntMultipleOfBaseVar(expr3, "x")
	if !ok3 || k3 != 3 {
		t.Errorf("expected (3, true), got (%d, %v)", k3, ok3)
	}
}

func TestAbsInt_MinInt(t *testing.T) {
	// absInt(math.MinInt) must not overflow to math.MinInt
	got := absInt(math.MinInt)
	if got < 0 {
		t.Fatalf("absInt(math.MinInt) = %d, must be non-negative", got)
	}
	if got != math.MaxInt {
		t.Errorf("absInt(math.MinInt) = %d, want %d", got, math.MaxInt)
	}

	// Normal cases
	if absInt(5) != 5 {
		t.Error("absInt(5) should be 5")
	}
	if absInt(-5) != 5 {
		t.Error("absInt(-5) should be 5")
	}
	if absInt(0) != 0 {
		t.Error("absInt(0) should be 0")
	}
}
