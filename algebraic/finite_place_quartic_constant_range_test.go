package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestQuarticRadicandConstantRejectsInt64Overflow pins the Codex finding on PR #232: the constant A of
// y^2 = x^4 + A feeds every good-reduction order as an int64, and Num().Int64() wrapped 2^64+1 to 1, so a
// proof for y^2 = x^4 + 2^64 + 1 was computed on y^2 = x^4 + 1. A constant outside int64 must decline.
func TestQuarticRadicandConstantRejectsInt64Overflow(t *testing.T) {
	x4 := affSingXPow(4)
	withConst := func(a *big.Int) *AlgebraicExtension {
		return affSingSqrtExt(x4.Add(polynomial.NewPolyConst(new(big.Rat).SetInt(a))))
	}
	two64 := new(big.Int).Lsh(big.NewInt(1), 64)
	for name, a := range map[string]*big.Int{
		"2^64+1":   new(big.Int).Add(two64, big.NewInt(1)),
		"2^63":     new(big.Int).Lsh(big.NewInt(1), 63),
		"-2^63-1":  new(big.Int).Sub(new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 63)), big.NewInt(1)),
		"10^30+17": new(big.Int).Add(new(big.Int).Exp(big.NewInt(10), big.NewInt(30), nil), big.NewInt(17)),
	} {
		if got, ok := quarticRadicandConstant(withConst(a)); ok {
			t.Errorf("%s: accepted as %d, want a decline", name, got)
		}
	}
	// In range, the constant is read exactly, including the int64 extremes.
	for _, a := range []int64{1, -3, 1<<63 - 1, -1 << 63} {
		if got, ok := quarticRadicandConstant(withConst(big.NewInt(a))); !ok || got != a {
			t.Errorf("A = %d: got (%d, %v), want (%d, true)", a, got, ok, a)
		}
	}
}
