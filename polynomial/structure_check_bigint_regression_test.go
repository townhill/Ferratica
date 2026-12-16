package polynomial

import (
	"math/big"
	"testing"
)

func TestRatIntegerInRange_RejectsNonInt64Values(t *testing.T) {
	huge := new(big.Int).Lsh(big.NewInt(1), 70) // 2^70 > int64
	n := new(big.Rat).SetInt(huge)

	if _, ok := ratIntegerInRange(n, -10, 10); ok {
		t.Fatalf("expected huge integer outside int64 to be rejected")
	}
}

func TestComputeTanMultipleAngle_RejectsNonInt64Rationals(t *testing.T) {
	huge := new(big.Int).Lsh(big.NewInt(1), 70)
	n := new(big.Rat).SetInt(huge)
	if got := ComputeTanMultipleAngle(n, "t"); got != nil {
		t.Fatalf("expected nil for non-int64 tan multiple-angle factor, got %v", got)
	}
}
