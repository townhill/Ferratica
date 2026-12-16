package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestIntegerSmithNormalFormTracksUnimodularTransforms(t *testing.T) {
	A := mustBigIntMatrix(t, [][]int64{{2, 4}, {6, 8}})
	res, err := IntegerSmithNormalForm(A)
	if err != nil {
		t.Fatalf("IntegerSmithNormalForm returned error: %v", err)
	}
	assertBigIntMatrixEqual(t, res.DiagonalMatrix, [][]int64{{2, 0}, {0, 4}})
	if !bigIntMatricesEqual(multiplyBigIntMatrices(multiplyBigIntMatrices(res.LeftTransform, res.Original), res.RightTransform), res.DiagonalMatrix) {
		t.Fatalf("U*A*V verification failed: U=%s A=%s V=%s D=%s",
			formatBigIntMatrix(res.LeftTransform), formatBigIntMatrix(res.Original), formatBigIntMatrix(res.RightTransform), formatBigIntMatrix(res.DiagonalMatrix))
	}
	if got := formatAbelianGroup(res.Cokernel); got != "Z/2Z + Z/4Z" {
		t.Fatalf("unexpected cokernel: %s", got)
	}
}

func TestIntegerSmithNormalFormRepairsInvariantDivisibility(t *testing.T) {
	A := mustBigIntMatrix(t, [][]int64{{2, 0}, {0, 3}})
	res, err := IntegerSmithNormalForm(A)
	if err != nil {
		t.Fatalf("IntegerSmithNormalForm returned error: %v", err)
	}
	assertBigIntMatrixEqual(t, res.DiagonalMatrix, [][]int64{{1, 0}, {0, 6}})
	if got := formatBigIntList(res.InvariantFactors); got != "[1, 6]" {
		t.Fatalf("unexpected invariant factors: %s", got)
	}
	if got := formatAbelianGroup(res.Cokernel); got != "Z/6Z" {
		t.Fatalf("unexpected cokernel: %s", got)
	}
}

func TestIntegerSmithNormalFormRectangularKernelAndFreeCokernel(t *testing.T) {
	A := mustBigIntMatrix(t, [][]int64{{2, 0, 0}, {0, 6, 0}})
	res, err := IntegerSmithNormalForm(A)
	if err != nil {
		t.Fatalf("IntegerSmithNormalForm returned error: %v", err)
	}
	assertBigIntMatrixEqual(t, res.DiagonalMatrix, [][]int64{{2, 0, 0}, {0, 6, 0}})
	if res.Rank != 2 {
		t.Fatalf("rank = %d, want 2", res.Rank)
	}
	if len(res.KernelBasis) != 1 || len(res.KernelBasis[0]) != 3 {
		t.Fatalf("kernel basis = %s, want one vector in Z^3", formatBigIntMatrix(res.KernelBasis))
	}
	if got := formatAbelianGroup(res.Cokernel); got != "Z/2Z + Z/6Z" {
		t.Fatalf("unexpected cokernel: %s", got)
	}
}

func TestAbelianGroupDecompositionStringZeroRelations(t *testing.T) {
	got, err := AbelianGroupDecompositionString("[[0,0],[0,0]]")
	if err != nil {
		t.Fatalf("AbelianGroupDecompositionString returned error: %v", err)
	}
	if !strings.Contains(got, "group = Z^2") {
		t.Fatalf("unexpected zero-relation group output: %s", got)
	}
	if !strings.Contains(got, "free_rank = 2") {
		t.Fatalf("missing free rank in output: %s", got)
	}
}

func TestSmithNormalFormStringRejectsNonIntegerEntries(t *testing.T) {
	if _, err := SmithNormalFormString("[[1/2, 0], [0, 1]]"); err == nil {
		t.Fatalf("SmithNormalFormString accepted a non-integer matrix entry")
	}
	if _, err := SmithNormalFormString("[[a, 0], [0, 1]]"); err == nil {
		t.Fatalf("SmithNormalFormString accepted a symbolic matrix entry")
	}
}

func mustBigIntMatrix(t *testing.T, values [][]int64) [][]*big.Int {
	t.Helper()
	out := make([][]*big.Int, len(values))
	for i := range values {
		out[i] = make([]*big.Int, len(values[i]))
		for j := range values[i] {
			out[i][j] = big.NewInt(values[i][j])
		}
	}
	return out
}

func assertBigIntMatrixEqual(t *testing.T, got [][]*big.Int, want [][]int64) {
	t.Helper()
	expected := mustBigIntMatrix(t, want)
	if !bigIntMatricesEqual(got, expected) {
		t.Fatalf("matrix = %s, want %s", formatBigIntMatrix(got), formatBigIntMatrix(expected))
	}
}
