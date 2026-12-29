package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
)

func TestInverseAndSystemsOfNumbers(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	for _, n := range []int{1, 3, 8, 30} {
		A := randomRatios(r, n, n, 4)
		res, err := MatrixInverseExact(ratMatrixText(A))
		if err != nil {
			t.Fatalf("order %d: %v", n, err)
		}
		inverse := ratGrid(t, res.Matrix)
		for i := range A {
			for j := range A {
				sum := new(big.Rat)
				for k := range A {
					sum.Add(sum, new(big.Rat).Mul(A[i][k], inverse[k][j]))
				}
				if want := big.NewRat(int64(1-min(1, (i-j)*(i-j))), 1); sum.Cmp(want) != 0 {
					t.Fatalf("order %d: A*inverse has %s at (%d,%d)", n, sum, i, j)
				}
			}
		}
	}
	// 6 by 9 of rank 4.
	A := randomRatios(r, 6, 9, 3)
	for j := range 9 {
		A[4][j] = new(big.Rat).Add(A[0][j], A[1][j])
		A[5][j] = new(big.Rat).Sub(A[2][j], A[3][j])
	}
	null, err := MatrixNullspaceExact(ratMatrixText(A))
	if err != nil || null.Rank != 4 || len(null.Basis) != 5 {
		t.Fatalf("nullspace: %+v, %v", null, err)
	}
	reduced, err := MatrixRREFExact(ratMatrixText(A))
	if err != nil || reduced.Rank != 4 {
		t.Fatalf("rref: %+v, %v", reduced, err)
	}
	for _, v := range ratGrid(t, null.Basis) {
		for _, row := range append(A, ratGrid(t, reduced.Matrix)...) {
			sum := new(big.Rat)
			for k := range row {
				sum.Add(sum, new(big.Rat).Mul(row[k], v[k]))
			}
			if sum.Sign() != 0 {
				t.Fatalf("a row times a null vector is %s", sum)
			}
		}
	}
	if _, err := MatrixInverseExact("[[1,2,3],[4,5,6],[7,8,9]]"); err != ErrExactSingular {
		t.Errorf("a singular matrix gave %v", err)
	}
}

func ratGrid(t *testing.T, texts [][]string) [][]*big.Rat {
	t.Helper()
	out := make([][]*big.Rat, len(texts))
	for i, row := range texts {
		for _, text := range row {
			q, ok := evalNumericRatMust(text)
			if !ok {
				t.Fatalf("%q is no number", text)
			}
			out[i] = append(out[i], q)
		}
	}
	return out
}
