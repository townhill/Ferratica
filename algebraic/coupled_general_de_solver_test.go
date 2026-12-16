package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// residual returns D(h_i) + Σ A[i][j] h_j - G[i].
func residual(A [][]*polynomial.RationalFunc, G []*polynomial.RationalFunc, D *polynomial.DiffOperator, idx int, sol []*polynomial.RationalFunc) *polynomial.RationalFunc {
	if D == nil {
		return polynomial.NewRationalZero()
	}
	dh := D.DerivRationalFunc(sol[idx])
	sum := dh
	for j := 0; j < len(A[idx]); j++ {
		if A[idx][j] == nil || sol[j] == nil {
			continue
		}
		sum = sum.Add(A[idx][j].Mul(sol[j]))
	}
	if idx < len(G) && G[idx] != nil {
		sum = sum.Sub(G[idx])
	}
	return sum
}

func newDiffOpForX() *polynomial.DiffOperator {
	return &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}
}

func TestGeneralCoupledSystem_LowerTriangular2x2(t *testing.T) {
	// System:
	// D(h0) + 0*h0 + 0*h1 = 1
	// D(h1) + 1*h0         = 0
	// Expect particular solution h0 = x, h1 = -x^2/2.
	A := [][]*polynomial.RationalFunc{
		{polynomial.NewRationalZero(), polynomial.NewRationalZero()},
		{polynomial.NewRationalOne(), polynomial.NewRationalZero()},
	}
	G := []*polynomial.RationalFunc{
		polynomial.NewRationalOne(),
		polynomial.NewRationalZero(),
	}
	D := newDiffOpForX()

	sys := &GeneralCoupledSystem{
		N:       2,
		A:       A,
		G:       G,
		D:       D,
		BaseVar: "x",
	}

	sol, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(sol) != 2 {
		t.Fatalf("expected 2 solutions, got %d", len(sol))
	}

	for i := 0; i < 2; i++ {
		if !residual(A, G, D, i, sol).IsZero() {
			t.Fatalf("residual not zero for component %d: %v", i, residual(A, G, D, i, sol))
		}
	}
}

func TestGeneralCoupledSystem_Full3x3Chain(t *testing.T) {
	// System:
	// D(h0)                 = 0
	// D(h1) + h0            = 1
	// D(h2) + 2*h1          = x
	// A is neither diagonal nor upper-triangular (has sub-diagonal couplings).
	zero := polynomial.NewRationalZero()
	one := polynomial.NewRationalOne()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	xPoly := polynomial.NewPolyVar("x")
	xRat := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))

	A := [][]*polynomial.RationalFunc{
		{zero, zero, zero},
		{one, zero, zero},
		{zero, two, zero},
	}
	G := []*polynomial.RationalFunc{
		zero,
		one,
		xRat,
	}

	D := newDiffOpForX()
	sys := &GeneralCoupledSystem{
		N:       3,
		A:       A,
		G:       G,
		D:       D,
		BaseVar: "x",
	}

	sol, err := sys.Solve()
	if err != nil {
		t.Fatalf("Solve failed: %v", err)
	}
	if len(sol) != 3 {
		t.Fatalf("expected 3 solutions, got %d", len(sol))
	}

	for i := 0; i < 3; i++ {
		if !residual(A, G, D, i, sol).IsZero() {
			t.Fatalf("residual not zero for component %d: %v", i, residual(A, G, D, i, sol))
		}
	}
}
