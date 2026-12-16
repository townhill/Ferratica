package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestGeneralCoupledSystem_BuildMatrix_DiagonalQuadratic(t *testing.T) {
	// Minimal polynomial: y^2 + x = 0  => y' = -Mx/My = -1/(2y)
	// Using y^2 = -x, 1/y = -y/x, so y' = y/(2x) and A[1][1] = 1/(2x).
	x := polynomial.NewPolyOverFieldVar("x")
	min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(min, "x", "y")

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	sys := &GeneralCoupledSystem{
		N:       min.Degree(),
		Ext:     ext,
		D:       D,
		BaseVar: ext.BaseVar,
	}

	if err := sys.BuildMatrix(); err != nil {
		t.Fatalf("BuildMatrix failed: %v", err)
	}

	if len(sys.A) != 2 || len(sys.A[0]) != 2 {
		t.Fatalf("unexpected matrix dimensions")
	}

	got := sys.A[1][1]
	if got == nil || got.IsZero() {
		t.Fatalf("expected A[1][1] to be non-zero")
	}
}
