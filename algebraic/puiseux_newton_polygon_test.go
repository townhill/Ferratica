package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// y^2 - x^3 = 0 has support (i,j): (3,0) and (0,2); lower hull slope -2/3.
func TestNewtonPolygon_Cusp(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	constTerm := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(-1, 1))))
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	F := y2.Add(constTerm)

	np := ComputeNewtonPolygon(F, "x", "y")
	if np == nil || len(np.Edges) == 0 {
		t.Fatalf("expected at least one edge")
	}
	edge := np.Edges[0]
	if edge.Slope == nil || edge.Slope.Num().Cmp(big.NewInt(-2)) != 0 || edge.Slope.Denom().Cmp(big.NewInt(3)) != 0 {
		t.Fatalf("expected slope -2/3, got %v", edge.Slope)
	}
}
