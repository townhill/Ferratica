package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestNormSignOddDegree (Ferratica-qxtl) locks the field-norm sign for
// odd-degree radical extensions. For y^n = x the minimal polynomial is y^n - x,
// whose roots multiply to (-1)^n * (constant term) = (-1)^n*(-x) = (-1)^{n+1} x.
// So Norm(y) = x for odd n and -x for even n. The bug being guarded: computing
// the norm as Res(f.Rep, M) instead of Res(M, f.Rep) flipped the sign for odd n
// (cubic gave -x instead of x). Both NormGeneral and AlgebraicFunction.Norm must
// agree with the field-norm convention.
func TestNormSignOddDegree(t *testing.T) {
	xRat := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))

	for _, n := range []int{3, 5, 7} {
		// minimal poly y^n - x
		xPov := polynomial.NewPolyOverFieldVar("x")
		minConst := polynomial.NewRationalFunc(xPov.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
			Add(polynomial.NewPolyOverFieldConst(minConst))
		ext := NewAlgebraicExtension(minPoly, "x", "y")
		yElem := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)

		// Norm(y) = (-1)^{n+1} x = x for odd n.
		want := xRat // odd n
		if n%2 == 0 {
			want = xRat.Neg()
		}

		ng, err := NormGeneral(yElem)
		if err != nil {
			t.Fatalf("n=%d NormGeneral error: %v", n, err)
		}
		if !ng.Sub(want).IsZero() {
			t.Errorf("n=%d NormGeneral(y) = %v, want %v", n, ng, want)
		}

		nm, err := yElem.Norm()
		if err != nil {
			t.Fatalf("n=%d Norm() error: %v", n, err)
		}
		if !nm.Sub(want).IsZero() {
			t.Errorf("n=%d Norm(y) = %v, want %v", n, nm, want)
		}
	}
}
