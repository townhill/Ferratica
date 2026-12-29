package algebraic

import (
	"testing"
	"time"

	"ferratica/polynomial"
)

// Trager Ch.5 §5.4 at a prime of degree 2: on y^3 = (x^2+1)*(x^2+2)^2 the places over x^2+2 have e = 3 and
// ord(y) = 2, so y and y^2 have no residue there; the y^0 summand G/D dx has residue zero exactly where G/D
// has no pole.
func TestBranchPrimeZeroResidue(t *testing.T) {
	x2p1, x2p2 := reTestPoly(1, 0, 1), reTestPoly(2, 0, 1)
	cubic := reTestExt(3, reTestRF(x2p1.Mul(x2p2).Mul(x2p2)))   // y^3 = (x^2+1)(x^2+2)^2
	quartic := reTestExt(4, reTestRF(x2p1.Mul(x2p2).Mul(x2p2))) // y^4: e = 2 at x^2+2, ord(y) = 1
	xm5 := reTestPoly(-5, 1)
	D := x2p2.Mul(xm5)
	elem := func(ext *AlgebraicExtension, constant *polynomial.RationalFunc, powers ...int) *AlgebraicFunction {
		a := reTestElem(ext, constant, 0)
		for _, i := range powers {
			a = a.Add(reTestElem(ext, polynomial.NewRationalOne(), i))
		}
		return a
	}
	zero := polynomial.NewRationalZero()
	x := reTestRF(reTestPoly(0, 1))
	for _, tc := range []struct {
		name  string
		A     *AlgebraicFunction
		prime *polynomial.PolyOverField
		want  bool
	}{
		{"y + y^2", elem(cubic, zero, 1, 2), x2p2, true},
		{"x*(x^2+2) + y: G/D regular", elem(cubic, x.Mul(reTestRF(x2p2)), 1), x2p2, true},
		{"x + y: G/D has a pole", elem(cubic, x, 1), x2p2, false},
		{"x^2+3 does not divide the radicand", elem(cubic, zero, 1), reTestPoly(3, 0, 1), false},
		{"(x^2+1)(x^2+2): mixed multiplicities", elem(cubic, zero, 1), x2p1.Mul(x2p2), false},
		{"(x^2+2)^2 is not squarefree", elem(cubic, zero, 1), x2p2.Mul(x2p2), false},
		{"y^4: y has no residue", elem(quartic, zero, 1, 3), x2p2, true},
		{"y^4: y^2 can have one", elem(quartic, zero, 1, 2), x2p2, false},
		{"y^4 over x^2+1: e = 4, ord(y) = 1", elem(quartic, zero, 1, 2, 3), x2p1, true},
	} {
		if got := branchPrimeHasProvablyZeroResidue(tc.A, tc.A.Extension, tc.prime, D); got != tc.want {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.want)
		}
	}
}

// Ferratica-5ig78: the residue-z divisor search over K = Q[z]/(P) (kResidueBranchBlocks) skips a
// branch prime with provably zero residue instead of stopping at A's power-basis pole there. On the model
// W^3 = (x^2+1)(x^2+2)^2 the orbit 4z^2+1 lives over a degree-10 prime, and the argument x·W + 2z·(x^2+2)
// also vanishes at the place over x^2+2, where the orbit's residues cancel.
func TestOrbitOverANonlinearPrimeSkipsZeroResidueBranchPrimes(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"atan(x*((x^2+1)/(x^2+2))^(1/3))",
		"atan(x*((x^2+1)/(x^2+3))^(1/3))",
		"atan(x*((x+1)/(x+2))^(1/3))",
		"atan(x*((x^2+1)/(x^2+2))^(2/3))",
		"log(1+x*((x^2+1)/(x^2+2))^(1/3))",
		"2*atan(x*((x^2+1)/(x^2+2))^(1/3))+x",
	)
}
