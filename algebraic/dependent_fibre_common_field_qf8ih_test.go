package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-qf8ih: y/((x^2+x+2)(x^2+3)) on y^3 = x^2+1 has the residue polynomial
// R_A*R_B with R_A = 10976 z^6 + 49 z^3 + 1 and R_B = 27648 z^6 + 1. The degree-36 field that
// splits R_A contains every root of R_B, but the tower factorization reported R_B irreducible
// over it and the common residue field was declined.

func qf8ihPoly(coeffs map[int]int64) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldZero()
	for e, c := range coeffs {
		p = p.Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(c, 1)), e))
	}
	return p
}

func TestCommonResidueLatticeDependentFibreQf8ih(t *testing.T) {
	rA := qf8ihPoly(map[int]int64{6: 10976, 3: 49, 0: 1})
	rB := qf8ihPoly(map[int]int64{6: 27648, 0: 1})
	for _, tc := range []struct {
		name                    string
		r                       *polynomial.PolyOverField
		dim, orbits, roots, rnk int
	}{
		{"R_A", rA, 36, 1, 6, 4},
		{"R_B", rB, 6, 1, 6, 2},
		// The product: the same field as R_A alone, and the ranks add (the B direction is
		// independent of the A fibres).
		{"R_A*R_B", rA.Mul(rB), 36, 2, 12, 6},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bundle, status, ok, err := CertifyCommonResidueLattice(tc.r, 100000, 0)
			if err != nil || !ok {
				t.Fatalf("status=%q ok=%v err=%v", status, ok, err)
			}
			c := bundle.Certificate
			if c.FieldDimension != tc.dim || c.OrbitCount != tc.orbits || c.RootCount != tc.roots || c.ResidueRank != tc.rnk {
				t.Fatalf("dim=%d orbits=%d roots=%d rank=%d, want %d/%d/%d/%d",
					c.FieldDimension, c.OrbitCount, c.RootCount, c.ResidueRank, tc.dim, tc.orbits, tc.roots, tc.rnk)
			}
			if !c.OrbitAssignmentChecked || !c.ReconstructionChecked || !c.DenominatorClearingChecked {
				t.Fatalf("exact checks not all recorded: %+v", c)
			}
		})
	}
}

// The integral is decided by the residue lattice of the full field; the A-only control keeps its
// verdict.
func TestDependentFibreRowIsProvedQf8ih(t *testing.T) {
	for _, expr := range []string{
		"(x^2+1)^(1/3)/((x^2+x+2)*(x^2+3))",
		"(x^2+1)^(1/3)/(x^2+x+2)",
	} {
		t.Run(expr, func(t *testing.T) {
			assertSinglePlaceLatticeRowProved(t, expr)
		})
	}
}
