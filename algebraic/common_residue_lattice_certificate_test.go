package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func TestCertifyCommonResidueLattice_DisjointQuadraticOrbits(t *testing.T) {
	R := crfZSqMinus(2).Mul(crfZSqMinus(3))
	bundle, status, ok, err := CertifyCommonResidueLattice(R, 200, 0)
	if err != nil || !ok {
		t.Fatalf("certificate failed: status=%q ok=%v err=%v", status, ok, err)
	}
	if status != CommonResidueLatticeStatusCertified {
		t.Fatalf("status=%q, want %q", status, CommonResidueLatticeStatusCertified)
	}
	cert := bundle.Certificate
	if cert.FieldDimension != 4 || cert.OrbitCount != 2 || cert.RootCount != 4 || cert.ResidueRank != 2 {
		t.Fatalf("unexpected certificate shape: dim=%d orbits=%d roots=%d rank=%d",
			cert.FieldDimension, cert.OrbitCount, cert.RootCount, cert.ResidueRank)
	}
	if !cert.OrbitAssignmentChecked || !cert.ReconstructionChecked || !cert.DenominatorClearingChecked {
		t.Fatalf("certificate did not record all exact checks: %+v", cert)
	}
	if len(cert.OrbitDegrees) != 2 || cert.OrbitDegrees[0] != 2 || cert.OrbitDegrees[1] != 2 {
		t.Fatalf("orbit degrees = %v, want [2 2]", cert.OrbitDegrees)
	}
	if len(cert.OrbitRootCounts) != 2 || cert.OrbitRootCounts[0] != 2 || cert.OrbitRootCounts[1] != 2 {
		t.Fatalf("orbit root counts = %v, want [2 2]", cert.OrbitRootCounts)
	}
	if len(cert.SourceCitations) == 0 {
		t.Fatalf("certificate must carry source citations")
	}
}

func TestCertifyCommonResidueLattice_DependentQuadraticOrbits(t *testing.T) {
	R := crfZSqMinus(2).Mul(crfZSqMinus(8))
	bundle, status, ok, err := CertifyCommonResidueLattice(R, 200, 0)
	if err != nil || !ok {
		t.Fatalf("certificate failed: status=%q ok=%v err=%v", status, ok, err)
	}
	cert := bundle.Certificate
	if cert.FieldDimension != 2 {
		t.Fatalf("field dimension = %d, want 2", cert.FieldDimension)
	}
	if cert.ResidueRank != 1 {
		t.Fatalf("residue rank = %d, want 1 for Q·sqrt(2)", cert.ResidueRank)
	}
	if len(bundle.Lattice.Scale) != 1 || bundle.Lattice.Scale[0].Sign() <= 0 {
		t.Fatalf("invalid lattice scale: %v", bundle.Lattice.Scale)
	}

	foundCrossOrbitDependency := false
	for a := range bundle.Field.Roots {
		for b := range bundle.Field.Roots {
			if bundle.Field.Roots[a].OrbitIndex == bundle.Field.Roots[b].OrbitIndex {
				continue
			}
			coeffs := zeroCoeffs(len(bundle.Field.Roots))
			coeffs[a] = big.NewRat(1, 1)
			coeffs[b] = big.NewRat(-2, 1)
			if bundle.Field.IsZeroResidueForm(coeffs) {
				foundCrossOrbitDependency = true
			}
		}
	}
	if !foundCrossOrbitDependency {
		t.Fatalf("expected exact cross-orbit dependency between sqrt(2) and 2*sqrt(2)")
	}
}

func TestCertifyCommonResidueLattice_CommonFieldBudgetDecline(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	R := polynomial.NewPolyOverFieldMonomial("z", one, 5).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(7, 1))))
	bundle, status, ok, err := CertifyCommonResidueLattice(R, 8, 0)
	if err != nil {
		t.Fatalf("budget decline must not error: %v", err)
	}
	if ok || bundle != nil {
		t.Fatalf("expected budget decline, got ok=%v bundle=%v", ok, bundle)
	}
	if status != CommonResidueLatticeStatusUnsupportedCommonField {
		t.Fatalf("status=%q, want %q", status, CommonResidueLatticeStatusUnsupportedCommonField)
	}
}
