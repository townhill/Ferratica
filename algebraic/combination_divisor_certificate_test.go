package algebraic

import (
	"testing"
	"time"
)

func TestCertifyCombinationDivisors_MixedCorpus(t *testing.T) {
	caseName := "independent mixed 2x3 sum [0 1]"
	basis, _, A, DPrime, den, Rz, D := mixedPieceSetup(t, caseName)
	latticeBundle, status, ok, err := CertifyCommonResidueLattice(Rz, 100000, 120*time.Second)
	if err != nil || !ok || latticeBundle == nil {
		t.Fatalf("common residue lattice: status=%q ok=%v err=%v", status, ok, err)
	}
	divisorBundle, status, ok, err := CertifyCombinationDivisors(latticeBundle, A, DPrime, den, nil, basis, D)
	if err != nil || !ok || divisorBundle == nil {
		t.Fatalf("combination divisors: status=%q ok=%v err=%v", status, ok, err)
	}
	cert := divisorBundle.Certificate
	if cert == nil {
		t.Fatalf("missing combination divisor certificate")
	}
	if cert.Status != CombinationDivisorStatusCertified {
		t.Fatalf("status=%q, want %q", cert.Status, CombinationDivisorStatusCertified)
	}
	if cert.Rank != latticeBundle.Lattice.Rank {
		t.Fatalf("rank=%d, want %d", cert.Rank, latticeBundle.Lattice.Rank)
	}
	if cert.CombinationCount != latticeBundle.Lattice.Rank {
		t.Fatalf("combination count=%d, want %d", cert.CombinationCount, latticeBundle.Lattice.Rank)
	}
	if cert.CrossOrbitCount == 0 {
		t.Fatalf("mixed corpus must certify at least one cross-orbit combination divisor")
	}
	if !cert.DegreeZeroChecked || !cert.ConjugateCountsChecked || !cert.PlacesOnCurveChecked ||
		!cert.IntegerCoordinatesChecked || !cert.OrbitSupportsChecked {
		t.Fatalf("certificate did not check all divisor invariants: %+v", cert)
	}
	if len(cert.SourceCitations) < 3 {
		t.Fatalf("expected Trager source citations, got %v", cert.SourceCitations)
	}
}
