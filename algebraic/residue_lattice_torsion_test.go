package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// TestPhaseE_MixedCorpusNonElementary is the end-to-end residue-lattice certificate on the mixed
// 2x3 corpus: build the common residue field (B/B′), the exact residue ℚ-lattice (C), the
// combination divisors (D), then certify a cross-orbit C_j non-torsion via compatible finite-field
// reduction and the two-prime order-incompatibility test (E). These are exactly the R1 item-2
// pieces the per-orbit certificate could only decline (shared-ramification disjointness gate).
func TestPhaseE_MixedCorpusNonElementary(t *testing.T) {
	for _, caseName := range []string{
		"independent mixed 2x3 sum [0 1]",
		"independent mixed 2x3 sum [0 2]",
	} {
		t.Run(caseName, func(t *testing.T) {
			basis, _, A, DPrime, den, Rz, D := mixedPieceSetup(t, caseName)
			crf, ok, err := BuildCommonResidueField(Rz, 100000, 120*time.Second)
			if !ok || err != nil {
				t.Fatalf("common field: ok=%v err=%v", ok, err)
			}
			lat, err := crf.ResidueLattice()
			if err != nil {
				t.Fatalf("lattice: %v", err)
			}
			sys, ok, err := BuildCombinationDivisors(crf, lat, A, DPrime, den, nil, basis, D)
			if !ok || err != nil {
				t.Fatalf("combination divisors: ok=%v err=%v", ok, err)
			}
			cert, ok := CertifyMixedResidueLatticeNonTorsion(crf, lat, sys, basis)
			if !ok || cert == nil {
				t.Fatalf("expected a non-elementary certificate for %s", caseName)
			}
			if cert.Status != "non_elementary" {
				t.Errorf("status = %q, want non_elementary", cert.Status)
			}
			if !cert.CrossOrbit {
				t.Errorf("the certified C_%d should be cross-orbit (the Schultz coupling)", cert.Direction)
			}
			// The two-prime evidence must be a genuine incompatibility.
			if !twoPrimeOrdersForceNonTorsion(cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ) {
				t.Errorf("certificate orders %d@%d, %d@%d are not actually incompatible",
					cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ)
			}
			t.Logf("%s: NON-ELEMENTARY via C_%d (cross-orbit) — ord %d at %d vs %d at %d",
				caseName, cert.Direction, cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ)
		})
	}
}

func TestTryMixedResidueLatticeCertificate_CommonFieldBudgetDecline(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	R := polynomial.NewPolyOverFieldMonomial("z", one, 5).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(7, 1))))
	cert, terms, status, ok := TryMixedResidueLatticeCertificate(R, nil, nil, nil, nil, nil, nil, 0)
	if ok || cert != nil || len(terms) != 0 {
		t.Fatalf("expected common-field budget decline, got ok=%v cert=%v terms=%d", ok, cert, len(terms))
	}
	if status != CommonResidueLatticeStatusUnsupportedCommonField {
		t.Fatalf("status=%q, want %q", status, CommonResidueLatticeStatusUnsupportedCommonField)
	}
}

func TestMixedResidueLatticeOutcomePreservesElementaryCertificateReason(t *testing.T) {
	cert := &ElementaryGeneratorCertificate{
		Status:                    ElementaryGeneratorStatusCertified,
		GeneratorCount:            2,
		GeneratorsDivisorVerified: true,
	}
	out := MixedResidueLatticeOutcome{
		ElementaryCertificate: cert,
		Status:                ElementaryGeneratorStatusCertified,
	}
	if out.OK {
		t.Fatal("unsupported native emission outcome must remain a decline, not a certified primitive")
	}
	reason := elementaryGeneratorUnsupportedReason(out.ElementaryCertificate)
	if !strings.Contains(reason, "2 Miller generator(s)") {
		t.Fatalf("reason did not preserve generator certificate evidence: %q", reason)
	}
}

func TestNonElementaryErrorPreservesMixedResidueCertificate(t *testing.T) {
	cert := &MixedResidueCertificate{
		Status:      "non_elementary",
		Direction:   1,
		CrossOrbit:  true,
		PrimeP:      157,
		PrimeQ:      163,
		OrderP:      3,
		OrderQ:      5,
		Description: "incompatible good-reduction orders",
	}
	err := error(&NonElementaryLogPartError{
		Reason:                  "certified_non_elementary_mixed_residue_lattice: incompatible good-reduction orders",
		Status:                  "certified_non_elementary_mixed_residue_lattice",
		MixedResidueCertificate: cert,
	})
	if !errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatal("mixed residue non-elementary error must match ErrNonElementaryLogPart")
	}
	if errors.Is(err, ErrElementaryGeneratorUnsupported) {
		t.Fatal("mixed residue non-elementary error must not match elementary-unsupported")
	}
	var nonElem *NonElementaryLogPartError
	if !errors.As(err, &nonElem) {
		t.Fatal("mixed residue non-elementary error should preserve the structured error type")
	}
	if nonElem.MixedResidueCertificate != cert {
		t.Fatal("mixed residue non-elementary error dropped the proof certificate")
	}
	if nonElem.Status != "certified_non_elementary_mixed_residue_lattice" {
		t.Fatalf("status = %q, want certified_non_elementary_mixed_residue_lattice", nonElem.Status)
	}
}

// TestPhaseE_NeverReportsElementaryFromCompatibleOrders guards the soundness rule: compatible
// finite-field orders alone must never produce a verdict — the two-prime test returns false (no
// certificate) whenever a common finite torsion order exists.
func TestPhaseE_NeverReportsElementaryFromCompatibleOrders(t *testing.T) {
	// Orders consistent with a common torsion order N must not certify. (At a prime p, a torsion
	// point's order is the prime-to-p part of N; only the p-part can be lost under reduction.)
	cases := [][4]int64{
		{6, 157, 6, 163}, // N=6, neither 157 nor 163 divides 6
		{3, 2, 6, 5},     // N=6: at p=2 the factor 2 is lost (ord 3), at q=5 full ord 6
		{6, 5, 6, 7},     // N=6
	}
	for _, c := range cases {
		if twoPrimeOrdersForceNonTorsion(c[0], c[1], c[2], c[3]) {
			t.Errorf("compatible orders %d@%d, %d@%d must NOT certify non-torsion", c[0], c[1], c[2], c[3])
		}
	}
}
