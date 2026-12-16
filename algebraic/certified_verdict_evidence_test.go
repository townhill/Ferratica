package algebraic

import (
	"math/big"
	"reflect"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the single evidence rule (NonElementaryCertificate.provesNonElementary) that decides
// whether a non-elementary result from the core is a PROOF. The polynomial bridge
// (certifiedNonElementaryReason / certifiedNonElementarySemantics) and the trace label
// (traceAlgebraicOutcome) both read it. Before Ferratica-5qyf's follow-up they disagreed:
// the trace said "Certified verdict" for any result with a Reason, while the bridge reported
// undecided unless a typed certificate was attached. So
//   - x/((x+1)·√(1+x⁴)) showed "Certified verdict" for a decline (the remainder after an
//     unverified candidate log term did not close), and
//   - x/((10+x³+6√3)·√(1+x⁴)), proved non-elementary by the finite-place orbit certificate, was
//     reported undecided, because that certificate travelled only as a reason string.

// declineReason is the reason the degree-2 completion site records when no completion closes the
// remainder: a decline, not a verdict.
const declineReason = "undecided: the remainder after logarithmic derivative subtraction was not shown exact in the algebraic field"

func testFinitePlaceOrbitCertificate() *FinitePlaceOrbitCertificate {
	return &FinitePlaceOrbitCertificate{
		OrbitDegree:        2,
		IsolationPrime:     13,
		IsolationConstRoot: 4,
		PrimeP:             23,
		PrimeQ:             59,
		OrdersP:            []int64{6},
		OrdersQ:            []int64{10},
		RadicandConst:      1,
		Description:        "test certificate",
	}
}

func nonElementaryResult(cert *NonElementaryCertificate) *IntegrationResult {
	return &IntegrationResult{IsElementary: false, Certificate: cert}
}

func TestCertifiedVerdictEvidence_ReasonAloneIsNotAProof(t *testing.T) {
	for _, reason := range []string{
		declineReason,
		"no logarithmic terms found for non-zero reduced remainder",
		"residue polynomial has parameter-dependent (non-constant) coefficients; rational-root log part is not supported",
		// A proof-sounding reason string with no typed certificate behind it is still not a proof.
		"certified_non_elementary_mixed_residue_lattice: residue orbit ... is NON-torsion",
	} {
		res := nonElementaryResult(&NonElementaryCertificate{Reason: reason})
		if got := certifiedNonElementaryReason(res); got != "" {
			t.Errorf("reason-only certificate %q crossed the bridge as proved reason %q", reason, got)
		}
		if got := certifiedNonElementarySemantics(res); got != "" {
			t.Errorf("reason-only certificate %q crossed the bridge with semantics %q", reason, got)
		}
	}
	if got := certifiedNonElementaryReason(nonElementaryResult(nil)); got != "" {
		t.Errorf("nil certificate gave reason %q", got)
	}
	elementary := &IntegrationResult{IsElementary: true, Certificate: &NonElementaryCertificate{
		Reason: "stale", FinitePlaceOrbitNonTorsion: testFinitePlaceOrbitCertificate()}}
	if got := certifiedNonElementaryReason(elementary); got != "" {
		t.Errorf("elementary result gave non-elementary reason %q", got)
	}
}

func TestCertifiedVerdictEvidence_EachTypedProofCrossesTheBridge(t *testing.T) {
	cases := map[string]*NonElementaryCertificate{
		"finite-place orbit non-torsion": {FinitePlaceOrbitNonTorsion: testFinitePlaceOrbitCertificate()},
		"first/second-kind obstruction":  {FirstSecondKindObstruction: &FirstSecondKindObstructionCertificate{}},
		"infinity divisor non-torsion":   {InfinityNonTorsion: &InfinityDivisorNonTorsionCertificate{}},
		"hyperelliptic infinity divisor": {HyperellipticInfinityDivisor: &HyperellipticInfinityDivisorCertificate{}},
		"holomorphic remainder":          {HolomorphicRemainder: &HolomorphicRemainderCertificate{}},
		"residue lattice non-torsion": {ResidueLatticeNonTorsion: &MixedResidueCertificate{
			Status: "non_elementary", Proof: ResidueDivisorProofFullDivisor}},
		"quadratic torsion log part": {QuadraticTorsionLogPart: &QuadraticTorsionLogPartCertificate{}},
		"mixed resultant criterion":  {MixedResultantCriterion: &MixedResultantCriterionCertificate{}},
	}
	for name, cert := range cases {
		cert.Reason = "proof: " + name
		res := nonElementaryResult(cert)
		if got := certifiedNonElementaryReason(res); got != cert.Reason {
			t.Errorf("%s: bridge reason %q, want %q", name, got, cert.Reason)
		}
		if got := certifiedNonElementarySemantics(res); got != polynomial.IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: bridge semantics %q, want %q", name, got, polynomial.IntegrationSemanticProvedNonElementary)
		}
	}
}

// TestCertifiedVerdictEvidence_EveryCertificateFieldIsClassified is a reflection guard. Every
// pointer field of NonElementaryCertificate is either typed proof evidence (provesNonElementary
// must accept it alone) or listed below as data that proves nothing on its own. A new certificate
// field therefore fails here until someone decides which it is, instead of silently becoming a
// proof the bridge drops (the bug this file pins) or a proof the trace labels without one.
func TestCertifiedVerdictEvidence_EveryCertificateFieldIsClassified(t *testing.T) {
	notProofs := map[string]bool{
		"AlgebraicPart":      true,
		"Remainder":          true,
		"FirstKindRemainder": true,
		"Decomposition":      true,
		// Set only next to FirstSecondKindObstruction; it classifies a proved verdict.
		"AbelianClassification": true,
	}
	// Fields that carry another certificate and prove exactly when it does: the zero value proves
	// nothing, a proving nested certificate does (TestYDegreeComponentProofCrossesTheBridge).
	nestedProofs := map[string]bool{
		"YDegreeComponent": true,
	}
	typ := reflect.TypeOf(NonElementaryCertificate{})
	for i := 0; i < typ.NumField(); i++ {
		f := typ.Field(i)
		if f.Type.Kind() != reflect.Ptr || f.Type.Elem().Kind() != reflect.Struct {
			continue
		}
		if nestedProofs[f.Name] {
			var cert NonElementaryCertificate
			reflect.ValueOf(&cert).Elem().Field(i).Set(reflect.New(f.Type.Elem()))
			if cert.provesNonElementary() {
				t.Errorf("field %s proves non-elementarity with no nested proof", f.Name)
			}
			continue
		}
		var cert NonElementaryCertificate
		reflect.ValueOf(&cert).Elem().Field(i).Set(reflect.New(f.Type.Elem()))
		proves := cert.provesNonElementary()
		switch {
		case notProofs[f.Name] && proves:
			t.Errorf("field %s is listed as not a proof but provesNonElementary accepts it", f.Name)
		case !notProofs[f.Name] && !proves:
			t.Errorf("field %s (%s) is neither accepted by provesNonElementary nor listed as not a proof", f.Name, f.Type)
		}
	}
}

func TestCertifiedVerdictEvidence_TraceLabelFollowsTheProof(t *testing.T) {
	t.Run("decline is labelled undecided", func(t *testing.T) {
		tr := &holoTraceCollector{}
		traceAlgebraicOutcome(tr, nonElementaryResult(&NonElementaryCertificate{Reason: declineReason}), nil)
		if v := tr.find("Certified verdict"); v != "" {
			t.Fatalf("a decline was traced as a certified verdict: %q", v)
		}
		if v := tr.find("Undecided (no certificate)|" + declineReason); v == "" {
			t.Fatalf("the decline's reason was not traced as undecided: %v", tr.steps)
		}
	})
	t.Run("finite-place proof is labelled certified with its witness", func(t *testing.T) {
		tr := &holoTraceCollector{}
		cert := &NonElementaryCertificate{
			Reason:                     "certified_non_elementary_mixed_residue_lattice: test",
			FinitePlaceOrbitNonTorsion: testFinitePlaceOrbitCertificate(),
		}
		traceAlgebraicOutcome(tr, nonElementaryResult(cert), nil)
		if v := tr.find("Certified verdict|" + cert.Reason); v == "" {
			t.Fatalf("the proof was not traced as a certified verdict: %v", tr.steps)
		}
		w := tr.find("Good-reduction witness|")
		if !strings.Contains(w, "Jac(F_23)") || !strings.Contains(w, "Jac(F_59)") || !strings.Contains(w, "p = 13") {
			t.Fatalf("the witness step lacks the orders or the isolation prime: %q", w)
		}
		if v := tr.find("Undecided"); v != "" {
			t.Fatalf("a proof was also traced as undecided: %q", v)
		}
	})
}

// TestCertifiedVerdictEvidence_OnlyAuditedProofsAreAttached pins attachTypedLogPartProof against the
// audit (docs/reviews/2026-10-19-log-part-certificate-audit.md). The finite-place certificate and a
// residue-lattice certificate whose Proof names one of the audited arguments travel; everything else
// on a NonElementaryLogPartError stays a decline.
func TestCertifiedVerdictEvidence_OnlyAuditedProofsAreAttached(t *testing.T) {
	build := func() *IntegrationResult {
		return nonElementaryResult(&NonElementaryCertificate{Reason: "from the log part"})
	}
	fc := testFinitePlaceOrbitCertificate()

	res := build()
	attachTypedLogPartProof(res, &NonElementaryLogPartError{
		Reason:                  "certified_non_elementary_mixed_residue_lattice: test",
		Status:                  "certified_non_elementary_finite_place_nontorsion",
		MixedResidueCertificate: &MixedResidueCertificate{Status: "non_elementary", FinitePlaceOrbit: fc},
	})
	if res.Certificate.FinitePlaceOrbitNonTorsion != fc || res.Certificate.ResidueLatticeNonTorsion != nil ||
		!res.Certificate.provesNonElementary() {
		t.Fatalf("the finite-place certificate was not attached as itself: %+v", res.Certificate)
	}

	for _, proof := range []ResidueDivisorProof{
		ResidueDivisorProofSinglePlaceLattice,
		ResidueDivisorProofFullDivisor,
		ResidueDivisorProofParametricSpecialization,
	} {
		mc := &MixedResidueCertificate{Status: "non_elementary", PrimeP: 7, PrimeQ: 13, OrderP: 3, OrderQ: 5, Proof: proof}
		res := build()
		attachTypedLogPartProof(res, &NonElementaryLogPartError{
			Status: "certified_non_elementary_mixed_residue_lattice", MixedResidueCertificate: mc})
		if res.Certificate.ResidueLatticeNonTorsion != mc || !res.Certificate.provesNonElementary() {
			t.Errorf("%s: the audited residue-lattice proof was not attached: %+v", proof, res.Certificate)
		}
		if got := certifiedNonElementarySemantics(res); got != polynomial.IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: bridge semantics %q, want proved", proof, got)
		}
	}

	// The mixed resultant criterion (Bronstein 1990 Prop 2.9) travels as itself.
	rc := &MixedResultantCriterionCertificate{Description: "test"}
	res = build()
	attachTypedLogPartProof(res, &NonElementaryLogPartError{
		Status: "certified_non_elementary_mixed_resultant_criterion", MixedResultantCertificate: rc})
	if res.Certificate.MixedResultantCriterion != rc || !res.Certificate.provesNonElementary() {
		t.Fatalf("the mixed resultant criterion was not attached as itself: %+v", res.Certificate)
	}

	// Typed evidence that is not a proof, and a typed decline, carry nothing to attach.
	for name, logErr := range map[string]*NonElementaryLogPartError{
		"lattice certificate without a proof argument": {MixedResidueCertificate: &MixedResidueCertificate{Status: "non_elementary"}},
		"lattice certificate with an unknown argument": {MixedResidueCertificate: &MixedResidueCertificate{
			Status: "non_elementary", Proof: ResidueDivisorProof("guessed")}},
		"proof argument on a non-verdict status": {MixedResidueCertificate: &MixedResidueCertificate{
			Status: "", Proof: ResidueDivisorProofFullDivisor}},
		"isolated-orbit non-torsion certificate": {NonTorsionCertificate: &NonTorsionCertificate{}},
		"traceless-orbit non-torsion certificate with a lattice decline": {
			NonTorsionCertificate:   &NonTorsionCertificate{FactorDeg: 6},
			MixedResidueCertificate: &MixedResidueCertificate{Status: "non_elementary"}},
		"typed decline": {Reason: "residue polynomial has parameter-dependent (non-constant) coefficients; rational-root log part is not supported"},
		"nil error":     nil,
	} {
		res := build()
		attachTypedLogPartProof(res, logErr)
		if res.Certificate.provesNonElementary() {
			t.Errorf("%s: became a proof: %+v", name, res.Certificate)
		}
	}
}

// TestCertifiedVerdictEvidence_RamifiedClassLosesTheLatticeProof pins the r > 1 rule of
// resolveMixedResidueLatticeOutcome: the pipeline then read every unramified place through r·A, not
// the integrand's A, so the certificate stays a typed decline. The cached input must not change.
func TestCertifiedVerdictEvidence_RamifiedClassLosesTheLatticeProof(t *testing.T) {
	in := &MixedResidueCertificate{Status: "non_elementary", Proof: ResidueDivisorProofFullDivisor}
	if got := latticeCertificateForRamificationClass(in, 1); got != in || !got.provesNonElementary() {
		t.Fatalf("r = 1 must keep the proof: %+v", got)
	}
	got := latticeCertificateForRamificationClass(in, 3)
	if got == in || got.Proof != "" || got.provesNonElementary() || got.Status != "non_elementary" {
		t.Fatalf("r = 3 must return an unmarked copy: %+v", got)
	}
	if in.Proof != ResidueDivisorProofFullDivisor {
		t.Fatalf("the input certificate was modified: %+v", in)
	}
	if latticeCertificateForRamificationClass(nil, 3) != nil {
		t.Fatalf("nil must stay nil")
	}
	// r = 0: the class was not positively identified (Codex review of PR #239), so the proof goes too.
	got = latticeCertificateForRamificationClass(in, 0)
	if got == in || got.Proof != "" || got.provesNonElementary() || got.Status != "non_elementary" {
		t.Fatalf("an unidentified class (r = 0) must return an unmarked copy: %+v", got)
	}
	if in.Proof != ResidueDivisorProofFullDivisor {
		t.Fatalf("the input certificate was modified: %+v", in)
	}
}

// TestCertifiedVerdictEvidence_LatticeClassNeedsPositiveIdentification pins latticeRamificationClass:
// forFactor answers 1 both for a known unramified orbit and for one it cannot attribute, and only
// the first may carry a lattice proof. A factor dividing the parts of two ramification classes is
// unattributable and gets 0, while forFactor still answers 1 for the eq (4.10) numerator.
func TestCertifiedVerdictEvidence_LatticeClassNeedsPositiveIdentification(t *testing.T) {
	z := polynomial.NewPolyOverFieldVar("z")
	lin := func(c int64) *polynomial.PolyOverField {
		return z.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c, 1))))
	}
	g, h, k := lin(2), lin(3), lin(5)
	mixed := &residueRamificationParts{parts: map[int]*polynomial.PolyOverField{1: g.Mul(h), 2: g.Mul(k)}}
	if r := latticeRamificationClass(mixed, g); r != 0 {
		t.Fatalf("a factor shared by classes 1 and 2 got lattice class %d, want 0", r)
	}
	if r := mixed.forFactor(g); r != 1 {
		t.Fatalf("forFactor's numerator class for the shared factor = %d, want 1 (Trager's behaviour)", r)
	}
	if r := latticeRamificationClass(mixed, h); r != 1 {
		t.Fatalf("a factor only in class 1 got lattice class %d, want 1", r)
	}
	if r := latticeRamificationClass(mixed, k); r != 2 {
		t.Fatalf("a factor only in class 2 got lattice class %d, want 2", r)
	}
	// variation: a factor in no part at all is unattributable too
	if r := latticeRamificationClass(mixed, lin(7)); r != 0 {
		t.Fatalf("a factor in no part got lattice class %d, want 0", r)
	}
	// no split at all (a single, unramified class) keeps the r = 1 behaviour
	if r := latticeRamificationClass(&residueRamificationParts{}, g); r != 1 {
		t.Fatalf("an unsplit residue polynomial got lattice class %d, want 1", r)
	}
}
