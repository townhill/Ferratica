package algebraic

import (
	"math/big"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/polynomial"
)

// Tests for ResidueDivisorProof, the marker that lets a residue-lattice non-torsion certificate cross
// the polynomial boundary as a PROOF (NonElementaryCertificate.ResidueLatticeNonTorsion). The audit
// behind it is docs/reviews/2026-10-19-log-part-certificate-audit.md: Trager's residue criterion
// (printed pp.273-274) needs a Q-basis of EVERY residue and the FULL divisor of each residue (p.278),
// and the routes that establish both are Phase D's single-place lattice (when every residue has one
// unramified place), the full-residue-divisor place reduction (lbk5) and its parametric
// specialization (i53a). The isolated-orbit NonTorsionCertificate routes need a relation-module
// argument on top (residue_orbit_relation_module.go); the rows it covers are tested here too.

// phaseDSystem builds the Phase B-D data of an R1 corpus piece exactly as the lattice pipeline does.
func phaseDSystem(t *testing.T, caseName string) (*CommonResidueField, *ResidueLattice, *CombinationDivisorSystem, *IntegralBasis) {
	t.Helper()
	basis, _, A, DPrime, den, Rz, D := mixedPieceSetup(t, caseName)
	crf, ok, err := BuildCommonResidueField(Rz, 100000, 120*time.Second)
	if !ok || err != nil {
		t.Fatalf("%s: common field: ok=%v err=%v", caseName, ok, err)
	}
	lat, err := crf.ResidueLattice()
	if err != nil {
		t.Fatalf("%s: lattice: %v", caseName, err)
	}
	sys, ok, err := BuildCombinationDivisors(crf, lat, A, DPrime, den, nil, basis, D)
	if !ok || err != nil {
		t.Fatalf("%s: combination divisors: ok=%v err=%v", caseName, ok, err)
	}
	return crf, lat, sys, basis
}

// TestResidueDivisorProof_SinglePlaceLatticeMarksTheMixedCorpus: the mixed 2x3 pieces on y³ = x²+1
// (direct model) and y³ = (x²+1)² (squared model) have one unramified place per residue and a single
// place at infinity, the models' base point, so Phase D's divisors are Trager's and the cross-orbit
// certificate is a proof.
func TestResidueDivisorProof_SinglePlaceLatticeMarksTheMixedCorpus(t *testing.T) {
	for _, caseName := range []string{
		"independent mixed 2x3 sum [0 1]",
		"independent mixed 2x3 sum [0 2]",
	} {
		t.Run(caseName, func(t *testing.T) {
			crf, lat, sys, basis := phaseDSystem(t, caseName)
			for i, m := range crf.OrbitMultiplicity {
				if m != 1 {
					t.Fatalf("orbit %d has multiplicity %d; the fixture is meant to have one place per residue", i, m)
				}
			}
			cert, ok := CertifyMixedResidueLatticeNonTorsion(crf, lat, sys, basis)
			if !ok || cert == nil {
				t.Fatalf("expected the non-torsion certificate")
			}
			if cert.Proof != ResidueDivisorProofSinglePlaceLattice || !cert.provesNonElementary() {
				t.Fatalf("Proof = %q, want %q", cert.Proof, ResidueDivisorProofSinglePlaceLattice)
			}
		})
	}
}

// TestResidueDivisorProof_SinglePlacePreconditions breaks each hypothesis of
// singlePlaceLatticeIsResidueDivisorSystem on the [0 1] system in turn. Every one of them is a case
// where the place Phase D reduced need not be the residue divisor, so the verdict must not be a proof.
func TestResidueDivisorProof_SinglePlacePreconditions(t *testing.T) {
	crf, _, sys, basis := phaseDSystem(t, "independent mixed 2x3 sum [0 1]")
	M, okM := extensionRadicand(basis.Extension)
	model, okMod := buildGenus1WeierstrassModel(M, basis.Extension.BaseVar)
	if !okM || !okMod {
		t.Fatalf("no model for the fixture curve")
	}
	if model.kind != g1ModelDirect {
		t.Fatalf("fixture model kind %d, want the direct model", model.kind)
	}
	if !singlePlaceLatticeIsResidueDivisorSystem(crf, sys, basis, model) {
		t.Fatalf("baseline: the fixture's Phase D system should qualify")
	}
	withCRF := func(edit func(*CommonResidueField)) *CommonResidueField {
		c := *crf
		c.OrbitMultiplicity = append([]int(nil), crf.OrbitMultiplicity...)
		edit(&c)
		return &c
	}
	withSys := func(edit func(*CombinationDivisorSystem)) *CombinationDivisorSystem {
		s := *sys
		s.Places = append([]OrbitPlaceData(nil), sys.Places...)
		edit(&s)
		return &s
	}
	sqrtBasis := func() *IntegralBasis {
		one := polynomial.NewRationalConst(big.NewRat(1, 1))
		mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
		b, err := ComputeIntegralBasis(NewAlgebraicExtension(minPoly, "x", "y"))
		if err != nil {
			t.Fatalf("y^2 basis: %v", err)
		}
		return b
	}
	cubic := &genus1WeierstrassModel{kind: g1ModelCubic}
	cases := []struct {
		name  string
		crf   *CommonResidueField
		sys   *CombinationDivisorSystem
		basis *IntegralBasis
		model *genus1WeierstrassModel
	}{
		{"multiplicity not recorded (coefficient-field builder)", withCRF(func(c *CommonResidueField) { c.OrbitMultiplicity = nil }), sys, basis, model},
		{"a residue carried by two places", withCRF(func(c *CommonResidueField) { c.OrbitMultiplicity[0] = 2 }), sys, basis, model},
		// Over K the places must also be verified in the common field (residue_lattice_over_k_proof_test.go).
		{"residues over a coefficient field K, places not verified there", withCRF(func(c *CommonResidueField) { c.Emb = &ConstEmbedding{} }), sys, basis, model},
		{"a ramified place (r = 0)", crf, withSys(func(s *CombinationDivisorSystem) { s.Places[0].R = polynomial.NewRationalZero() }), basis, model},
		{"a place that was not built", crf, withSys(func(s *CombinationDivisorSystem) { s.Places[0].Built = false }), basis, model},
		{"a completed place at infinity", crf, withSys(func(s *CombinationDivisorSystem) {
			s.InfinityPlaces = []InfinityPlaceData{{OnCurve: true}}
		}), basis, model},
		{"plane-cubic model whose infinity support was never completed", crf, sys, basis, cubic},
		{"a square-root curve, which the cubic-radical models do not describe", crf, sys, sqrtBasis(), model},
	}
	for _, tc := range cases {
		if singlePlaceLatticeIsResidueDivisorSystem(tc.crf, tc.sys, tc.basis, tc.model) {
			t.Errorf("%s: accepted as Trager's residue divisor system", tc.name)
		}
	}
	// The plane-cubic model qualifies once the completion ran and found no residue at infinity.
	completed := withSys(func(s *CombinationDivisorSystem) { s.InfinitySupportCompleted = true })
	if !singlePlaceLatticeIsResidueDivisorSystem(crf, completed, basis, cubic) {
		t.Errorf("plane-cubic model with a completed, empty infinity support was rejected")
	}
}

// TestResidueDivisorProof_LatticeWitnessIsTraced: the trace names the deciding orders and the route.
func TestResidueDivisorProof_LatticeWitnessIsTraced(t *testing.T) {
	tr := &holoTraceCollector{}
	cert := &NonElementaryCertificate{
		Reason: "certified_non_elementary_mixed_residue_lattice: test",
		ResidueLatticeNonTorsion: &MixedResidueCertificate{Status: "non_elementary", Direction: 2,
			PrimeP: 307, PrimeQ: 439, OrderP: 6, OrderQ: 26, Proof: ResidueDivisorProofFullDivisor},
	}
	traceAlgebraicOutcome(tr, nonElementaryResult(cert), nil)
	if v := tr.find("Certified verdict|" + cert.Reason); v == "" {
		t.Fatalf("the proof was not traced as a certified verdict: %v", tr.steps)
	}
	w := tr.find("Good-reduction witness|")
	for _, frag := range []string{"C_2", "order 6 in Jac(F_307)", "26 in Jac(F_439)", string(ResidueDivisorProofFullDivisor)} {
		if !strings.Contains(w, frag) {
			t.Errorf("witness step lacks %q: %q", frag, w)
		}
	}
}

// TestResidueDivisorProof_IsolatedOrbitVerdictProvedByRelationModule: ∫ y/(x²+x+2) dx on y³ = x²+1
// reaches certifyResidueClassNonTorsionDeg2. Its one residue orbit has degree 6, and the six residues
// β·ωʲ, β′·ωʲ satisfy β + ωβ + ω²β = 0, so the class of one place is not one of Trager's divisors by
// itself. The audit left it undecided for that reason. The cyclic automorphism y ↦ ωy supplies the
// missing relation module (residue_orbit_relation_module.go): π₁+π₂+π₃ ~ 3O makes the residue
// divisor's class a nonzero multiple of the certified place class once β, β′ are independent over
// Q(ω), which a Kummer witness prime shows. The result now carries ResidueOrbitNonTorsion, the bridge
// reports it proved, and the trace says so.
//
// The exact residue lattice runs first, and since the splitting field of 343z^6 + 49z^3 + 4 builds
// it proves this integrand itself; the record then carries ResidueLatticeNonTorsion. The relation
// module is checked with the lattice declined, as it did before.
func TestResidueDivisorProof_IsolatedOrbitVerdictProvedByRelationModule(t *testing.T) {
	ext, basis := y3x2p1Curve(t)
	x := polynomial.NewPolyVar("x")
	denMV := x.Mul(x).Add(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denMV)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)

	res, err := IntegrateWithField(f, basis, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x"))
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || res.IsElementary || res.Certificate == nil {
		t.Fatalf("expected a non-elementary outcome record, got %+v", res)
	}
	lc := res.Certificate.ResidueLatticeNonTorsion
	if lc == nil || lc.Proof != ResidueDivisorProofSinglePlaceLattice || !res.Certificate.provesNonElementary() {
		t.Fatalf("the default verdict is not the single-place lattice proof: %q", res.Certificate.Reason)
	}
	if got := certifiedNonElementarySemantics(res); got != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("lattice: bridge semantics %q, want %q", got, polynomial.IntegrationSemanticProvedNonElementary)
	}

	withResidueLatticeDeclined(t)
	res, err = IntegrateWithField(f, basis, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x"))
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || res.IsElementary || res.Certificate == nil {
		t.Fatalf("expected a non-elementary outcome record, got %+v", res)
	}
	nc := res.Certificate.ResidueOrbitNonTorsion
	if nc == nil || nc.Proof != ResidueOrbitProofCyclicAutomorphism || !res.Certificate.provesNonElementary() {
		t.Fatalf("the isolated-orbit verdict is not the relation-module proof: %q", res.Certificate.Reason)
	}
	if got := certifiedNonElementarySemantics(res); got != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("bridge semantics %q, want %q", got, polynomial.IntegrationSemanticProvedNonElementary)
	}
	tr := &holoTraceCollector{}
	traceAlgebraicOutcome(tr, res, nil)
	if tr.find("Certified verdict|certified non-elementary (cyclic_automorphism_relation_module)") == "" ||
		tr.find("Residue relation module|") == "" {
		t.Fatalf("trace does not carry the proof: %v", tr.steps)
	}
}

// TestResidueDivisorProof_RelationModuleRowsCrossIntegrateExpr: the isolated-orbit rows the exact
// lattice still declines are published proved_non_elementary with the relation-module reason. Before
// that change they were status=unsupported with an empty reason (the CLI printed "Undecided"). The
// plane-cubic row is the 3x3 [1 1] corpus piece; it finishes in about 2 s (the "did not finish in
// 240 s" of the audit did not reproduce at 8fc3cdab0 or f1ea797fa, through IntegrateExpr, the CLI, or
// after the other rows in one process). Its splitting field builds now, but the places over x = ∞
// carry residues, which the single-place proof excludes, so the lattice declines.
func TestResidueDivisorProof_RelationModuleRowsCrossIntegrateExpr(t *testing.T) {
	assertRelationModuleRowProved(t, "-(x^3+x^2+x+1)^(1/3)/(x^2+x+2)")
}

// TestResidueDivisorProof_KummerSplitFieldRowCrossesIntegrateExpr: the direct-model row
// (x^2+1)^(1/3)/(x^2+x+2) is decided by the exact residue lattice itself. Its residue polynomial
// 343z^6 + 49z^3 + 4 has a splitting field of dimension 36 that the builder used to decline (the last
// cubic needed a norm of degree 108). The binomial split of polynomial/split_field_kummer.go collects
// that cubic's roots as β2·μ_3, the lattice is certified over the full field, and C_0 is non-torsion
// by two good primes, with the single-place proof.
func TestResidueDivisorProof_KummerSplitFieldRowCrossesIntegrateExpr(t *testing.T) {
	assertSinglePlaceLatticeRowProved(t, "(x^2+1)^(1/3)/(x^2+x+2)")
}

// TestResidueDivisorProof_KummerSplitFieldSlowRows are the further family members the lattice now
// decides: the squared model and y² on the direct model, both over the same dimension-36 field.
func TestResidueDivisorProof_KummerSplitFieldSlowRows(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: full IntegrateExpr runs of 20-120 s each")
	}
	for _, expr := range []string{
		"(x^4+2*x^2+1)^(1/3)/(x^2+x+2)",
		"(x^2+1)^(2/3)/(x^2+x+2)",
	} {
		t.Run(expr, func(t *testing.T) {
			assertSinglePlaceLatticeRowProved(t, expr)
		})
	}
}

// TestResidueDivisorProof_RelationModuleSlowRows: three fibres over a cubic pole. The orbit has
// degree 9 and its splitting field still declines, so the relation module decides it.
func TestResidueDivisorProof_RelationModuleSlowRows(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: a full IntegrateExpr run of about 60 s")
	}
	assertRelationModuleRowProved(t, "(x^2+1)^(1/3)/(x^3-3)")
}

func assertSinglePlaceLatticeRowProved(t *testing.T, expr string) {
	t.Helper()
	tr := &holoTraceCollector{}
	out := integrateExprCoreBounded(t, expr, 300*time.Second, tr)
	if out.Status != polynomial.IntegrationStatusNonElementary ||
		out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s: status=%q semantics=%q, want %q/%q", expr, out.Status, out.Semantics,
			polynomial.IntegrationStatusNonElementary, polynomial.IntegrationSemanticProvedNonElementary)
	}
	if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "residue-lattice combination divisor") {
		t.Fatalf("%s: the lattice certificate's reason did not reach the outcome: %+v", expr, out.ExactResult)
	}
	if tr.find("Certified verdict|certified_non_elementary_mixed_residue_lattice") == "" {
		t.Fatalf("%s: no certified lattice verdict in the trace", expr)
	}
	if w := tr.find("Good-reduction witness|residue-lattice"); !strings.Contains(w, string(ResidueDivisorProofSinglePlaceLattice)) {
		t.Fatalf("%s: witness %q does not name the single-place lattice proof", expr, w)
	}
	assertPublicVerdictOrSpecial(t, expr, 300*time.Second)
}

func assertRelationModuleRowProved(t *testing.T, expr string) {
	t.Helper()
	tr := &holoTraceCollector{}
	out := integrateExprBounded(t, expr, 300*time.Second, tr)
	if out.Status != polynomial.IntegrationStatusNonElementary ||
		out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s: status=%q semantics=%q, want %q/%q", expr, out.Status, out.Semantics,
			polynomial.IntegrationStatusNonElementary, polynomial.IntegrationSemanticProvedNonElementary)
	}
	if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, string(ResidueOrbitProofCyclicAutomorphism)) {
		t.Fatalf("%s: the relation-module reason did not reach the outcome: %+v", expr, out.ExactResult)
	}
	if tr.find("Certified verdict|certified non-elementary (cyclic_automorphism_relation_module)") == "" {
		t.Fatalf("%s: no certified verdict in the trace", expr)
	}
}

// integrateExprBounded runs polynomial.IntegrateExpr with a load-scaled wall-clock guard.
func integrateExprBounded(t *testing.T, expr string, budget time.Duration, tracers ...polynomial.Tracer) *polynomial.IntegrationOutcome {
	t.Helper()
	return integrateExprBoundedWith(t, expr, budget, polynomial.DefaultIntegrateOptions(), tracers...)
}

// RUBI batch 21 (user decision 2026-11-21): the full pipeline may follow the exact core's proof that no ELEMENTARY
// antiderivative exists with a certified special-function antiderivative (Appell F1 from the binomial carrier
// routes, Legendre F, E, Pi from the elliptic routes); that answer is then the public one, and both statements hold.
// The proofs are therefore pinned at the CORE level, IntegrateExpr with AllowHeuristics off (no pre-exact heuristics,
// no post-failure chain, no special-function route), where the certificates are made; the full pipeline must give
// the verdict or a certified special-function answer (assertPublicVerdictOrSpecial).

// integrateExprCoreBounded is integrateExprBounded at the core level. With the heuristics off the steps reach only the
// outcome's collected trace (CollectTrace), not a caller's tracer, so they are copied into tr.
func integrateExprCoreBounded(t *testing.T, expr string, budget time.Duration, tr *holoTraceCollector) *polynomial.IntegrationOutcome {
	t.Helper()
	opts := polynomial.DefaultIntegrateOptions()
	opts.AllowHeuristics = false
	out := integrateExprBoundedWith(t, expr, budget, opts)
	for _, e := range out.Trace {
		tr.AddStep(e.Title, e.Description, "")
	}
	return out
}

// certifiedSpecialAnswer reports a special-function antiderivative that the branch-aware complex-AD certificate
// confirms against the integrand, while rejecting an 11/10-scaled copy.
func certifiedSpecialAnswer(expr, answer string) bool {
	return polynomial.CertifiesSpecialFunctionAntiderivative(expr, answer, "x") &&
		!polynomial.CertifiesSpecialFunctionAntiderivative(expr, "(11/10)*("+answer+")", "x")
}

// assertPublicVerdictOrSpecial checks the full pipeline's outcome of a row whose proof is pinned at the core level:
// the proved verdict, or a certified special-function antiderivative.
func assertPublicVerdictOrSpecial(t *testing.T, expr string, budget time.Duration) {
	t.Helper()
	out := integrateExprBounded(t, expr, budget)
	if out.Status == polynomial.IntegrationStatusNonElementary && out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
		return
	}
	if out.Status != polynomial.IntegrationStatusSuccess || out.Semantics != polynomial.IntegrationSemanticCertifiedSpecialFunction ||
		!certifiedSpecialAnswer(expr, out.Formatted) {
		t.Fatalf("%s: status=%q semantics=%q formatted=%.200q, want the proved verdict or a certified special-function antiderivative",
			expr, out.Status, out.Semantics, out.Formatted)
	}
}

// integrateExprBoundedWith runs polynomial.IntegrateExpr with the given options and a load-scaled wall-clock guard.
func integrateExprBoundedWith(t *testing.T, expr string, budget time.Duration, opts *polynomial.IntegrateOptions, tracers ...polynomial.Tracer) *polynomial.IntegrationOutcome {
	t.Helper()
	type result struct {
		out *polynomial.IntegrationOutcome
		err error
	}
	ch := make(chan result, 1)
	go func() {
		out, err := polynomial.IntegrateExpr(expr, "x", opts, tracers...)
		ch <- result{out, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil || r.out == nil {
			t.Fatalf("IntegrateExpr(%q): %v", expr, r.err)
		}
		return r.out
	case <-time.After(loadbudget.Scale(budget)):
		t.Fatalf("IntegrateExpr(%q) did not terminate within %s", expr, loadbudget.Scale(budget))
		return nil
	}
}

// TestResidueDivisorProof_SinglePlaceVerdictCrossesIntegrateExpr is the end-to-end row for Phase D's
// proof: the mixed 2x3 [0 1] integrand is published proved_non_elementary with the lattice reason,
// and its trace carries the certified verdict and the witness. Before the audit the same outcome was
// status=unsupported with an empty reason (the CLI printed "Undecided").
func TestResidueDivisorProof_SinglePlaceVerdictCrossesIntegrateExpr(t *testing.T) {
	const expr = "(x^2+2*x+1)*(x^2+1)^(1/3)/(x^4-x^3-x^2-3*x)"
	tr := &holoTraceCollector{}
	out := integrateExprBounded(t, expr, 240*time.Second, tr)
	if out.Status != polynomial.IntegrationStatusNonElementary ||
		out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s: status=%q semantics=%q, want %q/%q", expr, out.Status, out.Semantics,
			polynomial.IntegrationStatusNonElementary, polynomial.IntegrationSemanticProvedNonElementary)
	}
	if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "residue-lattice combination divisor") {
		t.Fatalf("%s: the lattice certificate's reason did not reach the outcome: %+v", expr, out.ExactResult)
	}
	if tr.find("Certified verdict|certified_non_elementary_mixed_residue_lattice") == "" {
		t.Fatalf("%s: no certified verdict in the trace", expr)
	}
	if w := tr.find("Good-reduction witness|residue-lattice"); !strings.Contains(w, string(ResidueDivisorProofSinglePlaceLattice)) {
		t.Fatalf("%s: witness %q does not name the single-place lattice proof", expr, w)
	}
}

// coreVerdictsFor runs IntegrateExpr with the registered algebraic integrator wrapped and returns
// the published outcome with every core result the bridge reported PROVED non-elementary.
func coreVerdictsFor(t *testing.T, expr string, budget time.Duration) (*polynomial.IntegrationOutcome, []*polynomial.IntegrationResult) {
	t.Helper()
	var mu sync.Mutex
	var proved []*polynomial.IntegrationResult
	polynomial.RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *polynomial.PolyOverField, baseVar, extVar string,
		D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*polynomial.IntegrationResult, error) {
		res, err := integrateFromPolynomial(fNum, fDen, minimalPoly, baseVar, extVar, D, field, tracer)
		if res != nil && !res.IsElementary && res.NonElementarySemantics == polynomial.IntegrationSemanticProvedNonElementary {
			mu.Lock()
			proved = append(proved, res)
			mu.Unlock()
		}
		return res, err
	})
	defer polynomial.RegisterAlgebraicIntegrator(integrateFromPolynomial)
	out := integrateExprBounded(t, expr, budget)
	mu.Lock()
	defer mu.Unlock()
	return out, append([]*polynomial.IntegrationResult(nil), proved...)
}

// TestResidueDivisorProof_PlaceReductionVerdictsReachTheBridge covers the lbk5 and i53a proofs on the
// production path. These integrands also have a certified AppellF1 antiderivative, which is what
// IntegrateExpr publishes (a special-function answer decides nothing about elementarity), so the
// core's proof is observed where the bridge emits it: the registered integrator's result is proved
// non-elementary with the route's reason. Before the audit it carried an empty reason and no semantics.
func TestResidueDivisorProof_PlaceReductionVerdictsReachTheBridge(t *testing.T) {
	cases := []struct {
		expr   string
		reason string // a fragment of the route's certificate description
	}{
		{"(1+x^3)^(1/3)/(1+3*x^3)^2", "FULL residue divisors"},
		{"(1+9*x^3)^(1/3)/(1+x^3)^2", "FULL residue divisors"},
		{"(1+x^3)^(1/3)/(1+d*x^3)^2", "parametric residue polynomial over Q(d)"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			out, proved := coreVerdictsFor(t, tc.expr, 240*time.Second)
			if out.Semantics == polynomial.IntegrationSemanticProvedElementary {
				t.Fatalf("a non-elementary integrand was published as a proved elementary answer: %s", out.Formatted)
			}
			for _, res := range proved {
				if strings.Contains(res.NonElementaryReason, tc.reason) {
					return
				}
			}
			reasons := make([]string, 0, len(proved))
			for _, res := range proved {
				reasons = append(reasons, res.NonElementaryReason)
			}
			t.Fatalf("no core result was proved non-elementary by the route (%q); proved reasons %q; published %s/%s %s",
				tc.reason, reasons, out.Status, out.Semantics, out.Formatted)
		})
	}
}

// The "plain decline" pin that stood here, y/((x²+x+2)(x²+3)) on y³ = x²+1, is no longer a decline:
// its common residue field is built (Ferratica-qf8ih) and the residue lattice proves it
// (TestDependentFibreRowIsProvedQf8ih). The cyclic-automorphism argument still does not apply to it,
// which TestPureFibreProof_DependentControls keeps checking on the fibre route alone.

// TestResidueDivisorProof_SlowRowsCrossIntegrateExpr are the further family members whose proof is
// what IntegrateExpr publishes: the squared-model mixed piece (single-place lattice) and two lbk5 rows
// with no AppellF1 shape (three binomial factors). Each run is 20-40 s solo, so they are opt-in.
func TestResidueDivisorProof_SlowRowsCrossIntegrateExpr(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: three full IntegrateExpr runs of 20-40 s each")
	}
	for _, tc := range []struct {
		expr  string
		proof ResidueDivisorProof
	}{
		{"(x^2+1)*(x^4+2*x^2+1)^(1/3)/(x^4-x^3-x^2-3*x)", ResidueDivisorProofSinglePlaceLattice},
		{"(1+x^3)^(1/3)/((1+3*x^3)*(2+x^3))", ResidueDivisorProofFullDivisor},
		{"(1+x^3)^(1/3)/((1+2*x^3)*(3+x^3))", ResidueDivisorProofFullDivisor},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			tr := &holoTraceCollector{}
			out := integrateExprBounded(t, tc.expr, 300*time.Second, tr)
			if out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: status=%q semantics=%q, want proved_non_elementary", tc.expr, out.Status, out.Semantics)
			}
			if w := tr.find("Good-reduction witness|residue-lattice"); !strings.Contains(w, string(tc.proof)) {
				t.Fatalf("%s: witness %q does not name the %s proof", tc.expr, w, tc.proof)
			}
		})
	}
}
