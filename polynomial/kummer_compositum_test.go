package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func testKummerRadicalsFromField(t *testing.T, field *DifferentialField) []monomialRadical {
	t.Helper()
	var rads []monomialRadical
	var names []string
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.Var == "" || ext.MinimalPoly == nil {
			continue
		}
		mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
		if !ok {
			t.Fatalf("minimal polynomial for %s is not polynomial", ext.Var)
		}
		coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
		if !ok || deg < 2 || len(coeffs) != deg+1 {
			t.Fatalf("minimal polynomial for %s is not a radical binomial: %v", ext.Var, ext.MinimalPoly)
		}
		for k := 1; k < deg; k++ {
			if coeffs[k] != nil && !coeffs[k].IsZero() {
				t.Fatalf("minimal polynomial for %s has interior coefficient at %d: %s", ext.Var, k, coeffs[k])
			}
		}
		rads = append(rads, monomialRadical{v: ext.Var, g: coeffs[0].Neg(), d: deg})
		names = append(names, ext.Var)
	}
	for _, r := range rads {
		for _, name := range names {
			if polyMVDependsOnVar(r.g, name) {
				t.Fatalf("radicand for %s depends on radical variable %s: %s", r.v, name, r.g)
			}
		}
	}
	return rads
}

func testBuildKummerFraction(t *testing.T, expr, variable string) (*RationalFunc, []monomialRadical) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed for %q: %v", expr, errs)
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(parsed)
	if err != nil || rf == nil {
		t.Fatalf("BuildNormalized(%q) failed: %v", expr, err)
	}
	return rf, testKummerRadicalsFromField(t, builder.Field)
}

func rfMatrixFromInts(rows [][]int64) *RFMatrix {
	m := NewRFMatrix(len(rows), len(rows[0]))
	for i, row := range rows {
		for j, v := range row {
			m.Set(i, j, rfConst(rat(v, 1)))
		}
	}
	return m
}

// TestRFMatrixDeterminantBareiss locks in the fraction-free Bareiss determinant: exact
// values on numeric matrices, a symbolic polynomial determinant whose degree stays linear
// in the inputs (no intermediate swell), the zero-pivot row-swap parity path, and a singular
// matrix collapsing to 0. The end-to-end norm identities in TestKummerInverse* additionally
// exercise it on degree-6 polynomial matrices through kummerInvertPolyMVWithNorm.
func TestRFMatrixDeterminantBareiss(t *testing.T) {
	// 2x2 numeric: det[[1,2],[3,4]] = -2.
	if d, err := rfMatrixDeterminant(rfMatrixFromInts([][]int64{{1, 2}, {3, 4}})); err != nil ||
		!d.Sub(rfConst(rat(-2, 1))).Simplify().IsZero() {
		t.Fatalf("2x2 det = %v (err %v), want -2", d, err)
	}
	// 3x3 numeric: det[[6,1,1],[4,-2,5],[2,8,7]] = -306.
	if d, err := rfMatrixDeterminant(rfMatrixFromInts([][]int64{{6, 1, 1}, {4, -2, 5}, {2, 8, 7}})); err != nil ||
		!d.Sub(rfConst(rat(-306, 1))).Simplify().IsZero() {
		t.Fatalf("3x3 det = %v (err %v), want -306", d, err)
	}
	// Zero-pivot swap: det[[0,1],[1,0]] = -1 (forces a row swap at k=0).
	if d, err := rfMatrixDeterminant(rfMatrixFromInts([][]int64{{0, 1}, {1, 0}})); err != nil ||
		!d.Sub(rfConst(rat(-1, 1))).Simplify().IsZero() {
		t.Fatalf("swap det = %v (err %v), want -1", d, err)
	}
	// Singular: det[[1,2],[2,4]] = 0.
	if d, err := rfMatrixDeterminant(rfMatrixFromInts([][]int64{{1, 2}, {2, 4}})); err != nil || !d.IsZero() {
		t.Fatalf("singular det = %v (err %v), want 0", d, err)
	}
	// Symbolic 3x3: det[[x,1,0],[0,x,1],[1,0,x]] = x^3 + 1 (clean low-degree result).
	x := NewPolyVar("x")
	rfx := NewRationalFunc(x, polyOne)
	zero, one := rationalZero, rationalOne
	m := NewRFMatrix(3, 3)
	for i, row := range [][]*RationalFunc{
		{rfx, one, zero},
		{zero, rfx, one},
		{one, zero, rfx},
	} {
		for j, v := range row {
			m.Set(i, j, v)
		}
	}
	want := NewRationalFunc(polyMVPow(x, 3).Add(polyOne), polyOne)
	d, err := rfMatrixDeterminant(m)
	if err != nil || !d.Sub(want).Simplify().IsZero() {
		t.Fatalf("symbolic det = %v (err %v), want x^3+1", d, err)
	}
}

// TestKummerRadicalsIndependent exercises the Phase A1 dependence procedure directly on
// constructed radical towers (independent of field-builder simplification): provably
// independent towers proceed, multiplicatively dependent ones (a product of radicands is a
// perfect L-th power) are declined as dependent, and undecidable inputs are declined.
func TestKummerRadicalsIndependent(t *testing.T) {
	x := NewPolyVar("x")
	rad := func(g *PolyMV, d int, v string) monomialRadical { return monomialRadical{v: v, g: g, d: d} }

	cases := []struct {
		name       string
		rads       []monomialRadical
		wantIndep  bool
		wantReason string
	}{
		{
			name:      "independent cube roots 1+x, 1+x^2",
			rads:      []monomialRadical{rad(x.Add(polyOne), 3, "y1"), rad(polyMVPow(x, 2).Add(polyOne), 3, "y2")},
			wantIndep: true,
		},
		{
			name:      "independent mixed sqrt(1+x), (1+x^2)^(1/3)",
			rads:      []monomialRadical{rad(x.Add(polyOne), 2, "y1"), rad(polyMVPow(x, 2).Add(polyOne), 3, "y2")},
			wantIndep: true,
		},
		{
			// sqrt(x)*sqrt(4x) = sqrt(4x^2) = 2x in Q(x): W=(x)(4x)=4x^2=(2x)^2.
			name:       "dependent sqrt(x), sqrt(4x)",
			rads:       []monomialRadical{rad(x, 2, "y1"), rad(x.Mul(NewPolyConst(big.NewRat(4, 1))), 2, "y2")},
			wantIndep:  false,
			wantReason: kummerReasonKummerRadicalsDependent,
		},
		{
			// x^(1/3)*(x^2)^(1/3) = x in Q(x): W=x*x^2=x^3=(x)^3.
			name:       "dependent cbrt(x), cbrt(x^2)",
			rads:       []monomialRadical{rad(x, 3, "y1"), rad(polyMVPow(x, 2), 3, "y2")},
			wantIndep:  false,
			wantReason: kummerReasonKummerRadicalsDependent,
		},
		{
			// sqrt(x-1)*sqrt(x+1)*sqrt(x^2-1) = (x^2-1) in Q(x): W=(x-1)(x+1)(x^2-1)=(x^2-1)^2.
			name: "dependent sqrt(x-1), sqrt(x+1), sqrt(x^2-1)",
			rads: []monomialRadical{
				rad(x.Sub(polyOne), 2, "y1"),
				rad(x.Add(polyOne), 2, "y2"),
				rad(polyMVPow(x, 2).Sub(polyOne), 2, "y3"),
			},
			wantIndep:  false,
			wantReason: kummerReasonKummerRadicalsDependent,
		},
	}
	for _, tc := range cases {
		indep, reason := kummerRadicalsIndependent(tc.rads, "x")
		if indep != tc.wantIndep {
			t.Fatalf("%s: independent=%v want %v (reason %q)", tc.name, indep, tc.wantIndep, reason)
		}
		if !indep && reason != tc.wantReason {
			t.Fatalf("%s: reason=%q want %q", tc.name, reason, tc.wantReason)
		}
	}

	// No base variable: undecidable decline.
	if indep, reason := kummerRadicalsIndependent(cases[0].rads, ""); indep || reason != kummerReasonUnsupportedKummerDependenceDecision {
		t.Fatalf("empty variable: independent=%v reason=%q, want decline %q", indep, reason, kummerReasonUnsupportedKummerDependenceDecision)
	}
}

func TestKummerInverseCubeRootSumOverQx(t *testing.T) {
	rf, rads := testBuildKummerFraction(t, "1/((1+x)^(1/3)+(1+x^2)^(1/3))", "x")
	if len(rads) != 2 || rads[0].d != 3 || rads[1].d != 3 {
		t.Fatalf("expected two cubic Kummer radicals, got %+v", rads)
	}

	inv, norm, reason, ok := kummerInvertPolyMVWithNorm(rf.Den, rads, "x")
	if !ok {
		t.Fatalf("kummer inverse failed: %s", reason)
	}
	denElem, ok := kummerElementFromPolyMV(rf.Den, rads)
	if !ok {
		t.Fatalf("could not decompose denominator")
	}
	check, ok := denElem.mul(inv)
	if !ok || !check.isOne() {
		t.Fatalf("denominator inverse is not certified: %#v", check)
	}

	x := NewPolyVar("x")
	q := x.Mul(x).Add(x).Add(NewPolyConst(big.NewRat(2, 1)))
	wantNorm := NewRationalFunc(polyMVPow(q, 3), polyOne)
	if diff := norm.Sub(wantNorm).Simplify(); !diff.IsZero() {
		t.Fatalf("norm = %s, want %s (diff %s)", norm, wantNorm, diff)
	}

	want := NewRationalFunc(polyOne, q)
	for _, tc := range []struct {
		powers []int
		sign   int64
	}{
		{[]int{2, 0}, 1},
		{[]int{1, 1}, -1},
		{[]int{0, 2}, 1},
	} {
		got := inv.coeff(tc.powers)
		exp := want
		if tc.sign < 0 {
			exp = exp.Neg()
		}
		if diff := got.Sub(exp).Simplify(); !diff.IsZero() {
			t.Fatalf("coefficient %v = %s, want %s (diff %s)", tc.powers, got, exp, diff)
		}
	}
}

func TestKummerInverseMixedQuadraticCubicOverQx(t *testing.T) {
	rf, rads := testBuildKummerFraction(t, "1/(sqrt(1+x)+(1+x^2)^(1/3))", "x")
	if len(rads) != 2 {
		t.Fatalf("expected two Kummer radicals, got %+v", rads)
	}
	inv, norm, reason, ok := kummerInvertPolyMVWithNorm(rf.Den, rads, "x")
	if !ok {
		t.Fatalf("mixed 2x3 Kummer inverse failed: %s", reason)
	}
	denElem, ok := kummerElementFromPolyMV(rf.Den, rads)
	if !ok {
		t.Fatalf("could not decompose denominator")
	}
	check, ok := denElem.mul(inv)
	if !ok || !check.isOne() {
		t.Fatalf("mixed 2x3 denominator inverse is not certified: %#v", check)
	}

	x := NewPolyVar("x")
	A := x.Add(NewPolyConst(big.NewRat(1, 1)))
	B := x.Mul(x).Add(NewPolyConst(big.NewRat(1, 1)))
	wantNorm := NewRationalFunc(polyMVPow(B, 2).Sub(polyMVPow(A, 3)), polyOne)
	if diff := norm.Sub(wantNorm).Simplify(); !diff.IsZero() {
		t.Fatalf("mixed 2x3 norm = %s, want %s (diff %s)", norm, wantNorm, diff)
	}
	if !kummerNormRadicalFree(norm, rads) {
		t.Fatalf("mixed 2x3 norm is not radical-free: %s", norm)
	}
}

func TestKummerInverseModelBudgetDeclines(t *testing.T) {
	rf, rads := testBuildKummerFraction(t, "1/((1+x)^(1/3)+(1+x^2)^(1/3)+(1+x^3)^(1/2))", "x")
	if len(kummerBasisPowers(rads)) <= maxKummerInverseBasisDimension {
		t.Fatalf("test setup did not exceed Kummer inverse basis budget")
	}
	if _, reason, ok := kummerInvertPolyMV(rf.Den, rads, "x"); ok || reason != kummerReasonNormModelTooLarge {
		t.Fatalf("expected %s decline, got ok=%v reason=%q", kummerReasonNormModelTooLarge, ok, reason)
	}
}

func TestKummerRouteDiagnosticTypedDeclines(t *testing.T) {
	diag := diagnoseKummerRouteString("1/((1+x)^(1/3)+(1+x^2)^(1/3))", "x")
	if diag.Status != kummerRouteStatusDeclined {
		t.Fatalf("status = %q, want %q (diag=%+v)", diag.Status, kummerRouteStatusDeclined, diag)
	}
	if diag.Reason != kummerReasonSingleRadicalDenominatorCertBudget {
		t.Fatalf("reason = %q, want %q (diag=%+v)", diag.Reason, kummerReasonSingleRadicalDenominatorCertBudget, diag)
	}
	if !diag.HasHigherDegree || !diag.UsedKummerInverse || diag.BasisDimension != 9 || diag.DenominatorKind != "sum" || diag.DenominatorTerms != 2 {
		t.Fatalf("unexpected diagnostic shape: %+v", diag)
	}
	if diag.Norm == "" {
		t.Fatalf("expected determinant norm to be recorded: %+v", diag)
	}

	budget := diagnoseKummerRouteString("1/((1+x)^(1/3)+(1+x^2)^(1/3)+(1+x^3)^(1/2))", "x")
	if budget.Status != kummerRouteStatusDeclined || budget.Reason != kummerReasonNormModelTooLarge {
		t.Fatalf("expected norm-model decline, got %+v", budget)
	}
	if !budget.UsedKummerInverse || budget.BasisDimension <= maxKummerInverseBasisDimension {
		t.Fatalf("expected Kummer inverse budget shape, got %+v", budget)
	}

	deg2 := diagnoseKummerRouteString("1/(sqrt(1+x)+sqrt(1-x))", "x")
	if deg2.Status != kummerRouteStatusNotApplicable || deg2.Reason != kummerReasonDegree2SignFlipPath {
		t.Fatalf("expected degree-2 sign-flip path diagnostic, got %+v", deg2)
	}
	if deg2.HasHigherDegree || deg2.UsedKummerInverse || deg2.DenominatorKind != "sum" {
		t.Fatalf("unexpected degree-2 diagnostic shape: %+v", deg2)
	}
}

func TestKummerRouteDiagnosticStructuredTrace(t *testing.T) {
	parsed, errs := parser.Parse("1/((1+x)^(1/3)+(1+x^2)^(1/3))")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	tracer := NewStructuredTracer("x")
	traceKummerRouteDiagnostic(parsed, "x", tracer, NoOpTracer{})

	entries := tracer.Entries()
	var sawSection, sawShape, sawDecision, sawNorm bool
	for _, entry := range entries {
		switch {
		case entry.Type == IntegrationTraceSectionStart && entry.Title == "Kummer Radical-Compositum Route":
			sawSection = true
		case entry.Type == IntegrationTraceStep && entry.Title == "Shape":
			sawShape = strings.Contains(entry.Description, "degrees=[3,3]") &&
				strings.Contains(entry.Description, "basis_dimension=9") &&
				strings.Contains(entry.Description, "denominator=sum terms=2") &&
				strings.Contains(entry.Description, "qx_inverse=true")
		case entry.Type == IntegrationTraceStep && entry.Title == "Decision":
			sawDecision = strings.Contains(entry.Description, "status=declined") &&
				strings.Contains(entry.Description, kummerReasonSingleRadicalDenominatorCertBudget)
		case entry.Type == IntegrationTraceStep && entry.Title == "Determinant norm":
			sawNorm = strings.TrimSpace(entry.Formula) != ""
		}
	}
	if !sawSection || !sawShape || !sawDecision || !sawNorm {
		t.Fatalf("missing Kummer diagnostic trace entries: section=%v shape=%v decision=%v norm=%v entries=%+v",
			sawSection, sawShape, sawDecision, sawNorm, entries)
	}
}

func TestKummerRouteCorpusReportAccounting(t *testing.T) {
	// The report runs the real route synchronously and has no wall clock of its own, so the hang
	// bound lives here. It is a last-resort bound, not a performance assertion.
	reportCh := make(chan kummerRouteCorpusSummary, 1)
	go func() {
		reportCh <- kummerRouteCorpusReport(defaultKummerRouteCorpusCases())
	}()
	var report kummerRouteCorpusSummary
	bound := parallelLoadTimeout(120 * time.Second)
	select {
	case report = <-reportCh:
	case <-time.After(bound):
		t.Fatalf("kummerRouteCorpusReport did not finish within %v", bound)
	}
	if report.Total != len(defaultKummerRouteCorpusCases()) {
		t.Fatalf("total=%d want %d", report.Total, len(defaultKummerRouteCorpusCases()))
	}
	if report.HigherDegreeNonMonomial < 4 {
		t.Fatalf("expected at least four higher-degree non-monomial cases, got %+v", report)
	}
	if report.ElementaryWins != 1 {
		// The RUBI P1 case (mixed same-base x^(1/3)/sqrt(x)) is the Q(x)-only route's first
		// real elementary win, via the monomial-radicand certificate relaxation: its pieces
		// R(x)*(x^m)^(1/D) are decided completely by the lcm-radical-basevar substitution.
		t.Fatalf("expected exactly the RUBI P1 elementary win, got %+v", report)
	}
	if report.ProofBudgetLimits < 4 {
		t.Fatalf("expected proof-budget accounting for bounded Kummer route, got %+v", report)
	}
	if report.NotApplicable < 2 {
		t.Fatalf("expected control cases outside the A4 decision corpus, got %+v", report)
	}
	if report.CyclotomicRecommendation != kummerCorpusRecommendationReviewA4 {
		// A win exists, so the corpus flags A4 for REVIEW. Note the win itself needed no
		// cyclotomic machinery (Q(x)-only inverse + complete monomial-piece certificates);
		// the review question is whether the remaining budget-declined cases justify A4.
		t.Fatalf("recommendation=%q want %q", report.CyclotomicRecommendation, kummerCorpusRecommendationReviewA4)
	}
	if report.ByReason[kummerReasonNormModelTooLarge] == 0 {
		t.Fatalf("expected norm-model budget reason in report: %+v", report.ByReason)
	}
	if report.ByReason[kummerReasonSingleRadicalDenominatorCertBudget] == 0 {
		t.Fatalf("expected single-radical certificate budget reason in report: %+v", report.ByReason)
	}

	formatted := formatKummerRouteCorpusReport(report)
	for _, want := range []string{
		"kummer_route_corpus:",
		"higher_degree_non_monomial=",
		"elementary_wins=1",
		kummerCorpusRecommendationReviewA4,
		kummerReasonNormModelTooLarge,
		kummerReasonSingleRadicalDenominatorCertBudget,
	} {
		if !strings.Contains(formatted, want) {
			t.Fatalf("formatted report missing %q:\n%s", want, formatted)
		}
	}
}

// TestKummerRouteIntegratesMixedSameBaseRadicals is the regression for the A3
// monomial-radicand certificate relaxation (Ferratica-gyl2): the Kummer route ITSELF
// now integrates the RUBI P1 input 1/((-1)/x^(1/3)+sqrt(x)). The Q(x)-only inverse
// rationalizes the denominator y1*y2-1 over the genuine degree-6 basis, and every decomposed
// piece R(x)*(x^m)^(1/D) is decided by a complete certificate route (the exact rational core
// or the lcm-radical-basevar substitution) or verified per piece. The assembled primitive is
// additionally verified here end-to-end by the branch-safe numeric finite difference.
// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. The integrator's TimeLimit is cooperative and cannot interrupt a single exact
// operation, so a timed-out worker used to keep running beside every later test. The bound is a
// LAST-RESORT HANG BOUND, not a performance assertion.
func init() {
	BLRegisterSubprocCase("kummer-compositum/MixedSameBaseRadicals", func(t *testing.T) {
		parsed, errs := parser.Parse("1/((-1)/x^(1/3)+sqrt(x))")
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse failed: %v", errs)
		}
		norm := normalizeIntegrationServiceAST(parsed, "x")
		res, ok := tryIntegrateSeparableRadicalSum(norm, "x")
		if !ok {
			res = ""
		}
		if strings.TrimSpace(res) == "" {
			t.Fatalf("Kummer route declined the P1 input (monomial-radicand relaxation regressed)")
		}
		if !strings.Contains(res, "Σ") {
			// The full answer is explicit: verify it end-to-end numerically.
			if !separableRadicalNumericallyVerifies(res, norm, "x") {
				t.Fatalf("Kummer route P1 answer failed end-to-end numeric verification: %.150s", res)
			}
		}
	})
}

func TestKummerRouteIntegratesMixedSameBaseRadicals(t *testing.T) {
	BLRunBounded(t, "kummer-compositum/MixedSameBaseRadicals", parallelLoadTimeout(120*time.Second))
}
