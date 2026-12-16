package polynomial

// Ferratica-mx1l: the square roots of a RENDERED root-sum answer are transported back to
// the integrand's own radicals (radical_branch_transport_rootsum.go).
//
// Before the fix, IntegrateExpr("1/(x*sqrt(-1+x)*sqrt(1+x))") returned
//
//	Sigma_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)
//
// because transportAnswerRadicalsToIntegrandDetailed declined every answer in the unparseable
// display notation. That answer differentiates to MINUS the integrand for Re x < -1 (the
// unwinding number of Corless-Jeffrey 1996 is nonzero there), and the branch-aware rendered
// verifier of bv3j rightly refutes it (rel. error 2.000 at 256 bits). Every claim below is made
// about the string the public entry points return, and is checked by principal-branch complex AD
// of the rendered root sum at both signs of Re x, in float64 with a 256-bit arbiter, and (for the
// pinned points) by a 256-bit evaluation of the same sample. The 110-digit independent Python
// oracle (no shared code with the Go evaluators) agreed on all 72 sites of this family and its
// variations to 1e-101 when this test was written.

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// rootSumForeignRadicals lists the square-root radicands of the rendered answer (template,
// coefficients, logarithm arguments and defining polynomials) that are neither numeric nor equal,
// in Q(params)(x), to a radicand of the integrand: the radicals a transport must have removed.
func rootSumForeignRadicals(t *testing.T, answer, integrand, variable string) []string {
	t.Helper()
	aExpr, blocks, err := rsBuildEnvExpr(answer)
	if err != nil {
		t.Fatalf("answer %q does not extract: %v", answer, err)
	}
	iExpr, errs := parser.Parse(integrand)
	if len(errs) > 0 || iExpr == nil {
		t.Fatalf("integrand %q does not parse: %v", integrand, errs)
	}
	bound := map[string]bool{}
	parts := []ast.Expr{aExpr}
	for _, b := range blocks {
		bound[b.zVar] = true
		parts = append(parts, b.coeff, b.arg, b.rootPoly)
	}
	var params []string
	for _, p := range radicalTransportParams(variable, append([]ast.Expr{iExpr}, parts...)...) {
		if !bound[p] {
			params = append(params, p)
		}
	}
	origs := collectSqrtRadicalAtoms(iExpr, variable, params, true)
	var foreign []string
	for _, part := range parts {
		for _, a := range collectSqrtRadicalAtoms(part, variable, params, false) {
			if !sqrtAtomIsIntegrandRadical(a, origs) {
				foreign = append(foreign, formatExpr(a.radicand))
			}
		}
	}
	return foreign
}

// rootSumBigAgreement evaluates D(answer) - integrand at the given points in 256-bit arithmetic,
// on every parameter binding of the rendered verifier whose roots are recoverable and whose sample
// is usable (rsClassifySample), and returns the worst relative error and the number of samples
// checked. Roots are recovered by rsRecoverBindingRoots against the PRINTED polynomial.
func rootSumBigAgreement(t *testing.T, integrand, answer string, xs []complex128) (worst float64, checked int) {
	t.Helper()
	aExpr, blocks, err := rsBuildEnvExpr(answer)
	if err != nil {
		t.Fatalf("answer %q does not extract: %v", answer, err)
	}
	iExpr, errs := parser.Parse(integrand)
	if len(errs) > 0 || iExpr == nil {
		t.Fatalf("integrand %q does not parse: %v", integrand, errs)
	}
	for _, b := range rsVerifyBindings(rsVerifyParams(iExpr, "x")) {
		roots, ok := rsRecoverBindingRoots(blocks, b, "x")
		if !ok {
			continue
		}
		for _, x := range xs {
			if st, _ := rsClassifySample(aExpr, iExpr, blocks, roots, b, "x", x); st == rsSampleUnusable {
				continue
			}
			rel, ok := rsBigRel(aExpr, iExpr, blocks, roots, b, "x", x)
			if !ok {
				t.Fatalf("256-bit evaluation failed for %q at %v", answer, x)
			}
			checked++
			if rel > worst {
				worst = rel
			}
		}
	}
	return worst, checked
}

// mx1lOraclePoints are the two sides of the branch structure of the family: Re x < -1 (where the
// merged sqrt(x^2-1) is the wrong branch) and Re x > 1.
var mx1lOraclePoints = []complex128{complex(-6.3, 0.1), complex(2.3, 0.1)}

// The family, by what the transport has to do at the top level (measured on the unmodified
// tree, 2026-10-02):
//
//	rsTransportTop    the pipeline's answer is a root sum written in a radical the integrand does
//	                  not contain, and verifyRenderedRootSumNumeric refutes it (Mismatch).
//	rsTransportNested the pipeline integrates an inner integral first (u = x^n, then back-
//	                  substitutes) and that inner IntegrateExpr is transported by the same code, so
//	                  the answer reaching the top level is already in the integrand's radicals and
//	                  the top-level transport has nothing to do. Before the fix these were refuted
//	                  too (sqrt(-a*(x^2)^2 + b*x^2) for sqrt(-a + b/x^2)).
//
//	                  KNOWN GAP, pinned below on purpose: the transport happened in the INNER call,
//	                  so the top-level record carries no trace of it. tryElementary
//	                  (integration_special_candidates.go) replaces the verification by the route's
//	                  own theoremDetails and Reason ("accepted as a direct elementary family
//	                  before exact-core integration") whenever the inner check is skipped, and the
//	                  root-sum note, which says the answer is numeric-only, is lost. That is the
//	                  record the pre-transport tree produced for the old branch-wrong answers too
//	                  (byte for byte), so nothing is upgraded and nothing regresses; but ea3f's rule
//	                  "the record describes the transported answer" does not reach a nested
//	                  transport. The assertion that the note is ABSENT documents the gap and must be
//	                  inverted when the inner transport is propagated to the outer outcome.
//	rsTransportNone   the pipeline's root-sum answer is in the integrand's own radicals from the
//	                  start; it must keep Matching and be left byte for byte alone.
type rsTransportKind int

const (
	rsTransportTop rsTransportKind = iota
	rsTransportNested
	rsTransportNone
)

var mx1lFamily = []struct {
	integrand string
	kind      rsTransportKind
}{
	// parameter-free, the merged radical in the log argument
	{"1/(x*sqrt(-1+x)*sqrt(1+x))", rsTransportTop}, // RUBI 1.1.1.3 #838
	{"1/(x*sqrt(-2+x)*sqrt(2+x))", rsTransportTop},
	{"1/(x*sqrt(-3+x)*sqrt(3+x))", rsTransportTop},
	{"1/(x*sqrt(-4+x)*sqrt(4+x))", rsTransportTop},
	{"1/(x*sqrt(-5+x)*sqrt(5+x))", rsTransportTop},
	{"1/(x*sqrt(-1+2*x)*sqrt(1+2*x))", rsTransportTop},
	{"1/(x*sqrt(-1+3*x)*sqrt(1+3*x))", rsTransportTop},
	{"1/(x*sqrt(-2+3*x)*sqrt(2+3*x))", rsTransportTop},
	{"1/(x*sqrt(x-1)*sqrt(x+1))", rsTransportTop},
	{"1/(x*sqrt(1+x)*sqrt(-1+x))", rsTransportTop},
	{"1/(x*sqrt(-1+2*x)*sqrt(1+3*x))", rsTransportTop}, // the ea3f family member
	// the merged radical in the template as well
	{"sqrt(-1+x)*sqrt(1+x)/x", rsTransportTop},                   // #843
	{"1/((-1+x)^(3/2)*x*(1+x)^(3/2))", rsTransportTop},           // #847
	{"x/((x^3+2)*sqrt(-1+x)*sqrt(1+x))", rsTransportTop},         // degree-6 P, the Euler variable inside the log
	{"1/(x*sqrt(-1+x)*sqrt(1+x)) + 1/(x^5-x-1)", rsTransportTop}, // degree-5 P, coefficients around 1e11
	// parametric
	{"1/((x+c)*sqrt(x-1)*sqrt(x+1))", rsTransportTop},
	{"1/((x-c)*sqrt(-1+x)*sqrt(1+x))", rsTransportTop},
	// a parameter-only radical: sqrt(a) is exactly on its cut at every NEGATIVE binding, so the
	// transport's sign test saw those 22 samples as unusable and refused the correct sign
	{"sqrt(a)/(x*sqrt(-1+x)*sqrt(1+x))", rsTransportTop},
	{"1/(x*sqrt(a)*sqrt(-1+x)*sqrt(1+x))", rsTransportTop},
	{"sqrt(a)*sqrt(-1+x)*sqrt(1+x)/x", rsTransportTop},
	{"sqrt(2)/(x*sqrt(-1+x)*sqrt(1+x))", rsTransportTop}, // the numeric control
	// parameters that differ only by case (RUBI's A, B, a, b): two parameters, not one
	{"A/(x*sqrt(-1+x)*sqrt(1+x)) + a", rsTransportTop},
	// (A+B*x)/((a+x)*sqrt(x-1)*sqrt(x+1)) and (A+a*x)/((x+A)*sqrt(x-1)*sqrt(x+1)) left this
	// family on 2026-10-21: the exact core now answers them in the explicit two-root form
	// (Ferratica-oc2bi), which the EXACT transport reads; see
	// TestTransportFormerRootSumRowsExactly.
	{"sqrt(A)*sqrt(a)/(x*sqrt(-1+x)*sqrt(1+x))", rsTransportTop},
	{"sqrt(a+A/x)", rsTransportTop},
	{"1/(x*sqrt(a+A/x))", rsTransportTop},
	{"sqrt(a+b/x)", rsTransportTop}, // rational radicand: y^2 = (a*x+b)/x
	{"1/(x*sqrt(a+b/x))", rsTransportTop},
	{"x*sqrt(a+b/x)", rsTransportTop},
	{"sqrt(a+b/x)/x", rsTransportTop},
	{"x^2*sqrt(a+b/x)", rsTransportTop},
	{"1/sqrt(a+b/x)", rsTransportTop},
	{"x/sqrt(a+b/x)", rsTransportTop},
	{"1/(x*sqrt(-a+b/x^2))", rsTransportNested},
	{"sqrt(a+b/x^3)/x", rsTransportNested},
	// root-sum answers that are already in the integrand's own radicals
	{"sqrt(a+b/x^2)/x", rsTransportNone},
	{"1/(x*sqrt(a+b/x^2))", rsTransportNone},
	{"sqrt(a+b/x^4)/x", rsTransportNone},
	{"1/(x*sqrt(a+b/x^4))", rsTransportNone},
	{"1/(x*sqrt(-a+b/x^5))", rsTransportNone},
}

// (T0) Two merged-radical rows that were root sums until 2026-10-21. The exact core now answers
// their conics itself (completeQuadraticLogPartAtInfinity, Ferratica-oc2bi) and prints the
// quadratic orbits in the explicit two-root form, so the pipeline's answer is parseable and the
// EXACT radical transport applies: the answer is written back in sqrt(x-1)*sqrt(x+1), certified
// in the integrand's radical field (radicalTransportExactNote), shipped as a success, and
// branch-aware complex AD agrees on both sides of the real axis at parameters of both signs. That
// is strictly more than the termwise numeric transport of a rendered root sum gave these rows.
func TestTransportFormerRootSumRowsExactly(t *testing.T) {
	params := []map[string]complex128{
		{"A": 1.7, "B": 0.6, "a": 2.3}, {"A": -0.8, "B": 1.9, "a": -1.3}, {"A": 2.1, "B": -1.1, "a": 0.4},
	}
	for _, integrand := range []string{
		"(A+B*x)/((a+x)*sqrt(x-1)*sqrt(x+1))",
		"(A+a*x)/((x+A)*sqrt(x-1)*sqrt(x+1))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			prior, err := integrateExprUntransported(integrand, "x", nil)
			if err != nil || prior == nil {
				t.Fatalf("integrateExprUntransported: %v / %v", prior, err)
			}
			if answerHasRootSum(prior.Formatted) {
				t.Fatalf("the pipeline answer is a root sum again; this row belongs in mx1lFamily: %q", prior.Formatted)
			}
			out, err := IntegrateExpr(integrand, "x", nil)
			if err != nil || out == nil || out.Certificate == nil {
				t.Fatalf("IntegrateExpr: %+v / %v", out, err)
			}
			if answerHasRootSum(out.Formatted) {
				t.Fatalf("the transported answer is a root sum: %q", out.Formatted)
			}
			if !strings.Contains(out.Certificate.Reason, radicalTransportExactNote) {
				t.Fatalf("the Reason lacks the exact transport note: %q", out.Certificate.Reason)
			}
			if out.Status != IntegrationStatusSuccess || !out.Certificate.Verified {
				t.Fatalf("status %v verified %v for %q", out.Status, out.Certificate.Verified, out.Formatted)
			}
			if strings.Contains(out.Formatted, "sqrt(x^2 - 1)") {
				t.Fatalf("the merged radical survived the transport: %q", out.Formatted)
			}
			requireCorrectOnAllRegions(t, integrand, out.Formatted, params)
		})
	}
}

// (T1) The merged-radical family: transported, branch-aware Match, never upgraded, the Reason says
// how it was accepted, IntegrateString returns the same kind of answer, and an independent
// 256-bit evaluation agrees at x = -6.3+0.1i and 2.3+0.1i.
func TestTransportRootSumMergedRadicalFamily(t *testing.T) {
	for _, tc := range mx1lFamily {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			prior, err := integrateExprUntransported(tc.integrand, "x", nil)
			if err != nil || prior == nil {
				t.Fatalf("integrateExprUntransported: %v / %v", prior, err)
			}
			if !answerHasRootSum(prior.Formatted) {
				t.Fatalf("the pipeline answer is not a root sum, the case no longer exercises the transport: %q", prior.Formatted)
			}
			priorVerdict := verifyRenderedRootSumNumeric(tc.integrand, prior.Formatted, "x")

			out, err := IntegrateExpr(tc.integrand, "x", nil)
			if err != nil || out == nil || out.Certificate == nil {
				t.Fatalf("IntegrateExpr: %+v / %v", out, err)
			}
			if !answerHasRootSum(out.Formatted) {
				t.Fatalf("the transported answer is no longer a root sum: %q", out.Formatted)
			}
			if got := verifyRenderedRootSumNumeric(tc.integrand, out.Formatted, "x"); got != renderedMatch {
				t.Fatalf("verdict %v on %q", got, out.Formatted)
			}
			foreign := rootSumForeignRadicals(t, out.Formatted, tc.integrand, "x")

			if len(foreign) != 0 {
				t.Errorf("radicals the integrand does not contain are left in %q: %v", out.Formatted, foreign)
			}
			switch tc.kind {
			case rsTransportTop:
				if priorVerdict != renderedMismatch {
					t.Fatalf("the pipeline answer %q was expected to be refuted by the branch-aware verifier, got %v", prior.Formatted, priorVerdict)
				}
				if out.Formatted == prior.Formatted {
					t.Errorf("the answer was not changed: %q", out.Formatted)
				}
				if !strings.Contains(out.Certificate.Reason, radicalTransportRootSumNumericNote) {
					t.Errorf("Reason lacks the root-sum transport note: %q", out.Certificate.Reason)
				}
			default:
				// Nothing for the top level to do: the pipeline's answer is already right.
				if priorVerdict != renderedMatch {
					t.Fatalf("the pipeline answer %q was expected to match already, got %v", prior.Formatted, priorVerdict)
				}
				if out.Formatted != prior.Formatted {
					t.Errorf("an answer in the integrand's own radicals must be left alone:\n  before %q\n  after  %q", prior.Formatted, out.Formatted)
				}
				// (For rsTransportNested this pins the KNOWN GAP described at rsTransportKind: the
				// inner transport leaves no trace in the top-level record. For rsTransportNone it
				// is simply true.)
				if strings.Contains(out.Certificate.Reason, radicalTransportRootSumNumericNote) {
					t.Errorf("nothing was transported at the top level, yet the Reason says so: %q", out.Certificate.Reason)
				}
			}
			if strings.Contains(out.Certificate.Reason, radicalTransportExactNote) {
				t.Errorf("a rendered root sum has no exact certificate, yet the Reason claims one: %q", out.Certificate.Reason)
			}

			// Never upgraded: the record is the pipeline's, apart from a retired refutation.
			if out.Status != prior.Status || out.Semantics != prior.Semantics {
				t.Errorf("Status/Semantics moved from %v/%v to %v/%v", prior.Status, prior.Semantics, out.Status, out.Semantics)
			}
			if out.Certificate.Verified != (prior.Certificate != nil && prior.Certificate.Verified) {
				t.Errorf("Verified moved from %v to %v", prior.Certificate != nil && prior.Certificate.Verified, out.Certificate.Verified)
			}
			if v := out.Certificate.Verification; v != nil && (!v.Valid || strings.HasPrefix(strings.TrimSpace(v.Details), "refuted:")) {
				t.Errorf("a refuted record survived the transport: %+v", v)
			}

			// The string entry point (RUBI) returns the transported answer, still extractable after
			// the display normalizers.
			s, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if _, blocks, err := extractNumericRootSums(s); err != nil || len(blocks) == 0 {
				t.Fatalf("IntegrateString answer %q no longer extracts: %v", s, err)
			}
			if got := verifyRenderedRootSumNumeric(tc.integrand, s, "x"); got != renderedMatch {
				t.Errorf("IntegrateString verdict %v on %q", got, s)
			}
			if f := rootSumForeignRadicals(t, s, tc.integrand, "x"); len(f) != 0 {
				t.Errorf("IntegrateString answer %q still has foreign radicals %v", s, f)
			}

			// Independent arbiter: 256-bit evaluation of the same sample on both sides of the
			// branch point. The values of log are float64 in that evaluator, which bounds the
			// agreement for an x-dependent coefficient; 1e-30 is far above what a wrong sign gives
			// (relative error 2) and far below float64.
			worst, checked := rootSumBigAgreement(t, tc.integrand, out.Formatted, mx1lOraclePoints)
			if checked < len(mx1lOraclePoints) {
				t.Errorf("only %d 256-bit samples were usable", checked)
			}
			if worst > 1e-30 {
				t.Errorf("256-bit relative error %.3g on %q", worst, out.Formatted)
			}
		})
	}
}

// The transport is deterministic: the same inputs give the same string, run after run.
func TestTransportRootSumIsDeterministic(t *testing.T) {
	answer := "Σ_{z: (c^2 - 1)*z^2 - 1 = 0} z*log(z*sqrt(x^2 - 1) - z*c - z*x - 1)"
	integrand := "1/((x+c)*sqrt(x-1)*sqrt(x+1))"
	first, ok := transportRootSumAnswerRadicals(answer, integrand, "x")
	if !ok {
		t.Fatal("no transport")
	}
	for i := 0; i < 5; i++ {
		got, ok := transportRootSumAnswerRadicals(answer, integrand, "x")
		if !ok || got != first {
			t.Fatalf("run %d: %q (ok=%v), want %q", i, got, ok, first)
		}
	}
	want := "Σ_{z: (c^2 - 1)*z^2 - 1 = 0} z*log(z*sqrt(x - 1)*sqrt(x + 1) - z*c - z*x - 1)"
	if first != want {
		t.Errorf("transported %q, want %q", first, want)
	}
}

// (T2) The sign is decided by the samples. The pipeline's answer F(x, s) is an antiderivative of
// g(x, s); for an integrand equal to MINUS g(x, s_o) the embedding s -> -t is the right one, and
// the wrong embedding is refused (it gives -integrand at every evaluable sample).
func TestTransportRootSumNeedsNegativeSign(t *testing.T) {
	for _, tc := range []struct {
		name, answer, integrand string
		wantNegated             string // the transported answer contains it
		wantPlain               string // appears when the integrand has the other sign
		plainIntegrand          string
	}{
		{
			name:           "numeric",
			answer:         "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)",
			integrand:      "-1/(x*sqrt(-1+x)*sqrt(1+x))",
			wantNegated:    "log(-((sqrt(-1 + x)*sqrt(1 + x))) + z)",
			plainIntegrand: "1/(x*sqrt(-1+x)*sqrt(1+x))",
			wantPlain:      "log(sqrt(-1 + x)*sqrt(1 + x) + z)",
		},
		{
			name:           "parametric",
			answer:         "Σ_{z: (c^2 - 1)*z^2 - 1 = 0} z*log(z*sqrt(x^2 - 1) - z*c - z*x - 1)",
			integrand:      "-1/((x+c)*sqrt(x-1)*sqrt(x+1))",
			wantNegated:    "log(z*(-((sqrt(x - 1)*sqrt(x + 1)))) - z*c - z*x - 1)",
			plainIntegrand: "1/((x+c)*sqrt(x-1)*sqrt(x+1))",
			wantPlain:      "z*sqrt(x - 1)*sqrt(x + 1)",
		},
		{
			name:           "rational radicand",
			answer:         "Σ_{z: a*z^2 - 1 = 0} z*log(1 + (z / x)*sqrt(x^2*a + x*b))",
			integrand:      "-1/(x*sqrt(a+b/x))",
			wantNegated:    "log(1 - z*sqrt(a + b/x))",
			plainIntegrand: "1/(x*sqrt(a+b/x))",
			wantPlain:      "log(1 + z*sqrt(a + b/x))",
		},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			out, exact, ok := transportAnswerRadicalsToIntegrandDetailed(tc.answer, tc.integrand, "x")
			if !ok || exact {
				t.Fatalf("ok=%v exact=%v out=%q: a root-sum transport is numeric-only and must be accepted", ok, exact, out)
			}
			if !strings.Contains(out, tc.wantNegated) {
				t.Errorf("transported %q lacks the negated radical %q", out, tc.wantNegated)
			}
			if got := verifyRenderedRootSumNumeric(tc.integrand, out, "x"); got != renderedMatch {
				t.Errorf("verdict %v on %q", got, out)
			}
			// The same answer with the plain integrand takes the other sign.
			plain, _, ok := transportAnswerRadicalsToIntegrandDetailed(tc.answer, tc.plainIntegrand, "x")
			if !ok || !strings.Contains(plain, tc.wantPlain) || strings.Contains(plain, "-((") {
				t.Errorf("plain integrand: ok=%v transported %q, want %q and no negated radical", ok, plain, tc.wantPlain)
			}
			if got := verifyRenderedRootSumNumeric(tc.plainIntegrand, plain, "x"); got != renderedMatch {
				t.Errorf("plain integrand: verdict %v on %q", got, plain)
			}
			// And the two transported answers are different.
			if plain == out {
				t.Errorf("both signs gave %q", out)
			}
		})
	}
}

// (T3) Independent answers are left alone: the radicals of these answers are the integrand's own,
// or Kummer-independent of them, so there is nothing to transport, and they stay what they were.
func TestTransportRootSumLeavesIndependentAnswersAlone(t *testing.T) {
	for _, tc := range []struct{ name, integrand, answer string }{
		{
			name:      "gpe6",
			integrand: gpe6Integrand,
			answer:    "Σ_{z: z^2 + 2*a + 2*sqrt(a^2 + 1) = 0} ((1/2)*z)*log(sqrt((-x^2 - 1)*a + x^3 + x) + z*a^2 + (-z*sqrt(a^2 + 1) - z*x)*a + z*x*sqrt(a^2 + 1))",
		},
		{
			name:      "rational denominator x^6+x+1",
			integrand: "1/(x^6+x+1)",
			answer:    "Σ_{z: 43531*z^6 + 1875*z^4 + 1000*z^3 + 225*z^2 + 24*z + 1 = 0} z*log((5*z + 1)*x + 6*z)",
		},
		{
			name:      "sqrt(2-x^2)/(x^3-3)",
			integrand: "sqrt(2-x^2)/(x^3-3)",
			answer:    "Σ_{z: 59049*z^6 + 486*z^2 + 1 = 0} z*log(((-623295*z^5 + 8748*z^4 + 486*z^3 + 432*z^2 - 5253*z + 82) / (x + 1))*sqrt(-x^2 + 2) + ((-288684*z^5 - 1458*z^4 + 1701*z^3 - 297*z^2 - 2355*z + 5)*x + 334611*z^5 - 10206*z^4 + 1215*z^3 - 729*z^2 + 2898*z - 77) / (x + 1))",
		},
		{
			name:      "hand answer for 1/((x-3)*sqrt(2*x^2-2*x-1))",
			integrand: "1/((x-3)*sqrt(2*x^2-2*x-1))",
			answer:    "Σ_{z: z^2 - 1/11 = 0} ((1/2)*z)*log(sqrt(2*x^2 - 2*x - 1) - 5*z*x + 4*z)",
		},
		{
			// A radical that is Kummer-independent of the integrand's is a new generator: it is
			// kept exactly as written, so there is nothing to rewrite.
			name:      "independent generator sqrt(x^2-1)",
			integrand: "1/(x^2+1)",
			answer:    "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)",
		},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if out, exact, ok := transportAnswerRadicalsToIntegrandDetailed(tc.answer, tc.integrand, "x"); ok || exact || out != "" {
				t.Errorf("an answer with nothing to transport was rewritten: ok=%v exact=%v %q", ok, exact, out)
			}
			if out, why := transportRootSumAnswerRadicalsWhy(tc.answer, tc.integrand, "x"); out != "" || why != rsWhyPlan {
				t.Errorf("transportRootSumAnswerRadicalsWhy: out=%q why=%q, want a decline for lack of anything to rewrite", out, why)
			}
		})
	}

	// And through the pipeline: the outcome is exactly what the routes produced.
	for _, integrand := range []string{"1/(x^6+x+1)", "sqrt(2-x^2)/(x^3-3)", "1/((x-3)*sqrt(2*x^2-2*x-1))"} {
		prior, err := integrateExprUntransported(integrand, "x", nil)
		if err != nil || prior == nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		out, err := IntegrateExpr(integrand, "x", nil)
		if err != nil || out == nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if out.Formatted != prior.Formatted {
			t.Errorf("%s: the transport rewrote %q into %q", integrand, prior.Formatted, out.Formatted)
		}
		if out.Certificate != nil && strings.Contains(out.Certificate.Reason, "transported") {
			t.Errorf("%s: the Reason claims a transport: %q", integrand, out.Certificate.Reason)
		}
	}
}

// (T4) Declines. Every string below is a minimal modification of one that DOES transport (the
// control), so each decline is the named defect and not a failure elsewhere.
func TestTransportRootSumDeclines(t *testing.T) {
	const (
		baseIntegrand = "1/(x*sqrt(-1+x)*sqrt(1+x))"
		baseAnswer    = "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)"
	)
	if out, ok := transportRootSumAnswerRadicals(baseAnswer, baseIntegrand, "x"); !ok || out == baseAnswer {
		t.Fatalf("the control does not transport: ok=%v %q", ok, out)
	}
	if out, ok := transportRootSumAnswerRadicals("log(x) + "+baseAnswer, "1/x + "+baseIntegrand, "x"); !ok || !strings.Contains(out, "log(x) + Σ_{z:") {
		t.Fatalf("the control with a template function does not transport: ok=%v %q", ok, out)
	}
	if _, ok := planSqrtTransport(mx1lParse(t, "sqrt(x+1)*sqrt(x+2)*sqrt(x+3)*sqrt(x+4)*sqrt(x+5)*sqrt(x+6)*sqrt(x+7)"),
		[]ast.Expr{mx1lParse(t, "sqrt((x+1)*(x+2)) + sqrt((x+2)*(x+3)) + sqrt((x+3)*(x+4)) + sqrt((x+4)*(x+5)) + sqrt((x+5)*(x+6)) + sqrt((x+6)*(x+7))")},
		nil, "x", nil); !ok {
		t.Fatal("the control with six rewrites does not plan")
	}

	// The COMPACT spelling "Σ_{z:P=0}" used to be a decline here (rsWhyNotRootSum) because
	// extractNumericRootSums read only "P = 0". Ferratica-7ijn (done with Ferratica-23vv)
	// makes the extractor accept "=0", so the compact form is read exactly like the spaced one and now
	// transports; the expectation that it declined pinned the limitation, not a property.
	const compactAnswer = "Σ_{z:z^2+1=0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)"
	if out, ok := transportRootSumAnswerRadicals(compactAnswer, baseIntegrand, "x"); !ok || !strings.Contains(out, "sqrt(-1 + x)*sqrt(1 + x)") {
		t.Fatalf("the compact spelling must transport like the spaced one: ok=%v %q", ok, out)
	} else if v := verifyRenderedRootSumNumeric(baseIntegrand, out, "x"); v != renderedMatch {
		t.Fatalf("the transported compact answer %q must verify, got %v", out, v)
	}

	for _, tc := range []struct{ name, integrand, answer, why string }{
		{"radicand mentions the bound root", baseIntegrand, "Σ_{z: z^2 + 1 = 0} z*log(sqrt(x^2 - 1 + z) + z)", rsWhyBoundRadicand},
		{"radicand mentions the bound root, power form", baseIntegrand, "Σ_{z: z^2 + 1 = 0} z*log((x^2 - 1 + z)^(3/2) + z)", rsWhyBoundRadicand},
		{"radicand is the bound root alone (a constant, invisible to the Kummer analysis)", baseIntegrand, "Σ_{z: z^2 + 1 = 0} sqrt(z)*log(sqrt(x^2 - 1) + z)", rsWhyBoundRadicand},
		{"non-square root in the answer", baseIntegrand, "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log((x^2 - 1)^(1/3) + z)", rsWhyPlan},
		{"non-square root in the integrand", "x^(1/3)/(x*sqrt(-1+x)*sqrt(1+x))", baseAnswer, rsWhyPlan},
		{"cbrt in the integrand", "cbrt(x)/(x*sqrt(-1+x)*sqrt(1+x))", baseAnswer, rsWhyPlan},
		{"Kummer-dependent integrand radicals", "sqrt(x)*sqrt(x+1)/x + sqrt(x^2+x)/x", baseAnswer, rsWhyPlan},
		{"nested radicand in the answer", baseIntegrand, "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(sqrt(x^2 - 1) + 1) + z)", rsWhyPlan},
		{"nested radicand in the integrand", "1/(x*sqrt(-1+x)*sqrt(1+sqrt(x)))", baseAnswer, rsWhyPlan},
		{"integrand contains the bound symbol", "z/(x*sqrt(-1+x)*sqrt(1+x))", baseAnswer, rsWhyBoundVariable},
		{"bound symbol differs only by case from an integrand symbol", "Z/(x*sqrt(-1+x)*sqrt(1+x))", baseAnswer, rsWhyBoundVariable},
		{"defining polynomial mentions the variable", baseIntegrand, "Σ_{z: z^2 + x = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)", rsWhyBoundVariable},
		{"bound symbol is the variable", baseIntegrand, "Σ_{x: x^2 + 1 = 0} ((1/2)*x)*log(sqrt(x^2 - 1) + x)", rsWhyBoundVariable},
		{"defining polynomial with a foreign radical", baseIntegrand, "Σ_{z: z^2 - sqrt(a^2 - 1) = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)", rsWhyForeignRadical},
		{"defining polynomial with a radical in the root", baseIntegrand, "Σ_{z: z^2 - sqrt(z) = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)", rsWhyBoundRadicand},
		{"a parameter that differs only by case from the bound root", baseIntegrand, "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z*Z)", rsWhyParamCase},
		{"two-line canonical/explicit display", baseIntegrand, "Canonical: " + baseAnswer + "\nExplicit: " + baseAnswer, rsWhyNotRootSum},
		{"RootSum( notation", baseIntegrand, "RootSum(z^2 + 1, z -> ((1/2)*z)*log(sqrt(x^2 - 1) + z))", rsWhyNotRootSum},
		{"unbalanced block", baseIntegrand, "Σ_{z: z^2 + 1 = 0 ((1/2)*z)*log(sqrt(x^2 - 1) + z)", rsWhyNotRootSum},
		{"body is not c*log(v)", baseIntegrand, "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*sqrt(x^2 - 1)", rsWhyNotRootSum},
		{"a percent sign in the template", baseIntegrand, "2%3 + " + baseAnswer, rsWhyTemplate},
		{"template function the evaluator cannot evaluate", "1/(sqrt(-1+x)*sqrt(1+x)) + " + baseIntegrand, "acsch(x) + " + baseAnswer, rsWhyNoSign},
		{"a corrupted coefficient: neither sign verifies", baseIntegrand, "Σ_{z: z^2 + 1 = 0} ((1/3)*z)*log(sqrt(x^2 - 1) + z)", rsWhyNoSign},
		{"a corrupted argument: neither sign verifies", baseIntegrand, "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + 2*z)", rsWhyNoSign},
		{"a corrupted defining polynomial: neither sign verifies", baseIntegrand, "Σ_{z: z^2 + 2 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)", rsWhyNoSign},
		{"more than six rewrites",
			"sqrt(x+1)*sqrt(x+2)*sqrt(x+3)*sqrt(x+4)*sqrt(x+5)*sqrt(x+6)*sqrt(x+7)",
			"Σ_{z: z^2 + 1 = 0} z*log(sqrt((x+1)*(x+2)) + sqrt((x+2)*(x+3)) + sqrt((x+3)*(x+4)) + sqrt((x+4)*(x+5)) + sqrt((x+5)*(x+6)) + sqrt((x+6)*(x+7)) + sqrt((x+1)*(x+7)) + z)", rsWhyPlan},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if out, why := transportRootSumAnswerRadicalsWhy(tc.answer, tc.integrand, "x"); out != "" || !strings.HasPrefix(why, tc.why) {
				t.Errorf("expected a decline (%s), got out=%q why=%q", tc.why, out, why)
			}
			if out, ok := transportRootSumAnswerRadicals(tc.answer, tc.integrand, "x"); ok || out != "" {
				t.Errorf("expected a decline, got ok=%v %q", ok, out)
			}
			if out, exact, ok := transportAnswerRadicalsToIntegrandDetailed(tc.answer, tc.integrand, "x"); ok || exact || out != "" {
				t.Errorf("transportAnswerRadicalsToIntegrandDetailed: ok=%v exact=%v %q", ok, exact, out)
			}
		})
	}

	// A rendered display with no Sigma block is not this transport's business, and the old
	// decline of the parser-hostile notations stands.
	for _, ans := range []string{"RootSum(z^2 + 1, z -> z)", "Σ{z}"} {
		if _, _, ok := transportAnswerRadicalsToIntegrandDetailed(ans, baseIntegrand, "x"); ok {
			t.Errorf("%q was transported", ans)
		}
	}
}

func mx1lParse(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%q does not parse: %v", s, errs)
	}
	return e
}

// (T5) Round trip. The pieces of a block that are not rewritten survive byte for byte, the
// extractor recovers the block with the expected ASTs, and a multi-block template keeps its
// placeholder order and the parenthesisation that delimits each block.
func TestTransportRootSumRoundTrip(t *testing.T) {
	const answer = "sqrt(x^2 - 1) + Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) - z)"
	tmpl, blocks, err := extractNumericRootSums(answer)
	if err != nil || len(blocks) != 1 {
		t.Fatalf("extract: %v, %d blocks", err, len(blocks))
	}
	b := blocks[0]
	if tmpl != "sqrt(x^2 - 1) + %s" || b.zVar != "z" || b.condSrc != "z^2 + 1 = 0" || b.coeffSrc != "((1/2)*z)" ||
		b.argSrc != "sqrt(x^2 - 1) - z" || b.src != "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) - z)" {
		t.Errorf("source texts not recovered: tmpl=%q zVar=%q cond=%q coeff=%q arg=%q src=%q", tmpl, b.zVar, b.condSrc, b.coeffSrc, b.argSrc, b.src)
	}
	if formatExpr(b.rootPoly) != "z^2 + 1" || formatExpr(b.coeff) != formatExpr(mx1lParse(t, "(1/2)*z")) ||
		formatExpr(b.arg) != formatExpr(mx1lParse(t, "sqrt(x^2 - 1) - z")) {
		t.Errorf("block ASTs: P=%s coeff=%s arg=%s", formatExpr(b.rootPoly), formatExpr(b.coeff), formatExpr(b.arg))
	}

	// End to end: the coefficient and the condition are not touched, so they come out byte for byte.
	out, ok := transportRootSumAnswerRadicals(answer, "sqrt(-1+x)*sqrt(1+x)/x", "x")
	want := "sqrt(-1 + x)*sqrt(1 + x) + Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) - z)"
	if !ok || out != want {
		t.Fatalf("transported %q (ok=%v), want %q", out, ok, want)
	}
	_, out2, err := extractNumericRootSums(out)
	if err != nil || len(out2) != 1 || out2[0].condSrc != "z^2 + 1 = 0" || out2[0].coeffSrc != "((1/2)*z)" {
		t.Errorf("round trip lost the untouched parts: %v %+v", err, out2)
	}

	// renderTransportedRootSum on a two-block template.
	const two = "2*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)) - Σ_{w: w^2 - 2 = 0} w*log(sqrt(x^2 - 1)*w + 1)"
	tmpl2, blocks2, err := extractNumericRootSums(two)
	if err != nil || len(blocks2) != 2 || tmpl2 != "2*(%s) - %s" {
		t.Fatalf("two-block extract: %v %q %d", err, tmpl2, len(blocks2))
	}
	tAST, _, err := rsBuildEnvExpr(two)
	if err != nil {
		t.Fatal(err)
	}
	// The rewrite: sqrt(x^2 - 1) -> sqrt(-1 + x)*sqrt(1 + x), applied to the blocks only.
	repl := func(rad ast.Expr) (ast.Expr, bool) {
		if formatExpr(rad) == "x^2 - 1" {
			return mx1lParse(t, "sqrt(-1 + x)*sqrt(1 + x)"), true
		}
		return nil, false
	}
	coeffs := make([]ast.Expr, 2)
	args := make([]ast.Expr, 2)
	for i, blk := range blocks2 {
		coeffs[i] = substituteSqrtRadicals(blk.coeff, "x", repl)
		args[i] = substituteSqrtRadicals(blk.arg, "x", repl)
	}
	got, ok := renderTransportedRootSum(tmpl2, tAST, tAST, blocks2, coeffs, args)
	wantTwo := "2*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)) - Σ_{w: w^2 - 2 = 0} w*log(sqrt(-1 + x)*sqrt(1 + x)*w + 1)"
	if !ok || got != wantTwo {
		t.Fatalf("two blocks, template unchanged: ok=%v\n got  %q\n want %q", ok, got, wantTwo)
	}
	if _, bl, err := extractNumericRootSums(got); err != nil || len(bl) != 2 || bl[0].zVar != "z" || bl[1].zVar != "w" {
		t.Errorf("rendered two-block answer does not round trip in order: %v %+v", err, bl)
	}

	// A template that changes: the placeholders must come back in index order, each once, and a
	// block that is a factor (not an operand of + or -) is parenthesised.
	tNew := substituteSqrtRadicals(mx1lParse(t, "2*rsblk(0) - rsblk(1) + sqrt(x^2 - 1)"), "x", repl)
	got, ok = renderTransportedRootSum(tmpl2, tAST, tNew, blocks2, coeffs, args)
	if !ok || !strings.HasPrefix(got, "2*(Σ_{z: z^2 + 1 = 0} ") || !strings.Contains(got, ") - Σ_{w: w^2 - 2 = 0} ") ||
		!strings.HasSuffix(got, " + sqrt(-1 + x)*sqrt(1 + x)") {
		t.Errorf("changed template: ok=%v %q", ok, got)
	}
	// Swapped placeholders, a duplicated one and a missing one are declined, never repaired.
	for name, bad := range map[string]string{
		"swapped":    "2*rsblk(1) - rsblk(0)",
		"duplicated": "2*rsblk(0) - rsblk(0)",
		"missing":    "2*rsblk(0)",
		"extra":      "2*rsblk(0) - rsblk(1) + rsblk(2)",
	} {
		if got, ok := renderTransportedRootSum(tmpl2, tAST, mx1lParse(t, bad), blocks2, coeffs, args); ok {
			t.Errorf("%s: rendered %q", name, got)
		}
	}
	// A block under a unary minus, a power and a function argument is parenthesised too.
	for name, tc := range map[string]struct{ tmpl, contains string }{
		"unary minus": {"-rsblk(0) + rsblk(1)", "-(Σ_{z:"},
		"function":    {"sqrt(rsblk(0)) + rsblk(1)", "sqrt((Σ_{z:"},
		"quotient":    {"rsblk(0)/(1 + rsblk(1))", "(Σ_{z:"},
	} {
		got, ok := renderTransportedRootSum(tmpl2, tAST, mx1lParse(t, tc.tmpl), blocks2, coeffs, args)
		if !ok || !strings.Contains(got, tc.contains) {
			t.Errorf("%s: ok=%v %q, want it to contain %q", name, ok, got, tc.contains)
		}
	}
	// A rewritten coefficient is parenthesised (the extractor splits at the first depth-0 "*log(").
	coeffs2 := []ast.Expr{mx1lParse(t, "z*sqrt(-1 + x)*sqrt(1 + x)"), coeffs[1]}
	got, ok = renderTransportedRootSum(tmpl2, tAST, tAST, blocks2, coeffs2, args)
	if !ok || !strings.Contains(got, "} (z*sqrt(-1 + x)*sqrt(1 + x))*log(") {
		t.Errorf("rewritten coefficient: ok=%v %q", ok, got)
	}
	// An argument or coefficient that does not survive the round trip is declined.
	broken := &ast.Symbol{Name: "a)+(b"} // prints as text that cannot be read back
	if got, ok := renderTransportedRootSum(tmpl2, tAST, tAST, blocks2, coeffs, []ast.Expr{broken, args[1]}); ok {
		t.Errorf("an argument that does not survive the round trip was rendered: %q", got)
	}
}

// The numeric sign test is the acceptance rule: it passes exactly the right sign, refuses the
// wrong one, and refuses a candidate whose roots or symbols it cannot evaluate.
func TestRootSumTransportCheck(t *testing.T) {
	const integrand = "1/(x*sqrt(-1+x)*sqrt(1+x))"
	good := "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)"
	bad := "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(-(sqrt(-1 + x)*sqrt(1 + x)) + z)"
	merged := "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)"
	if ok, why := rootSumTransportCheck(good, integrand, "x", nil); !ok {
		t.Errorf("the right sign was refused: %s", why)
	}
	for name, cand := range map[string]string{"wrong sign": bad, "merged radical": merged} {
		if ok, why := rootSumTransportCheck(cand, integrand, "x", nil); ok || !strings.Contains(why, "D(candidate) != integrand") {
			t.Errorf("%s: accepted or refused for the wrong reason: ok=%v %q", name, ok, why)
		}
	}
	if ok, _ := rootSumTransportCheck("Σ_{z: z^2 + x = 0} z*log(x + z)", "1/x", "x", nil); ok {
		t.Error("a defining polynomial that mentions the variable was accepted")
	}
	if ok, _ := rootSumTransportCheck(good, integrand+"+q", "x", nil); ok {
		t.Error("an unbound parameter was accepted")
	}
	if ok, _ := rootSumTransportCheck("log(x)", integrand, "x", nil); ok {
		t.Error("a non-root-sum candidate was accepted")
	}
}

// Recording: a root-sum transport is numeric-only. It never upgrades a status, says in the Reason
// how it was accepted, and retires a stale refutation of the pre-transport string to an explicit
// skip whose wording is the root-sum one.
func TestRecordTransportedRootSumIsNumericOnly(t *testing.T) {
	const (
		integrand   = "1/(x*sqrt(-1+x)*sqrt(1+x))"
		merged      = "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)"
		transported = "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)"
	)
	fresh := func() *IntegrationOutcome {
		o := ea3fRefutedOutcome()
		o.Expr, o.Formatted = integrand, merged
		return o
	}

	// A stale refutation is retired to a skip; nothing is upgraded.
	o := fresh()
	recordTransportedAnswer(o, merged, transported, false)
	v := o.Certificate.Verification
	if o.Formatted != transported || v == nil || !v.Skipped || !v.IsSkipped() || v.Error != nil || strings.Contains(v.Details, "refuted:") {
		t.Fatalf("the stale refutation was not retired to a skip: %+v", o)
	}
	if v.Details != radicalTransportRootSumNumericOnlyDetails {
		t.Errorf("skip details = %q, want the root-sum wording", v.Details)
	}
	if o.Status != IntegrationStatusUnsupported || o.Semantics != IntegrationSemanticUnsupported || o.Certificate.Verified {
		t.Errorf("a root-sum transport upgraded the outcome: %v/%v verified=%v", o.Status, o.Semantics, o.Certificate.Verified)
	}
	r := o.Certificate.Reason
	if !strings.Contains(r, radicalTransportRootSumNumericNote) || strings.Contains(r, radicalTransportExactNote) || strings.Contains(r, radicalTransportNumericNote) {
		t.Errorf("Reason must carry the root-sum note and neither of the others: %q", r)
	}
	if !strings.Contains(r, "was refuted") || !strings.Contains(r, merged) {
		t.Errorf("Reason lost the retired refutation: %q", r)
	}

	// A prior pass or skip is kept as it was.
	p := fresh()
	prior := &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}
	p.Certificate.Verification, p.Certificate.Verified = prior, true
	p.Status, p.Semantics = IntegrationStatusSuccess, IntegrationSemanticProvedElementary
	recordTransportedAnswer(p, merged, transported, false)
	if p.Certificate.Verification != prior || p.Status != IntegrationStatusSuccess || !strings.Contains(p.Certificate.Reason, radicalTransportRootSumNumericNote) {
		t.Errorf("a prior pass was disturbed: %+v", p.Certificate)
	}
	// ... but the Reason says whose record it is: the numeric note alone ("no exact certificate
	// exists") would contradict a retained Verified=true with certificate-like Details.
	for _, want := range []string{"retained verification record", "✓ verified: D(integral) = integrand", "pre-transport form " + merged, "not a certificate of the returned answer"} {
		if !strings.Contains(p.Certificate.Reason, want) {
			t.Errorf("Reason lacks %q: %q", want, p.Certificate.Reason)
		}
	}
	s := ea3fSkippedOutcome()
	skip := s.Certificate.Verification
	recordTransportedAnswer(s, merged, transported, false)
	if s.Certificate.Verification != skip || s.Status != IntegrationStatusUnsupported {
		t.Errorf("a prior skip was disturbed: %+v", s.Certificate)
	}

	// The plain numeric note is still chosen for an answer that is not a root sum.
	q := fresh()
	recordTransportedAnswer(q, merged, ea3fSynthTransportedAns, false)
	if !strings.Contains(q.Certificate.Reason, radicalTransportNumericNote) || strings.Contains(q.Certificate.Reason, radicalTransportRootSumNumericNote) {
		t.Errorf("a non-root-sum numeric transport must keep the plain note: %q", q.Certificate.Reason)
	}

	// End to end through transportOutcomeRadicals on the synthetic outcome.
	e := fresh()
	transportOutcomeRadicals(e, integrand, "x")
	if e.Formatted != transported {
		t.Fatalf("transportOutcomeRadicals returned %q, want %q", e.Formatted, transported)
	}
	if e.Status != IntegrationStatusUnsupported || e.Certificate.Verified || !e.Certificate.Verification.IsSkipped() {
		t.Errorf("record after the transport: %v verified=%v %+v", e.Status, e.Certificate.Verified, e.Certificate.Verification)
	}

	// The skip wording must be an unmistakable skip and never read as a refutation.
	sv := &VerificationResult{Valid: true, Skipped: true, Details: radicalTransportRootSumNumericOnlyDetails}
	if !sv.IsSkipped() || strings.Contains(radicalTransportRootSumNumericOnlyDetails, "refuted:") {
		t.Errorf("the root-sum skip wording is ambiguous: %q", radicalTransportRootSumNumericOnlyDetails)
	}
}

// The behaviour-preserving refactor of the plain transport: planSqrtTransport and
// applySqrtTransport reproduce a transport by hand (the two signs of one rewrite).
func TestPlanAndApplySqrtTransport(t *testing.T) {
	integrand := mx1lParse(t, "1/(sqrt(-1+x)*sqrt(1+x))")
	answer := mx1lParse(t, "log(x + sqrt(x^2 - 1))")
	rw, ok := planSqrtTransport(integrand, []ast.Expr{answer}, nil, "x", nil)
	if !ok || len(rw) != 1 || formatExpr(rw[0].atom.radicand) != "x^2 - 1" {
		t.Fatalf("plan: ok=%v %+v", ok, rw)
	}
	pos, pre := applySqrtTransport(answer, rw, 0, "x", nil)
	neg, _ := applySqrtTransport(answer, rw, 1, "x", nil)
	if formatExpr(pos) != "log(x + sqrt(-1 + x)*sqrt(1 + x))" || formatExpr(neg) != "log(x - sqrt(-1 + x)*sqrt(1 + x))" && formatExpr(neg) != "log(x + -(sqrt(-1 + x)*sqrt(1 + x)))" {
		t.Errorf("signs: %q / %q", formatExpr(pos), formatExpr(neg))
	}
	if formatExpr(pre) == formatExpr(answer) {
		t.Error("the pre-cancellation form is unchanged")
	}
	// Nothing to rewrite, a non-square root, and Kummer-dependent integrand radicals decline.
	for name, tc := range map[string]struct{ integrand, answer string }{
		"own radicals":      {"1/(sqrt(-1+x)*sqrt(1+x))", "log(x + sqrt(-1+x)*sqrt(1+x))"},
		"cube root":         {"1/(sqrt(-1+x)*sqrt(1+x))", "log(x + (x^2-1)^(1/3))"},
		"dependent radical": {"sqrt(x)*sqrt(x+1) + sqrt(x^2+x)", "log(x + sqrt(x^2 - 1))"},
		"no radical":        {"1/(sqrt(-1+x)*sqrt(1+x))", "log(x)"},
	} {
		if rw, ok := planSqrtTransport(mx1lParse(t, tc.integrand), []ast.Expr{mx1lParse(t, tc.answer)}, nil, "x", nil); ok {
			t.Errorf("%s: planned %+v", name, rw)
		}
	}
}

// --- review round (Ferratica-mx1l) ----------------------------------------------------------

// A parameter-only radical sqrt(a) sits exactly on its principal cut at every NEGATIVE binding of
// a. The sign test used to see all 22 samples of that binding as unusable (in the integrand and in
// the answer alike), required 2/3 of them to agree, and so refused the CORRECT sign (and the
// wrong one, as a mismatch): the merged, branch-wrong answer shipped. sqrt(a) is a pure constant
// with an exactly zero imaginary part, which both evaluators place on the closed top of the cut.
func TestTransportRootSumParameterOnlyRadical(t *testing.T) {
	const (
		integrand = "sqrt(a)/(x*sqrt(-1+x)*sqrt(1+x))"
		merged    = "(sqrt(a))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z))"
		want      = "(sqrt(a))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z))"
	)
	out, why := transportRootSumAnswerRadicalsWhy(merged, integrand, "x")
	if why != "" || out != want {
		t.Fatalf("transport: out=%q why=%q, want %q", out, why, want)
	}
	// The sign test passes the correct candidate, with BOTH bindings fully usable ...
	if ok, why := rootSumTransportCheck(want, integrand, "x", []string{"a"}); !ok {
		t.Errorf("the correct candidate was refused: %s", why)
	}
	res, err := rsRenderedAgreement(integrand, want, "x", radicalTransportBindings([]string{"a"}), radicalTransportSamples)
	if err != nil || len(res) != 2 {
		t.Fatalf("rsRenderedAgreement: %+v, %v", res, err)
	}
	for bi, r := range res {
		if r.usable != len(radicalTransportSamples) || r.agree != r.usable || r.mismatch {
			t.Errorf("binding %d: %+v, want every sample usable and agreeing", bi, r)
		}
	}
	// ... and refuses the wrong sign (for a < 0 as for a > 0 the merged form is minus the integrand
	// on Re x < -1).
	wrong := "(sqrt(a))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(-(sqrt(-1 + x)*sqrt(1 + x)) + z))"
	if ok, _ := rootSumTransportCheck(wrong, integrand, "x", []string{"a"}); ok {
		t.Error("the wrong sign was accepted")
	}
	// Variations: the constant radical in the denominator, negated, as a power, inside a template.
	for _, tc := range []struct{ integrand, merged string }{
		{"1/(x*sqrt(a)*sqrt(-1+x)*sqrt(1+x))", "((1)/(sqrt(a)))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z))"},
		{"sqrt(-a)/(x*sqrt(-1+x)*sqrt(1+x))", "(sqrt(-a))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z))"},
		{"b^(3/2)/(x*sqrt(-1+x)*sqrt(1+x))", "(b^(3/2))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z))"},
		{"sqrt(a)/(x*sqrt(-1+x)*sqrt(1+x)) + 1/x", "(sqrt(a))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)) + log(x)"},
	} {
		if out, why := transportRootSumAnswerRadicalsWhy(tc.merged, tc.integrand, "x"); why != "" || strings.Contains(out, "sqrt(x^2 - 1)") {
			t.Errorf("%s: out=%q why=%q", tc.integrand, out, why)
		} else if got := verifyRenderedRootSumNumeric(tc.integrand, out, "x"); got != renderedMatch {
			t.Errorf("%s: transported answer %q has verdict %v", tc.integrand, out, got)
		}
	}
}

// Parameters that differ only by case are two parameters (RUBI's A, B, a, b). The transport used
// to decline every such answer, leaving the branch-wrong merged Sigma in place.
func TestTransportRootSumParametersDifferingOnlyByCase(t *testing.T) {
	for _, tc := range []struct {
		name, integrand, merged string
	}{
		{"A and a", "A/(x*sqrt(-1+x)*sqrt(1+x)) + a",
			"A*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)) + a*x"},
		{"A and a inside the radicals", "(2*x + A + a)/(2*sqrt(x+A)*sqrt(x+a)*((x+A)*(x+a)+1))",
			"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt((x + A)*(x + a)) + z)"},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if got := verifyRenderedRootSumNumeric(tc.integrand, tc.merged, "x"); got != renderedMismatch {
				t.Fatalf("the merged answer was expected to be refuted, got %v", got)
			}
			out, why := transportRootSumAnswerRadicalsWhy(tc.merged, tc.integrand, "x")
			if why != "" {
				t.Fatalf("declined: %s", why)
			}
			if got := verifyRenderedRootSumNumeric(tc.integrand, out, "x"); got != renderedMatch {
				t.Errorf("transported %q has verdict %v", out, got)
			}
			if f := rootSumForeignRadicals(t, out, tc.integrand, "x"); len(f) != 0 {
				t.Errorf("foreign radicals %v left in %q", f, out)
			}
		})
	}
	// A and a are not conflated: in the second integrand the radicals sqrt(x+A) and sqrt(x+a) are
	// different, and the transport keeps BOTH (a conflated analysis would have taken sqrt(x+A)*
	// sqrt(x+a) for the perfect square x+a).
	out, _ := transportRootSumAnswerRadicals("Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt((x + A)*(x + a)) + z)",
		"(2*x + A + a)/(2*sqrt(x+A)*sqrt(x+a)*((x+A)*(x+a)+1))", "x")
	if !strings.Contains(out, "sqrt(x + A)*sqrt(x + a)") {
		t.Errorf("transport conflated A and a: %q", out)
	}
	// What is still refused is a parameter that collides with a bound root variable up to case.
	if _, why := transportRootSumAnswerRadicalsWhy("Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z*Z)",
		"1/(x*sqrt(-1+x)*sqrt(1+x))", "x"); why != rsWhyParamCase {
		t.Errorf("a parameter colliding with the bound root: why = %q", why)
	}
}

// The RUBI suites call IntegrateStringWithParams for every entry that declares parameters, and the
// sqrt(a + b/x^n) family goes through it. The answers must be the transported ones on that path
// too, exactly as on the undeclared path.
func TestTransportRootSumWithDeclaredParameters(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		kind      rsTransportKind
	}{
		{"sqrt(a+b/x)", []string{"a", "b"}, rsTransportTop},
		{"1/(x*sqrt(a+b/x))", []string{"a", "b"}, rsTransportTop},
		{"x*sqrt(a+b/x)", []string{"a", "b"}, rsTransportTop},
		{"sqrt(a+b/x)/x", []string{"a", "b"}, rsTransportTop},
		{"x/sqrt(a+b/x)", []string{"a", "b"}, rsTransportTop},
		{"1/(x*sqrt(-a+b/x^2))", []string{"a", "b"}, rsTransportNested},
		{"sqrt(a+b/x^3)/x", []string{"a", "b"}, rsTransportNested},
		{"1/((x+c)*sqrt(x-1)*sqrt(x+1))", []string{"c"}, rsTransportTop},
		{"sqrt(a)/(x*sqrt(-1+x)*sqrt(1+x))", []string{"a"}, rsTransportTop},
		{"A/(x*sqrt(-1+x)*sqrt(1+x)) + a", []string{"A", "a"}, rsTransportTop},
		{"sqrt(a+A/x)", []string{"A", "a"}, rsTransportTop},
		// a declared parameter that the integrand does not mention
		{"1/(x*sqrt(-1+x)*sqrt(1+x))", []string{"unused"}, rsTransportTop},
	} {
		tc := tc
		t.Run(fmt.Sprintf("%s %v", tc.integrand, tc.params), func(t *testing.T) {
			opts := func() *IntegrateOptions {
				return &IntegrateOptions{
					Params: append([]string(nil), tc.params...), AllowSplit: true, AllowHeuristics: true,
					Verify: true, DisplayMode: AlgebraicLogDisplayExplicit,
				}
			}
			prior, err := integrateExprUntransported(tc.integrand, "x", opts())
			if err != nil || prior == nil {
				t.Fatalf("integrateExprUntransported: %v / %v", prior, err)
			}
			out, err := IntegrateExpr(tc.integrand, "x", opts())
			if err != nil || out == nil || out.Certificate == nil {
				t.Fatalf("IntegrateExpr: %+v / %v", out, err)
			}
			s, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams: %v", err)
			}
			if _, blocks, err := extractNumericRootSums(s); err != nil || len(blocks) == 0 {
				t.Fatalf("IntegrateStringWithParams answer %q does not extract: %v", s, err)
			}
			if got := verifyRenderedRootSumNumeric(tc.integrand, s, "x"); got != renderedMatch {
				t.Errorf("verdict %v on %q", got, s)
			}
			if f := rootSumForeignRadicals(t, s, tc.integrand, "x"); len(f) != 0 {
				t.Errorf("foreign radicals %v in %q", f, s)
			}
			if tc.kind == rsTransportTop {
				if got := verifyRenderedRootSumNumeric(tc.integrand, prior.Formatted, "x"); got != renderedMismatch {
					t.Fatalf("the untransported answer %q was expected to be refuted, got %v", prior.Formatted, got)
				}
				if !strings.Contains(out.Certificate.Reason, radicalTransportRootSumNumericNote) {
					t.Errorf("Reason lacks the root-sum transport note: %q", out.Certificate.Reason)
				}
			}
			if out.Status != prior.Status || (out.Certificate.Verified && !(prior.Certificate != nil && prior.Certificate.Verified)) {
				t.Errorf("the transport upgraded the outcome: %v -> %v, verified %v", prior.Status, out.Status, out.Certificate.Verified)
			}
		})
	}

	// The pinned string of the review: nothing in the declared-parameter path may change it.
	got, err := IntegrateStringWithParams("sqrt(a+b/x)", "x", []string{"a", "b"})
	if err != nil {
		t.Fatal(err)
	}
	if want := "x*sqrt(a + b/x) + Σ_{z: 4*a*z^2 - b^2 = 0} z*log(2*z*sqrt(a + b/x) + b)"; got != want {
		t.Errorf("IntegrateStringWithParams(sqrt(a+b/x)) = %q, want %q", got, want)
	}
}

// A pipeline answer that already carried a passing pre-transport record keeps it (nothing is
// upgraded or downgraded), and the Reason says that the record is the pre-transport string's.
func TestTransportedRootSumKeepsAPriorPassAndLabelsIt(t *testing.T) {
	const integrand = "x/((x^3+2)*sqrt(-1+x)*sqrt(1+x))"
	prior, err := integrateExprUntransported(integrand, "x", nil)
	if err != nil || prior == nil || prior.Certificate == nil {
		t.Fatalf("integrateExprUntransported: %+v / %v", prior, err)
	}
	pv := prior.Certificate.Verification
	if !prior.Certificate.Verified || pv == nil || !pv.Valid || pv.IsSkipped() {
		t.Skipf("the pipeline no longer returns a passing pre-transport record for %s (%+v)", integrand, pv)
	}
	out, err := IntegrateExpr(integrand, "x", nil)
	if err != nil || out == nil || out.Certificate == nil {
		t.Fatalf("IntegrateExpr: %+v / %v", out, err)
	}
	if out.Formatted == prior.Formatted {
		t.Fatalf("the answer was not transported: %q", out.Formatted)
	}
	if !out.Certificate.Verified || out.Certificate.Verification == nil || out.Certificate.Verification.Details != pv.Details ||
		out.Status != prior.Status || out.Semantics != prior.Semantics {
		t.Errorf("a prior pass was disturbed: %v/%v verified=%v %+v", out.Status, out.Semantics, out.Certificate.Verified, out.Certificate.Verification)
	}
	r := out.Certificate.Reason
	for _, want := range []string{radicalTransportRootSumNumericNote, "retained verification record", "pre-transport form " + prior.Formatted, "not a certificate of the returned answer"} {
		if !strings.Contains(r, want) {
			t.Errorf("Reason lacks %q:\n%s", want, r)
		}
	}
}
