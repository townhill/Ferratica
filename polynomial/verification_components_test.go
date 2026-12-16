package polynomial

// Ferratica-c3q0: VerifyByDifferentiation, made branch-aware over the components of a
// function algebra (Schultz §7 Lemma 7.4; radical_components.go, radical_branch_transport.go).
//
// The measured defect: VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))",
// "log(x + sqrt(x^2 + 199*x + 9900) + 199/2)", "x") used to return Valid=true even though the
// answer is wrong for x < -100 (the integrand's OWN radicals sqrt(x+100), sqrt(x+99) and the
// answer's merged sqrt(x^2+199*x+9900) are Kummer-DEPENDENT, Corless-Jeffrey Thm 5). Every test
// below either reproduces that shape and expects a DECISIVE refutation (with a witness), or checks
// that a genuinely correct answer -- independent radicals, or a correct-on-every-branch merge, or
// an 8p61 component-integrated answer -- is left alone.

import (
	"strings"
	"testing"
)

// TestVerifyAcrossRadicalComponentsRefutesMeasuredDefect is the ticket's own repro: the answer is
// wrong for x < -100 (a real witness sits at x = -103, already noted in the ticket at
// x = -103 +- 0.1i with complex-AD relative error 2), so verification must now REFUTE it
// decisively, not silently pass.
func TestVerifyAcrossRadicalComponentsRefutesMeasuredDefect(t *testing.T) {
	res := VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))",
		"log(x + sqrt(x^2 + 199*x + 9900) + 199/2)", "x")
	if res.Valid {
		t.Fatalf("expected Valid=false for the measured defect, got %+v", res)
	}
	if res.IsSkipped() {
		t.Fatalf("expected a DECISIVE refutation, not a skip: %+v", res)
	}
	if strings.HasPrefix(res.Details, "✓") {
		t.Fatalf("Details should not read as verified: %q", res.Details)
	}
	t.Logf("Details: %s", res.Details)
}

// TestVerifyAcrossRadicalComponentsIndependentAnswerUnaffected: the same integrand with an answer
// written in the integrand's OWN (independent) radicals is genuinely correct and must still verify.
func TestVerifyAcrossRadicalComponentsIndependentAnswerUnaffected(t *testing.T) {
	res := VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))",
		"log(x + sqrt(x + 100)*sqrt(x + 99) + 199/2)", "x")
	if !res.Valid {
		t.Fatalf("expected Valid=true for the independent-radical answer, got %+v", res)
	}
}

// TestVerifyAcrossRadicalComponentsCorrectEverywhereMergeNotRefuted: sqrt(1-x)*sqrt(1+x) =
// sqrt(1-x^2) identically on all of C (opposite slopes, never both negative at once -- see
// radical_branch_transport_test.go's TestTransportAnswerRadicalsToIntegrand, which relies on the
// same fact). So the eps=-1 component of this pair FAILS the algebraic identity but is never
// REALIZED by any point the search reaches; per Corless-Jeffrey §7 that leaves the question open
// and the answer must still verify (via numericRescueOrKeep's real-axis check), not be refuted.
func TestVerifyAcrossRadicalComponentsCorrectEverywhereMergeNotRefuted(t *testing.T) {
	res := VerifyByDifferentiation("sqrt(1-x)/sqrt(1+x)", "sqrt(1 - x^2) + arcsin(x)", "x")
	if !res.Valid {
		t.Fatalf("expected Valid=true (failing component never realized), got %+v", res)
	}
	t.Logf("Details: %s", res.Details)
}

// TestVerifyAcrossRadicalComponentsRefutesVariations covers the general family the measured defect
// belongs to (CLAUDE.md §6): a shifted pair, a triple merge, and a parametric pair whose branch
// split depends on the SIGN of a parameter rather than of x. Each answer is wrong on one component
// that some real (or near-real) point realizes, so each must be refuted with a witness.
func TestVerifyAcrossRadicalComponentsRefutesVariations(t *testing.T) {
	for _, tc := range []struct {
		name, integrand, integral string
	}{
		// Same shape as the measured defect, shifted by 50: the merged log answer is wrong
		// for x < 50.
		{"shifted", "1/(sqrt(x-50)*sqrt(x-51))", "log(2*x - 101 + 2*sqrt((x-50)*(x-51)))"},
		// A triple product: sqrt(x*(x+1)*(x+2)) disagrees in sign with
		// sqrt(x)*sqrt(x+1)*sqrt(x+2) on (-2,-1) and (-1,0) (an odd number of the three
		// factors negative there).
		{"triple merge", "(3*x^2+6*x+2)/(2*sqrt(x)*sqrt(x+1)*sqrt(x+2))", "sqrt(x*(x+1)*(x+2))"},
		// The merged sqrt(x*a^2) answer is oblivious to the sign of a (a^2 is always
		// positive), but the integrand sqrt(a)*sqrt(a*x) is NOT: the answer is wrong
		// whenever a < 0, x > 0 -- only the negative binding of a realizes that component.
		{"parametric sign", "sqrt(a)*sqrt(a*x)", "(2/3)*x*sqrt(x*a^2)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			res := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
			if res.Valid {
				t.Fatalf("%s: expected Valid=false, got %+v", tc.name, res)
			}
			if res.IsSkipped() {
				t.Fatalf("%s: expected a DECISIVE refutation, not a skip: %+v", tc.name, res)
			}
			if strings.HasPrefix(res.Details, "✓") {
				t.Fatalf("%s: Details should not read as verified: %q", tc.name, res.Details)
			}
			t.Logf("%s Details: %s", tc.name, res.Details)
		})
	}
}

// TestVerifyAcrossRadicalComponentsFlagshipVerifies checks the 8p61 flagship integral's own
// answer (built from indicator functions over the SAME dependent-radical pair as the measured
// defect) against its integrand: the component machinery must accept its own correct output.
func TestVerifyAcrossRadicalComponentsFlagshipVerifies(t *testing.T) {
	expr := "sqrt(x)*sqrt(x+1) + sqrt(x^2+x)"
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(out) {
		t.Fatalf("IntegrateString(%q) = %q, expected an elementary answer", expr, out)
	}
	res := VerifyByDifferentiation(expr, out, "x")
	if !res.Valid {
		t.Fatalf("expected Valid=true for the 8p61 answer %q, got %+v", out, res)
	}
	t.Logf("Details: %s", res.Details)
}

// TestVerifyAcrossRadicalComponentsIndependentPairSkipsRoute: an integrand whose own radicals are
// independent, verified against its own IntegrateString answer, must never engage this file's
// route at all (computeSqrtComponentSplit finds no dependency), so Details must not mention
// "components".
func TestVerifyAcrossRadicalComponentsIndependentPairSkipsRoute(t *testing.T) {
	expr := "sqrt(x)*sqrt(x+1)"
	outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("IntegrateExpr(%q) error: %v", expr, err)
	}
	if strings.TrimSpace(outcome.Formatted) == "" {
		t.Fatalf("IntegrateExpr(%q) produced no formatted answer: %+v", expr, outcome)
	}
	res := VerifyByDifferentiation(expr, outcome.Formatted, "x")
	if strings.Contains(res.Details, "components") {
		t.Fatalf("independent pair incorrectly routed through the components path: %+v", res)
	}
}

// A witness must sit inside an open cell of the x-plane, never on a radicand's cut: at
// x = -99.5 + 0.2i the product (x+100)(x+99) is exactly -0.29, on the cut of its square root,
// where the principal value is only the one-sided limit (Corless-Jeffrey p.28).
func TestComponentWitnessRejectsPointsOnCuts(t *testing.T) {
	if !componentValueOnCut(complex(-0.29, 0)) || !componentValueOnCut(complex(-3, 1e-12)) || !componentValueOnCut(0) {
		t.Fatalf("values on the cut (-inf, 0] must be rejected")
	}
	if componentValueOnCut(complex(0.71, -0.4)) || componentValueOnCut(complex(-3, 0.1)) || componentValueOnCut(2.5) {
		t.Fatalf("values off the cut must be accepted")
	}
	v := VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))", "log(x + sqrt(x^2 + 199*x + 9900) + 199/2)", "x")
	if v == nil || v.Valid || strings.Contains(v.Details, "-99.5 + 0.2*i") {
		t.Fatalf("expected a refutation with an off-cut witness, got %+v", v)
	}
}

// --- Ferratica-81g2 stage 2: realizedSqrtComponents wired into verification ------------

// TestVerifyAcrossRadicalComponentsCADRealizedSimplePass: sqrt(1-x^2) and sqrt(1-x)*sqrt(1+x) agree
// exactly on the ONLY realized component (eps = +1 at every x of C and at every real x: for x > 1 both
// are +i*sqrt(x^2-1), for x < -1 likewise), so an answer written in the second spelling must verify,
// and via the CAD rather than the old undecided-fallback wording.
//
// This test used to pin 1/sqrt(x) against 2*x*sqrt(1/x), "agreeing on the only realized component
// (sqrt(1/x) = sqrt(x)/x identically on all of C -- the radicals differ only ON the cut)". The cut is
// the negative half line, and variables are real: 2*x*sqrt(1/x) = -2*sqrt(x) there, with derivative
// -1/sqrt(x) against the integrand 1/sqrt(x). That pair is now REFUTED
// (TestVerifyRefutesAntiderivativeWrongOnTheNegativeHalfLine_k0co7, Ferratica-k0co7).
func TestVerifyAcrossRadicalComponentsCADRealizedSimplePass(t *testing.T) {
	res := VerifyByDifferentiation("sqrt(1-x^2)", "(x*sqrt(1-x)*sqrt(1+x) + arcsin(x))/2", "x")
	if !res.Valid {
		t.Fatalf("expected Valid=true, got %+v", res)
	}
	if !strings.Contains(res.Details, "occur") {
		t.Fatalf("expected Details to come from the CAD (contain \"occur\"), got %q", res.Details)
	}
	t.Logf("Details: %s", res.Details)
}

// TestVerifyAcrossRadicalComponentsCADRealizedParametricPass: the same identity as
// TestVerifyAcrossRadicalComponentsCorrectEverywhereMergeNotRefuted, but with a parameter a
// dividing through: still correct on the only realized component, for generic real a.
func TestVerifyAcrossRadicalComponentsCADRealizedParametricPass(t *testing.T) {
	res := VerifyByDifferentiation("sqrt(1-a*x)/sqrt(1+a*x)", "sqrt(1-a^2*x^2)/a + arcsin(a*x)/a", "x")
	if !res.Valid {
		t.Fatalf("expected Valid=true, got %+v", res)
	}
	if !strings.Contains(res.Details, "occur") {
		t.Fatalf("expected Details to contain \"occur\", got %q", res.Details)
	}
	if !strings.Contains(res.Details, "generic") {
		t.Fatalf("expected Details to contain \"generic\" (parametric case), got %q", res.Details)
	}
	t.Logf("Details: %s", res.Details)
}

// TestVerifyAcrossRadicalComponentsCADRealizedNonParametricPass repeats
// TestVerifyAcrossRadicalComponentsCorrectEverywhereMergeNotRefuted's pair directly, checking that
// the Details string is now produced by the CAD path (contains "occur") rather than the old
// "whether they occur is undecided" numeric-rescue fallback wording.
func TestVerifyAcrossRadicalComponentsCADRealizedNonParametricPass(t *testing.T) {
	res := VerifyByDifferentiation("sqrt(1-x)/sqrt(1+x)", "sqrt(1 - x^2) + arcsin(x)", "x")
	if !res.Valid {
		t.Fatalf("expected Valid=true, got %+v", res)
	}
	if !strings.Contains(res.Details, "occur") {
		t.Fatalf("expected Details to come from the CAD (contain \"occur\"), got %q", res.Details)
	}
	t.Logf("Details: %s", res.Details)
}

// TestVerifyAcrossRadicalComponentsCADRealizedRefutation: x^3*sqrt(x^2-1)*sqrt(x^2+1) vs
// (1/6)*(x^4-1)*sqrt(x^4-1) -- D of the candidate is x^3*sqrt(x^4-1), which equals the integrand
// only on the component where sqrt(x^4-1)=sqrt(x^2-1)*sqrt(x^2+1) (England 2018, pp.200-201); the
// OTHER component is realized too (component_realization_test.go's matching table row), so this
// must be decisively refuted, not skipped.
func TestVerifyAcrossRadicalComponentsCADRealizedRefutation(t *testing.T) {
	res := VerifyByDifferentiation("x^3*sqrt(x^2-1)*sqrt(x^2+1)", "(1/6)*(x^4-1)*sqrt(x^4-1)", "x")
	if res.Valid {
		t.Fatalf("expected Valid=false, got %+v", res)
	}
	if res.IsSkipped() {
		t.Fatalf("expected a decisive result, not a skip: %+v", res)
	}
	if strings.HasPrefix(res.Details, "✓") {
		t.Fatalf("Details should not read as verified: %q", res.Details)
	}
	t.Logf("Details: %s", res.Details)
}
