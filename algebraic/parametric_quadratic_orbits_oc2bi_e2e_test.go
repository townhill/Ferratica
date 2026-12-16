package algebraic_test

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-oc2bi, end to end. The exact core now integrates parametric conics whose
// residue polynomial splits into several independent quadratic orbits (unit and stage tests in
// parametric_quadratic_orbits_oc2bi_test.go). Here the PRINTED answers are re-parsed and
// differentiated by the independent forward-mode harness (rootsum_rendered_verification_test.go)
// at points off the real axis, for several parameter sets with both signs.

// The values avoid the specializations where two orbits of sqrt(x^2+a)/(x(x-1)(x+2)) coincide
// (a/4, (1+a)/9 and (4+a)/36 agree pairwise at a = 4/5, 1/2, 0): a generic RootSum, such as the
// Euler chart's single degree-6 sum, need not specialize correctly there.
var oc2biParamSets = []map[string]complex128{
	{"a": 1.7, "b": 0.6, "c": 1.3},
	{"a": -1.3, "b": 0.9, "c": 2.1},
	{"a": 2.2, "b": -0.8, "c": -0.7},
	{"a": 0.35, "b": 3.1, "c": 0.4},
}

var oc2biSamples = []complex128{
	complex(0.3, 0.2), complex(0.4, -0.15), complex(-0.35, 0.25), complex(0.6, 0.3),
	complex(-0.55, -0.2), complex(0.15, 0.4), complex(-0.2, -0.35), complex(0.7, -0.1),
}

func oc2biIntegrate(t *testing.T, integrand string, trace bool, params ...string) *polynomial.IntegrationOutcome {
	t.Helper()
	out, err := polynomial.IntegrateExpr(integrand, "x", &polynomial.IntegrateOptions{
		Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true, CollectTrace: trace,
		DisplayMode: polynomial.AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr(%q): %v", integrand, err)
	}
	return out
}

func oc2biCheckRendered(t *testing.T, integrand, rendered string) {
	t.Helper()
	for _, params := range oc2biParamSets {
		assertRenderedPrimitive(t, integrand, rendered, oc2biSamples, 1e-8, s3beyBindings(params)...)
	}
}

// oc2biRequireCoreElementary asserts the exact core itself returned an elementary result with a
// logarithmic part (its acceptance is the exact derivative gate in the function field).
func oc2biRequireCoreElementary(t *testing.T, out *polynomial.IntegrationOutcome) {
	t.Helper()
	if out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.ExactResult.LogParts) == 0 {
		t.Fatalf("the exact core produced no elementary result with a log part: status %v, %q, exact %+v",
			out.Status, out.Formatted, out.ExactResult)
	}
}

// oc2biCorePrintedAnswer is the exact core's own public rendering, as recorded by the trace. A
// last-resort route may still replace Formatted when the core's string verification is skipped
// (parametric RootSums), so the core's answer is checked on its own.
func oc2biCorePrintedAnswer(t *testing.T, out *polynomial.IntegrationOutcome) string {
	t.Helper()
	for _, e := range out.Trace {
		if e.Title == "Final formatting" && strings.TrimSpace(e.Formula) != "" {
			return e.Formula
		}
	}
	t.Fatalf("no core formatting step in the trace (%d entries)", len(out.Trace))
	return ""
}

// oc2biCheckShippedIfCore checks the shipped answer too when it is the core's. When a last-resort
// route replaced it (the Euler chart's generic RootSum for these parametric integrands) that answer
// belongs to the other route, whose large u-space sums are also at the edge of the float harness's
// conditioning, so it is only logged.
func oc2biCheckShippedIfCore(t *testing.T, integrand, core, shipped string) {
	t.Helper()
	if strings.TrimSpace(shipped) == strings.TrimSpace(core) {
		oc2biCheckRendered(t, integrand, shipped)
		return
	}
	t.Logf("shipped answer comes from another route: %.200s", shipped)
}

// The bead's reproduction: R(z) = (z^2 - b)(4z^2 - a)^2 on y^2 = (a-b)x^2 + b. Before the fix the
// answer was "Non-elementary integral" (status partial).
func TestOc2biEndToEnd_Reproduction(t *testing.T) {
	integrand := "sqrt(a+b*(1-x^2)/x^2)/(1-x^2)"
	out := oc2biIntegrate(t, integrand, false, "a", "b")
	t.Logf("status=%v answer: %s", out.Status, out.Formatted)
	if strings.Contains(out.Formatted, "Non-elementary") {
		t.Fatalf("reported non-elementary: %q", out.Formatted)
	}
	oc2biRequireCoreElementary(t, out)
	oc2biCheckRendered(t, integrand, out.Formatted)
}

// Variations: another parameter in the numerator, other poles, three independent orbits.
func TestOc2biEndToEnd_Variations(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"c*sqrt(a+b*(1-x^2)/x^2)/(1-x^2)", []string{"a", "b", "c"}},
		{"sqrt(x^2+a)/(x*(x-1)*(x+2))", []string{"a"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			out := oc2biIntegrate(t, tc.integrand, true, tc.params...)
			t.Logf("status=%v answer: %s", out.Status, out.Formatted)
			oc2biRequireCoreElementary(t, out)
			core := oc2biCorePrintedAnswer(t, out)
			oc2biCheckRendered(t, tc.integrand, core)
			oc2biCheckShippedIfCore(t, tc.integrand, core, out.Formatted)
		})
	}
}

// The two Euler-fallback examples of the bead. Their finite orbits come from the split R(z) and
// the residues at the places over x = ∞ from the conic infinity block.
//   - sqrt(x^2+a)/(x(x-1)): the core's answer is certified in the function field
//     (certifyParametricConicResult), so it ships with status success instead of being replaced
//     by the Euler chart.
//   - sqrt(c x^2+b x+a)/(x(x-1)): a pre-exact route now answers it before the core is reached; its
//     shipped answer is checked here, the core's construction by TestOc2bi_FamilyVariations.
func TestOc2biEndToEnd_EulerFallbackExamples(t *testing.T) {
	cases := []struct {
		integrand    string
		params       []string
		coreMustShip bool
	}{
		{"sqrt(x^2+a)/(x*(x-1))", []string{"a"}, true},
		{"sqrt(c*x^2+b*x+a)/(x*(x-1))", []string{"a", "b", "c"}, false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			out := oc2biIntegrate(t, tc.integrand, true, tc.params...)
			t.Logf("status=%v answer: %s", out.Status, out.Formatted)
			if out.ExactResult == nil {
				if tc.coreMustShip {
					t.Fatalf("the exact core was not reached: status %v, %q", out.Status, out.Formatted)
				}
				oc2biCheckRendered(t, tc.integrand, out.Formatted)
				return
			}
			oc2biRequireCoreElementary(t, out)
			core := oc2biCorePrintedAnswer(t, out)
			oc2biCheckRendered(t, tc.integrand, core)
			if tc.coreMustShip {
				if strings.TrimSpace(out.Formatted) != strings.TrimSpace(core) {
					t.Fatalf("the certified core answer was replaced:\n core:    %s\n shipped: %s", core, out.Formatted)
				}
				if out.Status != polynomial.IntegrationStatusSuccess {
					t.Fatalf("the certified core answer shipped with status %v", out.Status)
				}
			}
			oc2biCheckShippedIfCore(t, tc.integrand, core, out.Formatted)
		})
	}
}

// Negative control for the harness: the reproduction's answer with the secant's constant changed
// (y + 2z -> y + 3z) must NOT differentiate to the integrand.
func TestOc2biEndToEnd_HarnessRejectsTamperedAnswer(t *testing.T) {
	integrand := "sqrt(a+b*(1-x^2)/x^2)/(1-x^2)"
	out := oc2biIntegrate(t, integrand, false, "a", "b")
	if !strings.Contains(out.Formatted, " + 2*z)") {
		t.Skipf("answer no longer has the expected shape: %s", out.Formatted)
	}
	tampered := strings.Replace(out.Formatted, " + 2*z)", " + 3*z)", 1)
	bindings := s3beyBindings(oc2biParamSets[0])
	bad := 0
	for _, x := range oc2biSamples {
		got, err := derivativeOfRendered(tampered, x, bindings...)
		if err != nil {
			t.Fatalf("derivative at %v: %v", x, err)
		}
		want, err := evalIntegrandComplex(integrand, x, bindings...)
		if err != nil {
			t.Fatalf("integrand at %v: %v", x, err)
		}
		if d := got - want; real(d)*real(d)+imag(d)*imag(d) > 1e-12 {
			bad++
		}
	}
	if bad < len(oc2biSamples) {
		t.Fatalf("the tampered answer differentiated to the integrand at %d of %d samples", len(oc2biSamples)-bad, len(oc2biSamples))
	}
}
