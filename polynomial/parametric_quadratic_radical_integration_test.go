package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-fidq. The algebraic core returned IsElementary=false for parametric
// quadratic radicals whose primitive is an arcsin, because the residues at the places over
// x=infinity were silently reported as absent. See
// algebraic/parametric_quadratic_radical_logpart_test.go for the three coefficient-field
// defects behind it.
//
// These integrals are genus 0 and ALWAYS elementary, so a non-elementary verdict is a bug
// regardless of which route ultimately answers.
func TestParametricQuadraticRadicalCoreIsElementary(t *testing.T) {
	cases := []struct {
		expr        string
		wantContain string // substring the core's log/arctan part must contain
	}{
		// The symbolic members were pinned as arcsin(x / a), which differentiates to
		// sign(a)/sqrt(a^2-x^2) and is wrong for every a < 0. A symbol in the radicand's
		// coefficients now takes the arctan form of the same constructor, whose derivative is the
		// integrand for every parameter value (algebraic/log_part.go tryConstructArcsinhLog, CASE 2
		// and CASE 3; algebraic/quadratic_radical_symbolic_arcsin_sign_test.go checks both signs).
		{"sqrt(a^2-x^2)/x^2", "arctan("},
		{"1/sqrt(a^2-x^2)", "arctan("},
		{"1/sqrt(4*a^2-x^2)", "arctan("},
		// Rational-number coefficients keep the arcsin: there the signs of s and R are decided.
		{"sqrt(1-x^2)/x^2", "arcsin(x)"},
		{"1/sqrt(1-x^2)", "arcsin(x)"},
		{"sqrt(4-x^2)/x^2", "arcsin"},
	}
	for _, tc := range cases {
		core, err := integrateExprExactCore(tc.expr, "x", DefaultIntegrateOptions(), NoOpTracer{})
		if err != nil {
			t.Errorf("%s: core error: %v", tc.expr, err)
			continue
		}
		if core.Result == nil {
			t.Errorf("%s: nil result", tc.expr)
			continue
		}
		if !core.Result.IsElementary {
			t.Errorf("%s: core reports NON-ELEMENTARY; this genus-0 integral is always elementary", tc.expr)
			continue
		}
		var parts []string
		for _, p := range core.Result.ArctanParts {
			parts = append(parts, p.String())
		}
		for _, p := range core.Result.RealLogParts {
			parts = append(parts, p.String())
		}
		for _, p := range core.Result.LogParts {
			parts = append(parts, p.ArgPoly.String())
		}
		joined := strings.Join(parts, " | ")
		if !strings.Contains(joined, tc.wantContain) {
			t.Errorf("%s: transcendental part %q does not contain %q", tc.expr, joined, tc.wantContain)
		}
	}
}

// TestQuadraticRadicalArcsinHonoursLinearTerm pins that the arcsin branch accounts for the
// linear coefficient B of the radicand. It used to read only the constant term, so
// y^2 = -x^2+x+1 produced arcsin(x) -- derivative 1/sqrt(1-x^2), not 1/sqrt(-x^2+x+1) -- and
// certified it as an exact elementary answer.
func TestQuadraticRadicalArcsinHonoursLinearTerm(t *testing.T) {
	const expr = "1/sqrt(-x^2+x+1)"
	core, err := integrateExprExactCore(expr, "x", DefaultIntegrateOptions(), NoOpTracer{})
	if err != nil {
		t.Fatalf("%s: core error: %v", expr, err)
	}
	if core.Result == nil {
		t.Fatalf("%s: nil result", expr)
	}
	for _, p := range core.Result.ArctanParts {
		got := p.String()
		// arcsin(x) is the wrong answer; the correct one is arcsin((2x-1)/sqrt(5)).
		if strings.TrimSpace(got) == "arcsin(x)" {
			t.Fatalf("%s: emitted arcsin(x), which differentiates to 1/sqrt(1-x^2); the radicand's linear term was dropped", expr)
		}
	}
}

// TestParametricQuadraticRadicalEndToEnd checks the real presentation and the
// original square-root sheet. The Hermite route uses atan(x/y), which remains
// valid for negative a as well; replacing y by a*sqrt(1-x²/a²) would not.
func TestParametricQuadraticRadicalEndToEnd(t *testing.T) {
	cases := []struct {
		expr string
	}{
		{"sqrt(a^2-x^2)/x^2"},
	}
	for _, tc := range cases {
		out, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if !strings.Contains(out.Formatted, "arctan") || strings.Contains(out.Formatted, "sqrt(-1)") {
			t.Errorf("%s: expected real inverse-trig presentation: %s", tc.expr, out.Formatted)
		}
		for _, a := range []float64{-3, 3} {
			assertRadicalPullbackDerivative(t, tc.expr, out.Formatted, map[string]float64{"a": a})
		}
	}
}
