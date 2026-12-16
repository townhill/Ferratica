package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestQuadraticRadicalCarrierPullbacksReportedCases(t *testing.T) {
	tests := []struct {
		name     string
		expr     string
		variable string
		method   string
	}{
		{
			// Direct branch-factor Hermite reduction now certifies this family
			// before constructing the general algebraic field. Independent
			// derivative tests and direct Euler coverage below remain in place.
			name:     "symbolic square difference repeated pole",
			expr:     "x^2/(a^2-x^2)^(3/2)",
			variable: "x",
			method:   "symbolic-quadratic-branch-hermite-reduction",
		},
		{
			name:     "exponential carrier bounded conic",
			expr:     "exp(t)*sqrt(9-exp(2*t))",
			variable: "t",
			method:   "exp-quadratic-radical-substitution",
		},
		{
			name:     "exponential carrier exterior conic",
			expr:     "sqrt(-9+exp(2*t))",
			variable: "t",
			method:   "exp-quadratic-radical-substitution",
		},
	}
	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, tc.variable, &IntegrateOptions{
				AllowSplit:      true,
				AllowHeuristics: true,
				Verify:          true,
				DisplayMode:     AlgebraicLogDisplayExplicit,
			})
			if err != nil {
				t.Fatalf("IntegrateExpr(%q): %v", tc.expr, err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess ||
				strings.TrimSpace(outcome.Formatted) == "" || isNonElementaryOutputString(outcome.Formatted) {
				t.Fatalf("IntegrateExpr(%q) = %+v, want an elementary primitive", tc.expr, outcome)
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verified || outcome.Certificate.Method != tc.method {
				t.Fatalf("IntegrateExpr(%q) certificate = %+v, want verified method %q", tc.expr, outcome.Certificate, tc.method)
			}
		})
	}
}

func TestQuadraticRadicalCarrierPullbackFamilies(t *testing.T) {
	tests := []struct {
		expr     string
		variable string
		method   string
	}{
		{"x^4/(a^2-x^2)^(3/2)", "x", "symbolic-quadratic-branch-hermite-reduction"},
		{"exp(t)*sqrt(4-exp(2*t))", "t", "exp-quadratic-radical-substitution"},
		{"sqrt(-4+exp(2*t))", "t", "exp-quadratic-radical-substitution"},
	}
	for _, tc := range tests {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, tc.variable, nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q): %v", tc.expr, err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess || isNonElementaryOutputString(outcome.Formatted) {
				t.Fatalf("IntegrateExpr(%q) = %+v, want an elementary primitive", tc.expr, outcome)
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verified || outcome.Certificate.Method != tc.method {
				t.Fatalf("IntegrateExpr(%q) certificate = %+v, want verified method %q", tc.expr, outcome.Certificate, tc.method)
			}
		})
	}
}

func TestSymbolicEulerDirectRepeatedRadicalPole(t *testing.T) {
	const expr = "x^2/(a^2-x^2)^(3/2)"
	parsed, errs := parser.Parse(expr)
	if len(errs) != 0 || parsed == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	got, ok := tryIntegrateRationalOfSqrtQuadraticSymbolicNormalized(parsed, "x")
	if !ok || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
		t.Fatalf("symbolic Euler candidate declined %q: got %q", expr, got)
	}
}

func TestSymbolicEulerOddHalfPowerPrimitives(t *testing.T) {
	assertSqrtQuadParamPrimitive(t, "x^2/(a^2-x^2)^(3/2)", 3, []float64{0.5, 1, 1.7, 2.2})
	assertSqrtQuadParamPrimitive(t, "x^4/(a^2-x^2)^(3/2)", 3, []float64{0.5, 1, 1.7, 2.2})
}

func TestNormalizeOddHalfIntegerPowers(t *testing.T) {
	tests := []struct {
		name    string
		expr    string
		changed bool
		want    string
	}{
		{"positive three halves", "(a^2-x^2)^(3/2)", true, "(a^2 - x^2)*sqrt(a^2 - x^2)"},
		{"negative three halves", "(a^2-x^2)^(-3/2)", true, "1/((a^2 - x^2)*sqrt(a^2 - x^2))"},
		{"positive five halves", "(a^2-x^2)^(5/2)", true, "(a^2 - x^2)^2*sqrt(a^2 - x^2)"},
		{"integer power untouched", "(a^2-x^2)^3", false, "(a^2 - x^2)^3"},
		{"cube root untouched", "(a^2-x^2)^(1/3)", false, "(a^2 - x^2)^(1/3)"},
	}
	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) != 0 || parsed == nil {
				t.Fatalf("parse %q: %v", tc.expr, errs)
			}
			got, changed := normalizeOddHalfIntegerPowers(parsed, "x")
			if changed != tc.changed {
				t.Fatalf("normalizeOddHalfIntegerPowers(%q) changed=%v, want %v", tc.expr, changed, tc.changed)
			}
			if gotText := formatExpr(got); gotText != tc.want {
				t.Fatalf("normalizeOddHalfIntegerPowers(%q)=%q, want %q", tc.expr, gotText, tc.want)
			}
		})
	}
}
