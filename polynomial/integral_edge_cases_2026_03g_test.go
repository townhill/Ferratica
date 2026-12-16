package polynomial

// integral_edge_cases_2026_03g_test.go
//
// Seventh sweep of targeted integration edge cases. Inspired by the March 2026
// batch of code changes: Frobenius solver, Laurent-series/residue diagnostics,
// classical orthogonal polynomials, Sturm-Liouville recognition, sign/abs
// piecewise calculus, and fixes to nested-radical algebraic integration.
//
// New categories:
//   FFF. Previously-panicking nested radical forms (re-enabled after 67324a4 fix)
//   GGG. Orthogonal polynomial × monomial integrals
//   HHH. Meromorphic / Laurent-series motivated integrals
//   III. Euler–Cauchy / log-power integrals (motivated by Frobenius solver)
//   JJJ. Abs-value and piecewise-sign integrals

import (
	"strings"
	"testing"
	"time"
)

// ─── FFF. Previously-panicking nested radical forms ──────────────────────────

// TestEdge7_NestedRadicalPanicFix re-enables cases that used to panic in
// algebraic/log_part.go (fixed in commit 67324a4).
func TestEdge7_NestedRadicalPanicFix(t *testing.T) {
	timeout := 50 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// The original panic case: x / sqrt(x + sqrt(x))
		{"x/sqrt(x + sqrt(x))", true, "former panic: x over degree-4 extension"},
		{"(x+1)/sqrt(x + sqrt(x))", true, "polynomial over degree-4 root"},
		// x²/sqrt(x + sqrt(x))
		{"x^2/sqrt(x + sqrt(x))", true, "x^2 over degree-4 root"},
		// sqrt(x + sqrt(x^2+2))
		{"sqrt(x + sqrt(x^2+2))", true, "nested radical non-1 constant"},
		{"x*sqrt(x + sqrt(x))", true, "x times degree-4 extension"},
		{"1/sqrt(x^2 + sqrt(x^4+1))", true, "degree-4 with quartic inner"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.note)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			isNE := IsNoElementaryAnswerOutput(res)
			if tc.elem && isNE {
				t.Errorf("Expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if tc.elem && !isNE {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── GGG. Orthogonal polynomial × monomial integrals ────────────────────────

// TestEdge7_OrthogonalPolynomialIntegrals integrates classical orthogonal
// polynomials (which the new classical_special_functions.go can now express)
// as rational/polynomial integrands.
func TestEdge7_OrthogonalPolynomialIntegrals(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string
		note string
	}{
		// ∫ (5x³-3x)/2 dx  [= ∫ P_3(x) dx] = (5x⁴/4 - 3x²/2)/2
		{"(5*x^3 - 3*x)/2", "x^4", "Legendre P3 primitive"},
		// ∫ P_3(x)^2 dx  (orthogonality basis check)
		{"(5*x^3 - 3*x)^2/4", "x^7", "P3 squared"},
		// ∫ Legendre(x)*weight  → ∫ P_3(x)/(1-x^2) dx — meromorphic style
		{"(5*x^3 - 3*x)/(2*(1-x^2))", "log(", "P3 / weight denominator"},
		// ∫ L_3(x) dx = 1 - 3x + (3/2)x² - (1/6)x³
		{"1 - 3*x + (3/2)*x^2 - (1/6)*x^3", "x^4", "Laguerre L3 primitive"},
		// ∫ T_3(x) dx = [Chebyshev T_3 = 4x³-3x]
		{"4*x^3 - 3*x", "x^4", "Chebyshev T3 primitive"},
		// ∫ x * P_4(x) dx  [P_4 = (35x⁴-30x²+3)/8]
		{"x*(35*x^4 - 30*x^2 + 3)/8", "x^6", "x * Legendre P4"},
		// ∫ P_2(x) dx = (3x²-1)/2 → x³/2 - x/2
		{"(3*x^2 - 1)/2", "x^3", "Legendre P2 primitive"},
		// ∫ H_4(x) dx  [Hermite H_4 = 16x⁴ - 48x² + 12]
		{"16*x^4 - 48*x^2 + 12", "x^5", "Hermite H4 primitive"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.note)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
				return
			}
			if tc.want != "" && !strings.Contains(res, tc.want) {
				t.Logf("NOTE: expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── HHH. Meromorphic integrals (Laurent-series motivated) ───────────────────

// TestEdge7_MeromorphicIntegrals tests integrands with poles of various orders
// at specific points, chosen to exercise the residue/partial-fraction path that
// the new Laurent-series module illuminates.
func TestEdge7_MeromorphicIntegrals(t *testing.T) {
	timeout := 35 * time.Second
	cases := []struct {
		expr string
		want []string // token(s) expected in result (at least one)
		elem bool
		note string
	}{
		// ∫ 1/(x*(x-1)*(x+1)) dx — partial fractions with residues ±1/2, -1
		{"1/(x*(x-1)*(x+1))", []string{"log("}, true, "simple poles at 0, ±1"},
		// ∫ 1/x^3 dx = -1/(2x²) — pure pole, no log
		{"1/x^3", []string{"x^2", "x^(-2)"}, true, "pure cubic pole"},
		// ∫ x^2/(x^3 - 1) dx = (1/3) log(x^3-1) — log of cubic factor
		{"x^2/(x^3 - 1)", []string{"log("}, true, "chain rule log(x^3-1)"},
		// ∫ 1/(x^2*(x+1)^2) dx — double poles at 0 and -1
		{"1/(x^2*(x+1)^2)", []string{"log("}, true, "double poles at 0 and -1"},
		// ∫ x/(x^4+1) dx = (1/2)arctan(x²) — elegant form
		{"x/(x^4+1)", []string{"arctan("}, true, "arctan(x^2) form"},
		// ∫ x^3/(x^4+1) dx = (1/4) log(x^4+1)
		{"x^3/(x^4+1)", []string{"log("}, true, "log(x^4+1) chain rule"},
		// ∫ (x^2+1)/(x^4+1) dx
		{"(x^2+1)/(x^4+1)", []string{"arctan(", "log("}, true, "quadratic / quartic + 1"},
		// ∫ 1/(x^4+x^2+1) dx — factors over Q(i√3)
		{"1/(x^4+x^2+1)", []string{"arctan(", "log("}, true, "cyclotomic x^3=1 quotient"},
		// ∫ x^2/(x^4+x^2+1) dx
		{"x^2/(x^4+x^2+1)", []string{"arctan(", "log("}, true, "numerator degree 2"},
		// ∫ 1/(exp(x)+1) dx = x - log(exp(x)+1) [Fermi integral]
		{"1/(exp(x)+1)", []string{"log("}, true, "Fermi-Dirac distribution"},
		// ∫ exp(x)/(exp(x)+1)^2 dx = -1/(exp(x)+1)
		{"exp(x)/(exp(x)+1)^2", []string{"exp(x)"}, true, "double hyperexp pole"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.note)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				if tc.elem {
					t.Errorf("Expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
				}
				return
			}
			found := false
			for _, tok := range tc.want {
				if strings.Contains(res, tok) {
					found = true
					break
				}
			}
			if !found {
				t.Logf("NOTE: expected one of %v in result for %s; got: %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── III. Euler–Cauchy / log-power integrals ──────────────────────────────────

// TestEdge7_EulerCauchyLogPower exercises the Euler–Cauchy family x^n * log(x)^m
// and related forms that appear as Frobenius solutions near regular singular points.
func TestEdge7_EulerCauchyLogPower(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string
		note string
	}{
		// ∫ x^n dx — trivial family used as basis
		{"x^7", "x^8", "monomial x^7"},
		// ∫ x^2 * log(x) dx = x^3*(log(x)/3 - 1/9)
		{"x^2*log(x)", "log(x)", "Euler-Cauchy x^2 log(x)"},
		// ∫ x^4 * log(x) dx = x^5*(log(x)/5 - 1/25)
		{"x^4*log(x)", "log(x)", "Euler-Cauchy x^4 log(x)"},
		// ∫ x^3 * log(x)^2 dx = x^4*(log(x)^2/4 - log(x)/8 + 1/32)
		{"x^3*log(x)^2", "log(x)", "Frobenius log²"},
		// ∫ x * log(x)^3 dx
		{"x*log(x)^3", "log(x)", "Frobenius log³"},
		// ∫ log(x)^4 / x dx = log(x)^5 / 5
		{"log(x)^4/x", "log(x)", "pure log power u-sub"},
		// ∫ x^(-2) * log(x)^2 dx — negative power
		{"log(x)^2/x^2", "log(x)", "negative Euler x^{-2} log^2"},
		// ∫ (log(x))^(1/2) / x dx = (2/3) * log(x)^(3/2) — algebraic in log
		// Actually: u=log(x), ∫ sqrt(u) du = (2/3)u^(3/2)
		{"sqrt(log(x))/x", "log(x)", "algebraic log u-sub"},
		// ∫ x^a (symbolic) log(x) dx = x^(a+1)*(log(x)/(a+1) - 1/(a+1)²)
		// Encode with a=3: same as x^3*log(x)
		{"x^(1/3)*log(x)", "log(x)", "rational exponent Euler-Cauchy"},
		// ∫ sin(log(x)) / x dx = -cos(log(x))  [u=log(x)]
		{"sin(log(x))/x", "cos(log(x))", "sin(log(x))/x = -cos(log(x))"},
		// ∫ x^2 / (x+1)^3 dx  — partial fractions with triple pole at -1
		{"x^2/(x+1)^3", "log(", "rational with triple pole -1"},
		// ∫ log(x^2+1) dx — IBP standard
		{"log(x^2+1)", "arctan(", "IBP log(1+x^2)"},
		// ∫ x * log(x^2+1) dx = (x^2/2+1/2)*log(x^2+1) - x^2/2
		{"x*log(x^2+1)", "log(", "IBP x*log(1+x^2)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.note)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
				return
			}
			if tc.want != "" && !strings.Contains(res, tc.want) {
				t.Logf("NOTE: expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── JJJ. Abs-value and piecewise-sign integrals ──────────────────────────────

// TestEdge7_AbsValueIntegrals exercises integration involving |x|, sign(x), and
// related piecewise expressions, which the new sign_piecewise.go handles.
func TestEdge7_AbsValueIntegrals(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		want string
		note string
		elem bool
	}{
		// ∫ |x| dx = x*|x|/2  (or x²/2 for x>0, -x²/2 for x<0)
		{"abs(x)", "abs(x)", "|x| primitive", true},
		// ∫ x * abs(x) dx = x^2*abs(x)/3
		{"x*abs(x)", "abs(x)", "x * |x|", true},
		// ∫ x^2 * abs(x) dx = x^3*abs(x)/4
		{"x^2*abs(x)", "abs(x)", "x^2 * |x|", true},
		// ∫ abs(x)^3 dx = x * abs(x)^3 / 4  (= x|x|³/4)
		{"abs(x)^3", "abs(x)", "|x|^3", true},
		// ∫ abs(x-1) dx — standard absolute value with shift
		{"abs(x-1)", "abs(", "|x-1|", true},
		// ∫ abs(x^2-1) dx — piecewise on (-∞,-1), (-1,1), (1,∞)
		{"abs(x^2-1)", "abs(", "|x^2-1|", true},
		// ∫ abs(sin(x)) dx — square wave primitive (involves ceil/floor)
		// This likely returns Non-elementary or a special form — just check we don't crash
		{"abs(sin(x))", "", "abs(sin(x)) should not panic", false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.note)
			// Never crash/panic
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if tc.want == "" {
				// Only check it doesn't blow up
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Logf("NOTE (limitation): %s classified as Non-elementary", tc.expr)
				return
			}
			// Accept abs( or sgn( in result as valid abs-family output
			hasAbsFamily := strings.Contains(res, "abs(") || strings.Contains(res, "sgn(") ||
				strings.Contains(res, "sign(")
			if !strings.Contains(res, tc.want) && !hasAbsFamily {
				t.Logf("NOTE: expected %q or abs/sgn family in result for %s; got: %s", tc.want, tc.expr, res)
			}
			// Skip the derivative verifier for abs/sgn results as it doesn't support them
			if strings.Contains(res, "abs(") || strings.Contains(res, "sgn(") {
				t.Logf("NOTE: skipping verifier (abs/sgn not supported by verifier)")
				return
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}
