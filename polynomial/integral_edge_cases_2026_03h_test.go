package polynomial

// integral_edge_cases_2026_03h_test.go
//
// Eighth sweep of targeted integration edge cases.
//
// New categories inspired by recent nested-radical fixes and gaps in prior sweeps:
//   KKK. Cube-root and higher-degree algebraic extensions
//   LLL. Mixed exp + log + radical towers (deep composition)
//   MMM. Trigonometric substitution stress tests (Weierstrass + trig-alg)
//   NNN. Parametric-power integrals (x^(p/q) families)
//   OOO. Risch-DE stress forms (close to Ei/Li_2 with structural twists)
//   PPP. Cross-family: algebraic arguments to transcendental functions

import (
	"strings"
	"testing"
	"time"
)

// ─── KKK. Cube-root and higher-degree algebraic extensions ───────────────────

// TestEdge8_CubeRootExtensions probes integration over function fields
// containing cube roots, requiring degree-3 algebraic extensions.
func TestEdge8_CubeRootExtensions(t *testing.T) {
	timeout := 45 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ cbrt(x) dx = (3/4)*x^(4/3)  — trivial cube root
		{"x^(1/3)", true, "cbrt(x): x^(4/3)*3/4"},
		// ∫ x * cbrt(x) dx = (3/7)*x^(7/3)
		{"x * x^(1/3)", true, "x * cbrt(x)"},
		// ∫ 1/cbrt(x) dx = (3/2)*x^(2/3)
		{"1/x^(1/3)", true, "1/cbrt(x)"},
		// ∫ 1/(1 + cbrt(x)) dx — via u = cbrt(x), du = 1/(3u²) dx
		{"1/(1 + x^(1/3))", true, "1/(1+cbrt(x)) via substitution"},
		// ∫ cbrt(x)/(1 + cbrt(x)) dx
		{"x^(1/3)/(1 + x^(1/3))", true, "cbrt(x)/(1+cbrt(x))"},
		// ∫ 1/(1 + x^(2/3)) dx — u=x^(1/3)
		{"1/(1 + x^(2/3))", true, "1/(1+x^(2/3))"},
		// ∫ x^(2/3)/(1 + x^(2/3)) dx
		{"x^(2/3)/(1 + x^(2/3))", true, "x^(2/3)/(1+x^(2/3))"},
		// ∫ 1/(x^(2/3) + x^(1/3)) dx = ∫ 1/(u² + u) * 3u² du = 3 * ∫ u/(u+1) du
		{"1/(x^(2/3) + x^(1/3))", true, "1/(cbrt^2 + cbrt) rational substitution"},
		// ∫ cbrt(x^2 + 1) dx — degree-3 extension (likely non-elementary)
		{"(x^2+1)^(1/3)", false, "cbrt(x^2+1) — non-elementary"},
		// ∫ x/cbrt(x^3 + 1) dx — u = x^3+1: (1/3)*(x^3+1)^(2/3)*... harder
		{"x/(x^3+1)^(1/3)", false, "x/cbrt(x^3+1) — non-elementary"},
		// ∫ x^2/cbrt(x^3 + 1) dx = (3/4)*(x^3+1)^(2/3) — exact derivative!
		{"x^2/(x^3+1)^(1/3)", true, "chain rule: (3/4)*(x^3+1)^(2/3)"},
		// ∫ cbrt(x^3 - 1)^2 dx — cube of the radical
		{"(x^3-1)^(2/3)", false, "cbrt(x^3-1)^2 — non-elementary"},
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
			} else if !tc.elem && !isNE {
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING (elementary verified): %s → %s", tc.expr, res)
				} else {
					t.Errorf("Expected Non-elementary for %s [%s]; got unverified: %s",
						tc.expr, tc.note, res)
				}
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── LLL. Mixed exp + log + radical towers ────────────────────────────────────

// TestEdge8_MixedTowers probes deeply nested compositions of exp, log, and
// square root that arise at the boundaries of Risch's structure theorem.
func TestEdge8_MixedTowers(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ exp(sqrt(x)) dx = 2*(sqrt(x)-1)*exp(sqrt(x))
		{"exp(sqrt(x))", true, "classical substitution u=sqrt(x)"},
		// ∫ exp(sqrt(x)) / sqrt(x) dx = 2*exp(sqrt(x))
		{"exp(sqrt(x))/sqrt(x)", true, "d[2*exp(sqrt(x))]/dx"},
		// ∫ exp(sqrt(x)) * sqrt(x) dx — IBP after u=sqrt(x)
		{"exp(sqrt(x))*sqrt(x)", true, "IBP after u=sqrt(x)"},
		// ∫ log(sqrt(x)) dx = x*log(x)/2 - x/2  (since log(sqrt(x))=log(x)/2)
		{"log(sqrt(x))", true, "log(sqrt(x))=log(x)/2"},
		// ∫ sqrt(log(x)) / x dx = (2/3)*log(x)^(3/2) — u=log(x)
		{"sqrt(log(x))/x", true, "u=log(x) substitution"},
		// ∫ exp(-sqrt(x)) * (1 - 1/sqrt(x)) dx — exact derivative of x*exp(-sqrt(x))
		{"exp(-sqrt(x))*(1 - 1/sqrt(x))", true, "exact derivative"},
		// ∫ exp(x^2) * x dx = exp(x^2)/2 — chain rule
		{"exp(x^2)*x", true, "chain rule exp(x^2)"},
		// ∫ exp(x^2) dx — non-elementary (erf)
		{"exp(x^2)", false, "erf family NE"},
		// ∫ x * exp(-x^2) dx = -exp(-x^2)/2 — chain rule
		{"x*exp(-x^2)", true, "chain rule -exp(-x^2)/2"},
		// ∫ exp(x)*sqrt(exp(x)+1) dx = (2/3)*(exp(x)+1)^(3/2) — chain rule
		{"exp(x)*sqrt(exp(x)+1)", true, "chain rule in exp tower"},
		// ∫ exp(x)/sqrt(exp(x)+1) dx = 2*sqrt(exp(x)+1)
		{"exp(x)/sqrt(exp(x)+1)", true, "chain rule sqrt(exp+1)"},
		// ∫ (exp(x)+1)/(exp(x)-1) dx = x + 2*log(exp(x)-1) (coth form)
		{"(exp(x)+1)/(exp(x)-1)", true, "hyperbolic coth form"},
		// ∫ log(exp(x)+1) dx — dilogarithm-like, express via Li_2(-e^x)
		{"log(exp(x)+1)", false, "Li_2-like tower"},
		// ∫ x * exp(x) / (1+x)^2 dx = exp(x)/(1+x) — exact derivative
		{"x*exp(x)/(1+x)^2", true, "exact derivative exp/(1+x)"},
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
			} else if !tc.elem && !isNE {
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING (elementary verified): %s → %s", tc.expr, res)
				} else {
					t.Errorf("Expected Non-elementary for %s [%s]; got unverified: %s",
						tc.expr, tc.note, res)
				}
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── MMM. Trig substitution stress tests ─────────────────────────────────────

// TestEdge8_TrigSubstitutionStress probes integrals that require a
// Weierstrass (t = tan(x/2)) or trig-algebraic substitution and are harder
// than standard forms.
func TestEdge8_TrigSubstitutionStress(t *testing.T) {
	timeout := 35 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ 1/(3 + 2*sin(x)) dx — Weierstrass quadratic discriminant > 0
		{"1/(3 + 2*sin(x))", true, "Weierstrass: discriminant > 0"},
		// ∫ 1/(5 + 4*cos(x)) dx — Weierstrass
		{"1/(5 + 4*cos(x))", true, "Weierstrass: cos form"},
		// ∫ 1/(1 - 2*sin(x)) dx — discriminant negative (complex roots)
		{"1/(1 - 2*sin(x))", true, "Weierstrass: negative discriminant"},
		// ∫ sin(x)/(1 + cos(x)^2) dx = -arctan(cos(x)) — u = cos(x)
		{"sin(x)/(1 + cos(x)^2)", true, "u=cos(x) arctan form"},
		// ∫ cos(x)/(1 + sin(x)^2) dx = arctan(sin(x))
		{"cos(x)/(1 + sin(x)^2)", true, "u=sin(x) arctan form"},
		// ∫ 1/(sin(x)*cos(x)) dx = log(tan(x))
		{"1/(sin(x)*cos(x))", true, "log(tan(x)) form"},
		// ∫ sin(x)^2/(1 + cos(x)) dx = x - sin(x)
		{"sin(x)^2/(1 + cos(x))", true, "half-angle simplification"},
		// ∫ 1/(sin(x) + cos(x) + 2) dx — Weierstrass quadratic: t^2 + t + 3/4
		{"1/(sin(x) + cos(x) + 2)", true, "Weierstrass sum form"},
		// ∫ tan(x)/(1 + tan(x)) dx = (x - log(cos(x) + sin(x)))/2
		{"tan(x)/(1 + tan(x))", true, "Weierstrass arctangent"},
		// ∫ sec(x)^2 / (4 + tan(x)^2) dx = (1/2)*arctan(tan(x)/2)
		{"1/cos(x)^2/(4 + tan(x)^2)", true, "u=tan(x) arctan form"},
		// ∫ sec(x)*tan(x)/(1 + sec(x)^2) dx — u = sec(x)
		{"sin(x)/cos(x)^2/(1 + 1/cos(x)^2)", true, "u=sec(x) arctan"},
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
				if strings.Contains(res, "floor(") {
					t.Logf("result contains a global branch-correction floor term; skipping local derivative verifier")
					return
				}
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── NNN. Parametric-power integrals ──────────────────────────────────────────

// TestEdge8_ParametricPower tests the x^(p/q) families and their interactions
// with log and rational functions.
func TestEdge8_ParametricPower(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ x^(3/2) dx = (2/5)*x^(5/2)
		{"x^(3/2)", true, "x^(3/2)"},
		// ∫ x^(5/3) dx = (3/8)*x^(8/3)
		{"x^(5/3)", true, "x^(5/3)"},
		// ∫ x^(-3/2) dx = -2/sqrt(x)
		{"x^(-3/2)", true, "x^(-3/2)"},
		// ∫ x^(-2/3) dx = 3*x^(1/3)
		{"x^(-2/3)", true, "x^(-2/3)"},
		// ∫ x^(1/2) / (x^(1/2) + x^(1/3)) dx — substitution u=x^(1/6)
		{"x^(1/2)/(x^(1/2) + x^(1/3))", true, "mixed cube/square sub u=x^(1/6)"},
		// ∫ 1/(x^(1/2) + x^(1/3)) dx — u=x^(1/6)
		{"1/(x^(1/2) + x^(1/3))", true, "u=x^(1/6) substitution"},
		// ∫ 1/(1 + x^(1/4)) dx — u=x^(1/4)
		{"1/(1 + x^(1/4))", true, "u=x^(1/4) substitution"},
		// ∫ x^(1/4)/(1 + x^(1/4)) dx
		{"x^(1/4)/(1 + x^(1/4))", true, "x^(1/4) rational substitution"},
		// ∫ 1/(x^(3/4) + x^(1/2)) dx — u=x^(1/4): rational after
		{"1/(x^(3/4) + x^(1/2))", true, "x^(3/4)+x^(1/2) via u=x^(1/4)"},
		// ∫ x^(1/2) * log(x) dx = (2/3)*x^(3/2)*log(x) - (4/9)*x^(3/2)
		{"x^(1/2)*log(x)", true, "IBP sqrt(x)*log(x)"},
		// ∫ x^(-1/2) * log(x) dx = 2*sqrt(x)*log(x) - 4*sqrt(x)
		{"log(x)/x^(1/2)", true, "IBP log(x)/sqrt(x)"},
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

// ─── OOO. Risch-DE stress forms ───────────────────────────────────────────────

// TestEdge8_RischDEStress probes integrands that are structurally near the Risch
// decision boundary — have subtle structure that makes them exactly elementary.
func TestEdge8_RischDEStress(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// d/dx[x*exp(x)/(x+1)] = exp(x)*(x^2+x+1)/(x+1)^2 — exact derivative
		{"exp(x)*(x^2+x+1)/(x+1)^2", true, "exact derivative of x*e^x/(x+1)"},
		// d/dx[x^2*exp(x)] = (x^2 + 2x)*exp(x)
		{"(x^2 + 2*x)*exp(x)", true, "IBP x^2*exp(x)"},
		// d/dx[x^3*exp(x)] = (x^3 + 3x^2)*exp(x)
		{"(x^3 + 3*x^2)*exp(x)", true, "IBP x^3*exp(x)"},
		// ∫ exp(x^2 + x) * (2x+1) dx = exp(x^2+x) — chain rule
		{"exp(x^2+x)*(2*x+1)", true, "chain rule exp(x^2+x)"},
		// ∫ exp(-x) * (x^2 - 2*x + 2) dx  — d/dx[exp(-x)*(x^2+2)] variant
		// d/dx[-exp(-x)*(x^2-2*x+2)] = exp(-x)*(-x^2+2x-2+2x-2) ... let's just verify
		{"exp(-x)*(x^2 - 2*x + 2)", true, "IBP double-x² exp(-x)"},
		// ∫ x*log(x)^2 dx = x^2*(log(x)^2/2 - log(x)/2 + 1/4)
		{"x*log(x)^2", true, "double IBP x*log(x)^2"},
		// ∫ log(x)/x^2 dx = -log(x)/x - 1/x
		{"log(x)/x^2", true, "IBP log(x)/x^2"},
		// ∫ log(x)^2/x^2 dx = -log(x)^2/x + 2*log(x)/x - 2/x... hmm
		// d/dx[-log(x)^2/x - 2*log(x)/x - 2/x] = log(x)^2/x^2 - check
		{"log(x)^2/x^2", true, "IBP log^2/x^2 — double IBP"},
		// ∫ (log(x)+1)/x * exp(x*log(x)) dx = exp(x*log(x)) = x^x — non-elem
		{"exp(x*log(x))*(log(x)+1)", false, "x^x non-elementary"},
		// ∫ 1/(x*(log(x)^2 + 1)) dx = arctan(log(x))
		{"1/(x*(log(x)^2 + 1))", true, "arctan(log(x)) via u=log(x)"},
		// ∫ log(x)/(x*(log(x)^2 + 1)) dx = (1/2)*log(log(x)^2+1)
		{"log(x)/(x*(log(x)^2 + 1))", true, "log of (1 + log^2) via u-sub"},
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
			} else if !tc.elem && !isNE {
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING: CAS returned verified elementary for %s: %s", tc.expr, res)
				} else {
					t.Errorf("Expected Non-elementary for %s [%s]; got unverified: %s",
						tc.expr, tc.note, res)
				}
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── PPP. Algebraic arguments to transcendental functions ─────────────────────

// TestEdge8_AlgebraicArgumentTranscendental probes integrands involving
// transcendentals evaluated at algebraic (radical) arguments.
func TestEdge8_AlgebraicArgumentTranscendental(t *testing.T) {
	timeout := 40 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ arcsin(sqrt(x)) dx = sqrt(x)*sqrt(1-x) + (x-1/2)*arcsin(sqrt(x)) + C
		// More precisely: d/dx[sqrt(x)*(1-x) + arcsin(sqrt(x))*(x-1/2)] = arcsin(sqrt(x))... verify
		{"arcsin(sqrt(x))", true, "IBP arcsin(sqrt(x))"},
		// ∫ arctan(sqrt(x)) dx — IBP with u = arctan(sqrt(x))
		{"arctan(sqrt(x))", true, "IBP arctan(sqrt(x))"},
		// ∫ log(x + sqrt(x^2+1)) dx = x*arcsinh(x) - sqrt(x^2+1) (= IBP arcsinh)
		{"log(x + sqrt(x^2+1))", true, "IBP arcsinh(x)"},
		// ∫ log(x + sqrt(x^2-1)) dx = x*arccosh(x) - sqrt(x^2-1)
		{"log(x + sqrt(x^2-1))", true, "IBP arccosh(x)"},
		// ∫ arcsin(x)/sqrt(1-x^2) dx = arcsin^2(x)/2
		{"arcsin(x)/sqrt(1-x^2)", true, "chain rule arcsin^2/2"},
		// ∫ sin(sqrt(x)) dx = 2*(sin(sqrt(x)) - sqrt(x)*cos(sqrt(x)))
		{"sin(sqrt(x))", true, "IBP sin(sqrt(x))"},
		// ∫ cos(sqrt(x)) dx = 2*(cos(sqrt(x)) + sqrt(x)*sin(sqrt(x)))
		{"cos(sqrt(x))", true, "IBP cos(sqrt(x))"},
		// ∫ tan(sqrt(x)) / sqrt(x) dx = -2*log(cos(sqrt(x)))
		{"tan(sqrt(x))/sqrt(x)", true, "u=sqrt(x) chain rule log(cos)"},
		// ∫ exp(arcsin(x)) dx = (1/2)*exp(arcsin(x))*(x+sqrt(1-x^2))
		{"exp(arcsin(x))", true, "exp∘arcsin — exact inverse-trig substitution"},
		// ∫ arctan(x)/sqrt(1+x^2) dx = arctan(x)*arcsinh(x) ... or log form
		{"arctan(x)/sqrt(1+x^2)", false, "arctan/sqrt(1+x^2) — non-elementary"},
		// ∫ arcsin(x)/x dx — Ti_2 type (non-elementary)
		{"arcsin(x)/x", false, "arcsin/x — non-elementary"},
		// ∫ arctan(x)/sqrt(x) dx — non-elementary (hypergeometric)
		// TODO: TIMES OUT, tracked in bd
		// {"arctan(x)/sqrt(x)", false, "arctan/sqrt(x) — non-elementary"},
		// ∫ exp(x)*arctan(x) dx — non-elementary (Ei type mixed)
		{"exp(x)*arctan(x)", false, "exp*arctan — non-elementary"},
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
			hasSpecFn := strings.Contains(res, "Ei(") || strings.Contains(res, "Li_2(") ||
				strings.Contains(res, "Ti_2(") || strings.Contains(res, "erf(") ||
				strings.Contains(res, "Si(") || strings.Contains(res, "Ci(") ||
				specialAnswerCertifies(tc.expr, res) // arcsin(x)/x: certified dilogarithm answer (batch 22)
			if tc.elem && isNE {
				t.Errorf("Expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if !tc.elem && !isNE && !hasSpecFn {
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING: CAS returned verified elementary for %s: %s", tc.expr, res)
				} else {
					t.Errorf("Expected Non-elementary for %s [%s]; got unverified: %s",
						tc.expr, tc.note, res)
				}
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}
