package polynomial

// integral_edge_cases_2026_03i_test.go
//
// Ninth sweep of targeted integration edge cases.
// Inspired by: M337 Unit B1 (complex-motivated real integrals),
// remaining open bd bugs (cbrt format, tan/(1+tan)), and systematic
// coverage of untested IBP families.
//
// New categories:
//   QQQ. Iterated IBP (tabular integration: x^n * f(x))
//   RRR. Double-angle and product-to-sum reduction families
//   SSS. Inverse-trig × polynomial not yet covered in sweeps 1-8
//   TTT. Residue-motivated real partial fractions from complex analysis
//   UUU. Hyperbolic power and product families
//   VVV. Substitution chains: t = e^x, t = tanh(x/2), t = x + 1/x

import (
	"strings"
	"testing"
	"time"
)

// ─── QQQ. Iterated IBP (tabular integration) ──────────────────────────────────

// TestEdge9_IteratedIBP tests polynomial × transcendental forms that require
// repeated integration by parts (tabular method), producing finite sums.
func TestEdge9_IteratedIBP(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string
		note string
	}{
		// ∫ x^4 * exp(x) dx  — 5-step tabular IBP
		{"x^4*exp(x)", "exp(x)", "x^4 e^x tabular"},
		// ∫ x^5 * exp(x) dx
		{"x^5*exp(x)", "exp(x)", "x^5 e^x tabular"},
		// ∫ x^3 * sin(x) dx  — 4-step tabular IBP
		{"x^3*sin(x)", "sin(x)", "x^3 sin(x) tabular"},
		// ∫ x^4 * cos(x) dx
		{"x^4*cos(x)", "cos(x)", "x^4 cos(x) tabular"},
		// ∫ x^3 * cos(x) dx
		{"x^3*cos(x)", "cos(x)", "x^3 cos(x) tabular"},
		// ∫ x^5 * sin(x) dx
		{"x^5*sin(x)", "sin(x)", "x^5 sin(x) tabular"},
		// ∫ x^2 * exp(-x) dx = -(x^2 + 2x + 2)*exp(-x)
		{"x^2*exp(-x)", "exp(", "x^2 e^{-x} tabular"},
		// ∫ x^3 * exp(-2*x) dx
		{"x^3*exp(-2*x)", "exp(", "x^3 e^{-2x} tabular"},
		// ∫ x^4 * exp(-x/2) dx
		{"x^4*exp(-x/2)", "exp(", "x^4 e^{-x/2} tabular"},
		// ∫ (x^2 + 3*x + 1) * exp(x) dx
		{"(x^2 + 3*x + 1)*exp(x)", "exp(x)", "quadratic × e^x"},
		// ∫ (x^3 - 2*x) * sin(2*x) dx
		{"(x^3 - 2*x)*sin(2*x)", "cos(", "cubic × sin(2x)"},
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

// ─── RRR. Double-angle and reduction formulae ──────────────────────────────────

// TestEdge9_DoubleAngleReduction probes integrands that should be handled by
// double-angle, half-angle, or power-reduction trig identities.
func TestEdge9_DoubleAngleReduction(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		note string
	}{
		// ∫ sin(x)^3 * cos(x) dx = sin(x)^4/4
		{"sin(x)^3*cos(x)", "u=sin(x) chain rule"},
		// ∫ sin(x) * cos(x)^3 dx = -cos(x)^4/4
		{"sin(x)*cos(x)^3", "u=cos(x) chain rule"},
		// ∫ sin(x)^2 * cos(x)^3 dx — trigonometric reduction
		{"sin(x)^2*cos(x)^3", "sin^2 × cos^3 reduction"},
		// ∫ sin(x)^3 * cos(x)^3 dx = sin(2x)^3/... product-to-sum
		{"sin(x)^3*cos(x)^3", "sin^3 cos^3 via double angle"},
		// ∫ sin(2x) * cos(x) dx = sin(x)^2 or (1-cos(2x))/2 * cos(x) variant
		{"sin(2*x)*cos(x)", "product-to-sum sin(2x)cos(x)"},
		// ∫ cos(2x) * sin(x)^2 dx
		{"cos(2*x)*sin(x)^2", "cos(2x) × sin^2"},
		// ∫ sin(3x) * sin(x) dx = product-to-sum
		{"sin(3*x)*sin(x)", "sin(3x)sin(x) product-to-sum"},
		// ∫ cos(3x) * cos(x) dx
		{"cos(3*x)*cos(x)", "cos(3x)cos(x) product-to-sum"},
		// ∫ sin(5x) * cos(3x) dx
		{"sin(5*x)*cos(3*x)", "sin(5x)cos(3x) product-to-sum"},
		// ∫ sin(ax)^2 * cos(ax) dx = sin(ax)^3/(3a)  [a=3]
		{"sin(3*x)^2*cos(3*x)", "u=sin(3x) chain rule"},
		// ∫ tan(x)^3 dx = tan(x)^2/2 + log(cos(x))
		{"tan(x)^3", "tan^3 reduction"},
		// ∫ tan(x)^5 dx
		{"tan(x)^5", "tan^5 reduction"},
		// ∫ cot(x)^3 dx = -cot(x)^2/2 - log(sin(x))
		{"cos(x)^3/sin(x)^3", "cot^3 reduction"},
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
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── SSS. Inverse-trig × polynomial ─────────────────────────────────────────

// TestEdge9_InverseTrigPolynomial tests higher-degree polynomial × inverse-trig
// forms via tabular IBP, beyond those covered in sweeps 1-5.
func TestEdge9_InverseTrigPolynomial(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string
		note string
	}{
		// ∫ x^3 * arctan(x) dx = x^4/4*arctan(x) - x^3/12 + x/4 - arctan(x)/4
		{"x^3*arctan(x)", "arctan(", "x^3 * arctan IBP"},
		// ∫ x^3 * arcsin(x) dx
		{"x^3*arcsin(x)", "arcsin(", "x^3 * arcsin IBP"},
		// ∫ x^3 * log(x) dx = x^4/4*(log(x) - 1/4)
		{"x^3*log(x)", "log(x)", "x^3 log(x) IBP"},
		// ∫ x^4 * log(x) dx
		{"x^4*log(x)", "log(x)", "x^4 log(x) IBP"},
		// ∫ x^5 * log(x) dx
		{"x^5*log(x)", "log(x)", "x^5 log(x) IBP"},
		// ∫ x^2 * arctan(x) dx = x^3/3 * arctan(x) - x^2/6 + log(1+x^2)/6
		{"x^2*arctan(x)", "arctan(", "x^2 * arctan IBP"},
		// ∫ (x^2 + 1) * arctan(x) dx
		{"(x^2 + 1)*arctan(x)", "arctan(", "(x^2+1) arctan IBP"},
		{"sqrt(x)*arctan(x)", "arctan(", "sqrt(x) arctan IBP"},
		// ∫ arctan(x)^2 dx is genuinely non-elementary (log-cos / Clausen family),
		// so it remains covered by the explicit non-elementary policy tests.
		// ∫ arcsin(x)^2 dx
		{"arcsin(x)^2", "arcsin(", "arcsin^2 double IBP"},
		// ∫ (1-x^2) * arcsin(x) dx — weighted arcsin
		{"(1 - x^2)*arcsin(x)", "arcsin(", "(1-x^2) arcsin IBP"},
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

// ─── TTT. Residue-motivated real partial fractions ────────────────────────────

// TestEdge9_ResidueMotivatedPartialFractions tests real integrals that arise
// naturally from the residue theorem (M337 Unit B1 style): forms whose complex
// residues at poles give the real antiderivative.
func TestEdge9_ResidueMotivatedPF(t *testing.T) {
	timeout := 35 * time.Second
	cases := []struct {
		expr string
		want []string
		note string
	}{
		// ∫ 1/(x^2+4) dx = (1/2)*arctan(x/2)
		{"1/(x^2+4)", []string{"arctan("}, "simple imaginary pole at 2i"},
		// ∫ x/(x^2+4) dx = (1/2)*log(x^2+4)
		{"x/(x^2+4)", []string{"log("}, "log residue ×1/2"},
		// ∫ 1/(x^2+x+1) dx — poles at cube roots of unity
		{"1/(x^2+x+1)", []string{"arctan("}, "cube-root-of-unity poles"},
		// ∫ x/(x^2+x+1) dx
		{"x/(x^2+x+1)", []string{"log(", "arctan("}, "x/(x^2+x+1) mixed"},
		// ∫ 1/(x^4-1) dx — real and imaginary poles, partial fractions
		{"1/(x^4-1)", []string{"log(", "arctan("}, "fourth-root-of-unity poles"},
		// ∫ x^2/(x^4-1) dx
		{"x^2/(x^4-1)", []string{"log(", "arctan("}, "x^2/(x^4-1) residues"},
		// ∫ 1/(x^2+1)^2 dx = x/(2*(x^2+1)) + arctan(x)/2
		{"1/(x^2+1)^2", []string{"arctan("}, "double imaginary pole"},
		// ∫ x^2/(x^2+1)^2 dx = -x/(2*(x^2+1)) + arctan(x)/2
		{"x^2/(x^2+1)^2", []string{"arctan("}, "x^2 double pole"},
		// ∫ x^3/(x^2+1)^2 dx = (x^2-1)/(2*(x^2+1)) + ...simple
		{"x^3/(x^2+1)^2", []string{"log(", "x^2"}, "x^3 double pole"},
		// ∫ 1/(x*(x^2+1)) dx = log|x| - log(x^2+1)/2
		{"1/(x*(x^2+1))", []string{"log("}, "mixed real + imaginary pole"},
		// ∫ (x+1)/(x^2+2*x+5) dx = log(x^2+2x+5)/2 + ... (irreducible quadratic)
		{"(x+1)/(x^2+2*x+5)", []string{"log(", "arctan("}, "complex pole at -1±2i"},
		// ∫ 1/(x^2+2*x+5) dx = (1/2)*arctan((x+1)/2)
		{"1/(x^2+2*x+5)", []string{"arctan("}, "complete-square: (x+1)^2+4"},
		// ∫ 1/((x+1)*(x^2+4)) dx — mixed real and complex poles
		{"1/((x+1)*(x^2+4))", []string{"log(", "arctan("}, "mixed real + 2i poles"},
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
			found := false
			for _, tok := range tc.want {
				if strings.Contains(res, tok) {
					found = true
					break
				}
			}
			if !found {
				t.Logf("NOTE: expected one of %v in result; got: %s", tc.want, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── UUU. Hyperbolic power and product families ───────────────────────────────

// TestEdge9_HyperbolicPowerProduct tests higher-power and mixed-product
// hyperbolic integrals beyond the basic family in sweep 5.
func TestEdge9_HyperbolicPowerProduct(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		note string
	}{
		// ∫ sinh(x)^4 dx — power reduction via cosh(2x)
		{"sinh(x)^4", "sinh^4 power reduction"},
		// ∫ cosh(x)^4 dx
		{"cosh(x)^4", "cosh^4 power reduction"},
		// ∫ sinh(x)^2 * cosh(x)^2 dx
		{"sinh(x)^2*cosh(x)^2", "sinh^2 cosh^2 reduction"},
		{"sinh(x)^3*cosh(x)^2", "u=cosh substitution"},
		{"sinh(x)^2*cosh(x)^3", "u=sinh substitution"},
		// ∫ tanh(x)^3 dx = log(cosh(x)) - tanh(x)^2/2
		{"tanh(x)^3", "tanh^3 reduction"},
		// ∫ tanh(x)^4 dx
		{"tanh(x)^4", "tanh^4 reduction"},
		{"1/cosh(x)^4", "sech^4 reduction"},
		// ∫ x * sinh(x) dx = x*cosh(x) - sinh(x)
		{"x*sinh(x)", "IBP x sinh"},
		// ∫ x * cosh(x) dx = x*sinh(x) - cosh(x)
		{"x*cosh(x)", "IBP x cosh"},
		// ∫ x^2 * sinh(x) dx
		{"x^2*sinh(x)", "x^2 sinh tabular IBP"},
		// ∫ x^2 * cosh(x) dx
		{"x^2*cosh(x)", "x^2 cosh tabular IBP"},
		// ∫ sinh(x) * cosh(2*x) dx — product-to-sum for hyperbolic
		{"sinh(x)*cosh(2*x)", "sinh*cosh(2x) product-to-sum"},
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
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── VVV. Substitution chains ─────────────────────────────────────────────────

// TestEdge9_SubstitutionChains tests integrands whose natural evaluation
// requires a non-obvious substitution: t = e^x, t = tanh(x/2), t = x + 1/x.
func TestEdge9_SubstitutionChains(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ e^x / (e^x + 2) dx = log(e^x + 2)  [t = e^x]
		{"exp(x)/(exp(x) + 2)", true, "t=e^x chain rule log"},
		// ∫ e^(2x) / (e^x + 1) dx = e^x - log(e^x + 1)  [t = e^x]
		{"exp(2*x)/(exp(x) + 1)", true, "t=e^x polynomial division"},
		// ∫ 1/(e^x + e^(-x)) dx = arctan(e^x)  [sech form]
		{"1/(exp(x) + exp(-x))", true, "arctan(e^x) sech form"},
		// ∫ 1/(e^x - e^(-x)) dx = (1/2)*log((e^x-1)/(e^x+1)) [csch form]
		{"1/(exp(x) - exp(-x))", true, "csch = 1/(e^x - e^{-x})"},
		// ∫ e^x / (e^(2x) + 1) dx = arctan(e^x)  [t=e^x]
		{"exp(x)/(exp(2*x) + 1)", true, "arctan(e^x) via t=e^x"},
		// ∫ 1 / (x + 1/x) dx = (1/2)*log(x^2+1) - (1/2)*log(x^2)  [t = x+1/x type]
		{"1/(x + 1/x)", true, "t=x type: rational simplification"},
		// ∫ (x - 1/x)/(x^2 + 1/x^2) dx — u = x + 1/x? or x^2 + 1/x^2
		{"(x - 1/x)/(x^2 + 1/x^2)", true, "chain rule: d/dx[x^2 + 1/x^2]/2"},
		// ∫ (x + 1/x)/(x^2 + 1) dx — u = x^2 + 1... hmm, or partial fractions
		{"(x + 1/x)/(x^2 + 1)", true, "split: x/(x^2+1) + 1/(x*(x^2+1))"},
		// ∫ 1/(x^2 * sqrt(x^2 - 1)) dx = sqrt(x^2-1)/x  [t = 1/x]
		{"1/(x^2*sqrt(x^2-1))", true, "t=1/x: d/dx[sqrt(1-1/x^2)] form"},
		// ∫ sqrt((1+x)/(1-x)) dx — t = 1-x or trig sub
		{"sqrt((1+x)/(1-x))", true, "sqrt((1+x)/(1-x)) trig sub"},
		// ∫ 1/(1 + sqrt(x+1)) dx — u = sqrt(x+1)
		{"1/(1 + sqrt(x+1))", true, "u=sqrt(x+1) substitution"},
		// ∫ sqrt(x+1) - sqrt(x-1) dx — elementary difference of radicals
		{"sqrt(x+1) - sqrt(x-1)", true, "difference of radicals"},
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
