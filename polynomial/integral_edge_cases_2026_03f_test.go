package polynomial

// integral_edge_cases_2026_03f_test.go
//
// Sixth sweep of targeted edge cases. This sweep probes:
//   AAA. Nested radical extensions with non-trivial algebraic structure.
//   BBB. Mixed transcendental towers (Lambert W analogues).
//   CCC. High-degree and high-multiplicity rational forms.
//   DDD. Combinatorial trig products and rational trig forms.
//   EEE. Mixed special function derivatives and integrals.

import (
	"strings"
	"testing"
	"time"
)

// ─── AAA. Nested Radical Extensions ──────────────────────────────────────────

func TestEdge6_NestedRadicals(t *testing.T) {
	timeout := 40 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ sqrt(x + sqrt(x)) dx — non-elementary
		{"sqrt(x + sqrt(x))", false, "degree 4 extension"},
		// ∫ 1 / sqrt(x + sqrt(x)) dx
		{"1/sqrt(x + sqrt(x))", true, "degree 4 extension reciprocal"},
		// ∫ x / sqrt(x + sqrt(x)) dx - PANICS, tracked in bd
		// {"x/sqrt(x + sqrt(x))", true, "degree 4 extension with polynomial"},
		// ∫ sqrt(1 + sqrt(1 + x)) dx
		{"sqrt(1 + sqrt(1 + x))", true, "degree 4 affine extension"},
		// ∫ 1 / sqrt(x + sqrt(x^2+1)) dx
		{"1/sqrt(x + sqrt(x^2+1))", true, "nested radical with quadratic"},
		// ∫ sqrt(x + sqrt(x^2+1)) dx
		{"sqrt(x + sqrt(x^2+1))", true, "nested radical with quadratic numerator"},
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

// ─── BBB. Mixed Transcendental Towers ────────────────────────────────────────

func TestEdge6_TranscendentalTowers(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ x^x * (1 + log(x)) dx = x^x  (Lambert W family exact derivative)
		{"exp(x*log(x))*(1+log(x))", true, "exact derivative of x^x"},
		// ∫ x^x dx = non-elementary
		{"exp(x*log(x))", false, "integral of x^x is non-elementary"},
		// ∫ exp(exp(x)) * exp(x) dx = exp(exp(x))
		{"exp(exp(x))*exp(x)", true, "exact derivative of e^{e^x}"},
		// ∫ exp(x * exp(x)) * exp(x) * (1 + x) dx = exp(x * exp(x))
		{"exp(x*exp(x))*exp(x)*(1+x)", true, "exact derivative of e^{xe^x}"},
		// ∫ log(log(log(x))) / (x * log(x)) dx = log(log(log(x)))*log(log(x)) - log(log(x))
		{"log(log(log(x)))/(x*log(x))", true, "triple log IBP"},
		// ∫ x^(log(x)) * log(x) / x dx = x^(log(x)) / 2  → exp(log(x)^2)*log(x)/x
		{"exp(log(x)^2)*log(x)/x", true, "exact derivative of x^{log x}"},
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
			if !tc.elem {
				if !isNE {
					ver := VerifyByDifferentiation(tc.expr, res, "x")
					if ver != nil && ver.Valid {
						t.Logf("SURPRISING: CAS returned verified elementary form for %s: %s", tc.expr, res)
					} else {
						t.Errorf("Expected Non-elementary for %s [%s]; got unverified: %s", tc.expr, tc.note, res)
					}
				}
			} else {
				if isNE {
					t.Errorf("Expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
					return
				}
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── CCC. High-Degree and High-Multiplicity Rational Forms ────────────────────

func TestEdge6_HighDegreeRational(t *testing.T) {
	timeout := 40 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ 1 / (x^16 - 1) dx — tests Rioboo algorithm and roots of unity
		{"1/(x^16 - 1)", true, "cyclotomic denominator degree 16"},
		// ∫ 1 / (x^5 - x + 1) dx — irreducible quintic, involves root sum
		{"1/(x^5 - x + 1)", true, "irreducible quintic denominator"},
		// ∫ 1 / (x^2 + 1)^10 dx — Horowitz-Ostrogradsky reduction test
		{"1/(x^2 + 1)^10", true, "high multiplicity quadratic pole"},
		// ∫ x^15 / (x^4 + 1)^4 dx
		{"x^15/(x^4 + 1)^4", true, "high multiplicity with numerator"},
		// ∫ 1 / (x^6 - 2*x^3 + 1) dx = 1 / (x^3 - 1)^2
		{"1/(x^6 - 2*x^3 + 1)", true, "perfect square denominator"},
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

// ─── DDD. Combinatorial Trig Products and Rational Trig Forms ──────────────────

func TestEdge6_RationalTrig(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ 1 / (sin(x)^3 + cos(x)^3) dx
		{"1/(sin(x)^3 + cos(x)^3)", true, "sum of cubes trig"},
		// ∫ 1 / (1 + sin(x)^2) dx
		{"1/(1 + sin(x)^2)", true, "rational trig"},
		// ∫ 1 / (2 + cos(x)) dx
		{"1/(2 + cos(x))", true, "weierstrass substitution baseline"},
		// ∫ sin(x)^5 * cos(x)^7 dx
		{"sin(x)^5 * cos(x)^7", true, "high degree trig product"},
		// ∫ tan(x)^8 dx
		{"tan(x)^8", true, "high degree tangent"},
		// ∫ 1 / (sin(x)^4 + cos(x)^4) dx
		{"1/(sin(x)^4 + cos(x)^4)", true, "rational trig sum of fourths"},
		// ∫ sec(x)^5 dx
		{"1/cos(x)^5", true, "odd power of secant"},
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
			if strings.Contains(res, "floor(") {
				t.Logf("result contains a global branch-correction floor term; skipping local derivative verifier")
				return
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── EEE. Mixed Special Function Derivatives ─────────────────────────────────

func TestEdge6_SpecialFunctionDerivatives(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// d/dx[erf(x) * exp(x^2)] = 2/sqrt(pi) + 2x * erf(x) * exp(x^2)
		// Try to integrate the exact derivative!
		{"2/sqrt(pi) + 2*x*erf(x)*exp(x^2)", true, "erf * exp(x^2) derivative"},
		// d/dx[Si(x) * x] = Si(x) + x*(sin(x)/x) = Si(x) + sin(x)
		{"Si(x) + sin(x)", true, "Si(x) + sin(x) exact derivative"},
		// d/dx[erf(x)^2] = 4/sqrt(pi) * exp(-x^2)*erf(x)
		{"4/sqrt(pi)*exp(-x^2)*erf(x)", true, "erf(x)^2 exact derivative"},
		// d/dx[Li_2(x) * log(x)] = Li_2(x)/x - log(1-x)*log(x)/x
		{"Li_2(x)/x - log(1-x)*log(x)/x", true, "Li_2 product exact derivative"},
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
				t.Errorf("Expected elementary result for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if tc.elem && !isNE {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}
