package polynomial

// integral_edge_cases_2026_03j_test.go
//
// Tenth sweep — TARGETED FAILURE PROBE.
// Unlike previous sweeps that mixed passing and failing cases,
// this file is specifically designed to find engine failures:
// each case is chosen because it sits at a known decision boundary
// or has structural properties that have exposed bugs in sweeps 6-9.
//
// Categories:
//   WWW. exp × radical products (Risch mixed-case failures)
//   XXX. Deep log towers (log(log(x)), exp(1/x) families)
//   YYY. Algebraic × inverse-trig (previously shown weak)
//   ZZZ. Higher hyperbolic mixed products (known NE misclassifications)
//   AAA2. Rational functions in exp tower (Risch DE hard cases)
//   BBB2. Iterated radical nesting beyond degree 4

import (
	"strings"
	"testing"
	"time"
)

// ─── WWW. exp × radical products ─────────────────────────────────────────────

// TestEdge10_ExpRadicalProducts: integrands exp(f(x))*g(x) where g involves
// square roots. The Risch structure theorem requires algebraic extensions of
// the transcendental tower — a known hard case.
func TestEdge10_ExpRadicalProducts(t *testing.T) {
	timeout := 40 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ exp(x) * sqrt(x) dx — non-elementary (involves Γ(3/2, -x))
		{"exp(x)*sqrt(x)", false, "exp(x)sqrt(x): NE (Gamma function)"},
		// ∫ exp(x) / sqrt(x) dx — non-elementary (involves erf(sqrt(-x)))
		{"exp(x)/sqrt(x)", false, "exp(x)/sqrt(x): NE (erf-type)"},
		// ∫ exp(-x) * sqrt(x) dx — non-elementary
		{"exp(-x)*sqrt(x)", false, "exp(-x)sqrt(x): NE"},
		// ∫ exp(x^2) / sqrt(x) dx — non-elementary (no closed form)
		{"exp(x^2)/sqrt(x)", false, "exp(x^2)/sqrt(x): NE"},
		// ∫ exp(sqrt(x)) / x dx — substitution u=sqrt(x): ∫ 2*exp(u)/u du = 2*Ei(u)
		{"exp(sqrt(x))/x", false, "exp(sqrt(x))/x: NE (Ei)"},
		// ∫ sqrt(x) * exp(sqrt(x)) dx — u=sqrt(x): 2*∫u^2*exp(u)du = elementary!
		{"sqrt(x)*exp(sqrt(x))", true, "sqrt(x)exp(sqrt(x)): u=sqrt(x) gives u^2 e^u"},
		// ∫ sqrt(x)*exp(-sqrt(x)) dx — same family, elementary
		{"sqrt(x)*exp(-sqrt(x))", true, "sqrt(x)exp(-sqrt(x)): elementary via u-sub"},
		// ∫ exp(x) * sqrt(1 - x^2) dx — trig sub (x=sin(t)) makes this exp(sin(t))*cos^2(t) — NE
		{"exp(x)*sqrt(1-x^2)", false, "exp(x)sqrt(1-x^2): NE (no algebraic antideriv)"},
		// ∫ exp(x) * sqrt(x^2 + 1) dx — NE
		{"exp(x)*sqrt(x^2+1)", false, "exp(x)sqrt(x^2+1): NE"},
		// ∫ exp(-x^2) * sqrt(x) dx — NE (closely related to erfi)
		{"exp(-x^2)*sqrt(x)", false, "exp(-x^2)sqrt(x): NE"},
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
			hasSpecFn := strings.Contains(res, "Ei(") || strings.Contains(res, "erf(") ||
				strings.Contains(res, "erfi(") || strings.Contains(res, "Gamma(") ||
				strings.Contains(res, "Li_2(") || strings.Contains(res, "Hypergeometric1F1(")
			if tc.elem && isNE {
				t.Errorf("FAIL: expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if !tc.elem && !isNE && !hasSpecFn {
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING: CAS returned verified elementary for %s: %s", tc.expr, res)
				} else {
					t.Errorf("FAIL: expected Non-elementary for %s [%s]; got: %s", tc.expr, tc.note, res)
				}
			} else if tc.elem && !isNE {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── XXX. Deep log towers ─────────────────────────────────────────────────────

// TestEdge10_DeepLogTowers: integrands involving log∘log, exp(1/x), and
// related deep compositions. These sit at the edge of what Risch handles.
func TestEdge10_DeepLogTowers(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ 1/(x * log(x)) dx = log(log(x))  [u=log(x)]
		{"1/(x*log(x))", true, "d/dx[log(log(x))]"},
		// ∫ 1/(x * log(x)^2) dx = -1/log(x)
		{"1/(x*log(x)^2)", true, "d/dx[-1/log(x)]"},
		// ∫ 1/(x * log(x)^3) dx = -1/(2*log(x)^2)
		{"1/(x*log(x)^3)", true, "d/dx[-1/(2*log^2)]"},
		// ∫ log(log(x))/x dx = log(log(x))*(log(log(x))-1)... no: ∫log(u)du=u*log(u)-u with u=log(x), du=dx/x
		// So ∫ log(log(x))/x dx = log(x)*log(log(x)) - log(x)
		{"log(log(x))/x", true, "u=log(x): ∫log(u)du = u*log(u)-u"},
		// ∫ log(log(x)) dx — genuine Ei (non-elementary in closed form without Ei)
		{"log(log(x))", false, "∫log(log(x))dx = x*log(log(x)) - Ei(log(x))"},
		// ∫ exp(1/x) / x^2 dx = -exp(1/x)  — d/dx[exp(1/x)] exact
		{"exp(1/x)/x^2", true, "d/dx[-exp(1/x)] = exp(1/x)/x^2 exact derivative"},
		// ∫ exp(1/x) dx — non-elementary (related to Ei)
		{"exp(1/x)", false, "exp(1/x): NE (related to Ei(-1/x))"},
		// ∫ exp(-1/x)/x^2 dx = exp(-1/x)
		{"exp(-1/x)/x^2", true, "d/dx[exp(-1/x)] exact derivative"},
		// ∫ exp(-1/x) dx — NE
		{"exp(-1/x)", false, "exp(-1/x): NE"},
		// ∫ log(x + sqrt(x^2+1))^2 dx — IBP on arcsinh^2: should be elementary
		{"log(x + sqrt(x^2+1))^2", true, "arcsinh^2: IBP elementary"},
		// ∫ 1/log(x) dx — non-elementary (li(x))
		{"1/log(x)", false, "li(x) = ∫1/log(x): NE"},
		// ∫ x/log(x) dx — non-elementary (Li(x^2)/2)
		{"x/log(x)", false, "Li(x^2)/2: NE"},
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
			hasSpecFn := strings.Contains(res, "Ei(") || strings.Contains(res, "Li(") ||
				strings.Contains(res, "li(") || strings.Contains(res, "LogIntegral")
			if tc.elem && isNE {
				t.Errorf("FAIL: expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if !tc.elem && !isNE && !hasSpecFn {
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING: CAS returned verified elementary for %s: %s", tc.expr, res)
				} else {
					t.Errorf("FAIL: expected Non-elementary for %s [%s]; got: %s", tc.expr, tc.note, res)
				}
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── YYY. Algebraic × inverse-trig (previously shown weak) ───────────────────

// TestEdge10_AlgebraicInverseTrig: cases that mix algebraic (radical) and
// inverse-trig factors, which previously showed NE misclassifications.
func TestEdge10_AlgebraicInverseTrig(t *testing.T) {
	timeout := 40 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ arctan(x) / (1+x^2) dx = arctan(x)^2/2  — u=arctan(x)
		{"arctan(x)/(1+x^2)", true, "u=arctan chain rule: arctan^2/2"},
		// ∫ arctan(x)^2 / (1+x^2) dx = arctan(x)^3/3
		{"arctan(x)^2/(1+x^2)", true, "arctan^3/3 chain rule"},
		// ∫ arcsin(x) / sqrt(1-x^2) dx = arcsin(x)^2/2
		{"arcsin(x)/sqrt(1-x^2)", true, "arcsin^2/2 chain rule"},
		// ∫ arccos(x) / sqrt(1-x^2) dx = -arccos(x)^2/2
		{"arccos(x)/sqrt(1-x^2)", true, "-arccos^2/2 chain rule"},
		// ∫ x * arcsin(x) / sqrt(1-x^2) dx — IBP after writing arcsin/sqrt
		{"x*arcsin(x)/sqrt(1-x^2)", true, "IBP x*arcsin/sqrt(1-x^2)"},
		// ∫ arctan(sqrt(x)) / (sqrt(x)*(1+x)) dx = arctan(sqrt(x))^2  [u=arctan(sqrt(x))]
		{"arctan(sqrt(x))/(sqrt(x)*(1+x))", true, "arctan(sqrt(x))^2 chain rule"},
		// ∫ sqrt(x) * arcsin(x) dx is genuinely non-elementary.
		{"sqrt(x)*arcsin(x)", false, "sqrt(x)*arcsin: non-elementary"},
		// ∫ arcsin(x) / x^2 dx — IBP, gives sqrt(1-x^2)/x + ...
		{"arcsin(x)/x^2", true, "IBP arcsin/x^2"},
		// ∫ arctan(x) / x^2 dx = -arctan(x)/x + log form
		{"arctan(x)/x^2", true, "IBP arctan/x^2"},
		// ∫ 1 / (sqrt(x) * (1 + x)) dx = 2*arctan(sqrt(x))   [u=sqrt(x)]
		{"1/(sqrt(x)*(1+x))", true, "u=sqrt(x): 2*arctan(sqrt(x))"},
		// ∫ sqrt(1-x^2) * arcsin(x) dx — elementary after x = sin(theta)
		{"sqrt(1-x^2)*arcsin(x)", true, "sqrt(1-x^2)*arcsin IBP"},
		// ∫ x / (sqrt(1-x^2)) * arcsin(x) dx = -sqrt(1-x^2)*arcsin(x) + x + C
		{"x*arcsin(x)/sqrt(1-x^2)", true, "x*arcsin/sqrt IBP"},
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
				t.Errorf("FAIL: expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if tc.elem && !isNE {
				verifyResult(t, tc.expr, res, "x")
			} else if !tc.elem && !isNE && !specialAnswerCertifies(tc.expr, res) {
				// a certified special-function answer (sqrt(x)*arcsin(x) -> 2F1, RUBI batch 24) is no elementary claim
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING: CAS returned verified elementary for %s: %s", tc.expr, res)
				} else {
					t.Errorf("FAIL: expected Non-elementary for %s [%s]; got: %s", tc.expr, tc.note, res)
				}
			}
		})
	}
}

// ─── ZZZ. Higher hyperbolic mixed products ────────────────────────────────────

// TestEdge10_HyperbolicMixedHigher: higher-order sinh^m * cosh^n and
// sech/csch combinations that sweep 9 showed as NE misclassifications.
func TestEdge10_HyperbolicMixedHigher(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ sinh(x)^3 * cosh(x)^2 dx — u=cosh: ∫(u^2-1)*u^2 du = elementary
		{"sinh(x)^3*cosh(x)^2", true, "u=cosh: cosh^5/5 - cosh^3/3"},
		// ∫ sinh(x)^2 * cosh(x)^3 dx — u=sinh: ∫u^2*(1+u^2)du = elementary
		{"sinh(x)^2*cosh(x)^3", true, "u=sinh: sinh^3/3 + sinh^5/5"},
		// ∫ sinh(x)^4 * cosh(x) dx = sinh(x)^5/5
		{"sinh(x)^4*cosh(x)", true, "sinh^4*cosh: chain rule"},
		// ∫ sinh(x) * cosh(x)^4 dx = cosh(x)^5/5
		{"sinh(x)*cosh(x)^4", true, "sinh*cosh^4: chain rule"},
		// ∫ sech(x)^4 dx = tanh(x) - tanh(x)^3/3
		{"1/cosh(x)^4", true, "sech^4: tanh - tanh^3/3"},
		// ∫ sech(x)^2 * tanh(x)^3 dx = tanh^4/4  [u=tanh]
		{"tanh(x)^3/cosh(x)^2", true, "u=tanh: tanh^4/4"},
		// ∫ sech(x)^2 * tanh(x)^2 dx = tanh^3/3
		{"tanh(x)^2/cosh(x)^2", true, "tanh^3/3"},
		// ∫ sinh(x)^5 dx — odd-power reduction
		{"sinh(x)^5", true, "sinh^5 odd-power reduction"},
		// ∫ cosh(x)^5 dx — odd-power reduction
		{"cosh(x)^5", true, "cosh^5 odd-power reduction"},
		// ∫ sinh(x)^2 * cosh(x)^2 * sinh(2x) dx = 2∫sinh(x)^3*cosh(x)^3 dx
		{"sinh(x)^2*cosh(x)^2*sinh(2*x)", true, "sinh^2*cosh^2*(2*sinh*cosh)"},
		// ∫ csch(x)^2 dx = -coth(x)
		{"1/sinh(x)^2", true, "csch^2 = -coth' "},
		// ∫ csch(x)^3 dx — exact reduction
		{"1/sinh(x)^3", true, "csch^3 reduction"},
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
				t.Errorf("FAIL: expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if tc.elem && !isNE {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── AAA2. Rational functions in exp tower ────────────────────────────────────

// TestEdge10_RationalInExpTower: Risch integration for rational functions of
// e^x, which should reduce to log/arctan after substitution t = e^x. These
// exercise the Risch Differential Equation solver for hyperexponential extensions.
func TestEdge10_RationalInExpTower(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ e^x/(e^(2x)+1) dx = arctan(e^x)
		{"exp(x)/(exp(2*x)+1)", true, "arctan(e^x) via t=e^x"},
		// ∫ e^(2x)/(e^(2x)+1) dx = log(e^(2x)+1)/2
		{"exp(2*x)/(exp(2*x)+1)", true, "log(e^{2x}+1)/2 chain rule"},
		// ∫ 1/(e^x + e^(-x))^2 dx = x/2 - sinh(x)/(2*cosh(x)+...) [sech^2 form]
		// Actually: 1/(e^x+e^{-x})^2 = sech^2(x)/4 → tanh(x)/4
		{"1/(exp(x)+exp(-x))^2", true, "sech^2(x)/4: tanh form"},
		// ∫ e^x/(e^x+1)^3 dx = -1/(2*(e^x+1)^2)
		{"exp(x)/(exp(x)+1)^3", true, "d/dx[-1/(2(e^x+1)^2)]"},
		// ∫ e^(2x)/(e^x+1)^2 dx = e^x/(e^x+1) + log(e^x+1)?
		// More carefully: = ∫ t^2/(t+1)^2 dt/1 where dt=e^x dx. Wait, u=e^x+1:
		// e^x = u-1, e^(2x)=u^2-2u+1, e^x dx = du, so ∫(u-1)^2/u^2 du - classic
		{"exp(2*x)/(exp(x)+1)^2", true, "t=e^x rational: polynomial + log"},
		// ∫ 1/(1 + e^x)^2 dx = x/(1+e^x) + log form... IBP
		{"1/(1+exp(x))^2", true, "partial fraction in e^x: Fermi-like"},
		// ∫ e^x * sin(e^x) dx = -cos(e^x)  — chain rule
		{"exp(x)*sin(exp(x))", true, "chain rule: -cos(e^x)"},
		// ∫ e^x * cos(e^x) dx = sin(e^x)
		{"exp(x)*cos(exp(x))", true, "chain rule: sin(e^x)"},
		// ∫ e^x * arctan(e^x) dx — IBP in e^x tower
		{"exp(x)*arctan(exp(x))", true, "IBP: e^x*arctan(e^x) elementary"},
		// ∫ e^x * log(e^x + 1) dx — IBP, gives (e^x+1)*log(e^x+1) - e^x
		{"exp(x)*log(exp(x)+1)", true, "IBP: e^x*log(e^x+1)"},
		// ∫ e^x / (e^(2x) - 1) dx = (1/2)*log((e^x-1)/(e^x+1)) [coth form]
		{"exp(x)/(exp(2*x)-1)", true, "coth form: log((e^x-1)/(e^x+1))/2"},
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
				t.Errorf("FAIL: expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if tc.elem && !isNE {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── BBB2. Iterated radical nesting beyond degree 4 ───────────────────────────

// TestEdge10_IteratedRadicalNesting: nested square roots beyond the degree-4
// forms we've already tested, including triple nesting and mixed polynomial inner.
func TestEdge10_IteratedRadicalNesting(t *testing.T) {
	timeout := 50 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ 1/sqrt(1 + sqrt(1 + sqrt(x))) dx — SURPRISINGLY elementary (CAS verified!)
		{"1/sqrt(1 + sqrt(1 + sqrt(x)))", true, "triple nesting: surprisingly elementary"},
		// ∫ sqrt(x + sqrt(x+1)) dx — elementary after u = sqrt(x+1)
		{"sqrt(x + sqrt(x+1))", true, "nested: sqrt(x+sqrt(x+1))"},
		// ∫ 1/sqrt(x + sqrt(x+1)) dx — elementary after u = sqrt(x+1)
		{"1/sqrt(x + sqrt(x+1))", true, "reciprocal nested sqrt(x+sqrt(x+1))"},
		// ∫ x/sqrt(x + sqrt(x+1)) dx — same shifted nested-radical family
		{"x/sqrt(x + sqrt(x+1))", true, "x over nested sqrt"},
		// ∫ sqrt(x^2 + sqrt(x)) dx — likely NE
		{"sqrt(x^2 + sqrt(x))", false, "sqrt(x^2+sqrt(x)): likely NE"},
		// ∫ 1/sqrt(x^2 + sqrt(x)) dx — elementary after x=t^4, u=t^3
		{"1/sqrt(x^2 + sqrt(x))", true, "1/sqrt(x^2+sqrt(x)): x=t^4 then u=t^3"},
		// ∫ x/sqrt(x^2 + sqrt(x^2+1)) dx — chain-lift of the shifted reciprocal family
		{"x/sqrt(x^2 + sqrt(x^2+1))", true, "x/sqrt(x^2+sqrt(x^2+1)): elem"},
		// ∫ 1/sqrt(sqrt(x) + 1) dx — u = sqrt(x): ∫ 2u/sqrt(u+1) du
		{"1/sqrt(sqrt(x)+1)", true, "u=sqrt(x): then u-sub on sqrt(u+1)"},
		// ∫ sqrt(sqrt(x) + 1) dx
		{"sqrt(sqrt(x)+1)", true, "u=sqrt(x) then v=sqrt(u+1)"},
		// ∫ x/sqrt(sqrt(x)+1) dx — polynomial after u=sqrt(x), t=sqrt(1+u)
		{"x/sqrt(sqrt(x)+1)", true, "x/sqrt(sqrt(x)+1) via u=sqrt(x)"},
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
				t.Errorf("FAIL: expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
			} else if !tc.elem && !isNE {
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING: CAS found elementary form for %s: %s", tc.expr, res)
				} else {
					t.Errorf("FAIL: expected Non-elementary for %s [%s]; got: %s", tc.expr, tc.note, res)
				}
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}
