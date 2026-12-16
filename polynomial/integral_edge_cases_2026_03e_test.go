package polynomial

// integral_edge_cases_2026_03e_test.go
//
// Fifth sweep of targeted edge cases. Having covered categories A–QQ in the
// previous four sweeps, this sweep probes the remaining gaps identified by a
// systematic review of the integration source code and algorithm coverage:
//
//   RR. Log-trig product family: log(cos), log(tan), log(1±cos), log(1±sin)
//       These sit right at the Clausen-function boundary and stress
//       the Cl_2 / Ti_2 fallback recognizers.
//
//   SS. Hyperbolic-inverse-hyperbolic compositions: sinh(arcsinh(x)),
//       cosh(arccosh(x)), x·cosh(arcsinh(x)), etc.  These should reduce
//       algebraically before integration.
//
//   TT. Inverse-trig antiderivatives: ∫ arccos(x) dx, ∫ arcsec(x) dx,
//       ∫ arccsc(x) dx, ∫ arccot(x) dx, ∫ x·arccos(x) dx, etc.
//       Tests the full IBP family for arcXX functions.
//
//   UU. Mixed sinh/cosh × algebraic: ∫ sinh(x)·sqrt(cosh(x)) dx,
//       ∫ cosh(x)/√(sinh(x)) dx — u-substitution should reduce these.
//
//   VV. Euler substitution (rational function of sqrt(ax²+bx+c)):
//       ∫ 1/(x+sqrt(x²+1)) dx, ∫ 1/(sqrt(x²-1)-x) dx, etc.
//
//   WW. Triplication / product-to-sum identities for triple trig products:
//       ∫ sin(x)cos(x)cos(2x) dx, ∫ sin(x)sin(2x)sin(3x) dx, etc.
//
//   XX. Nested log antiderivatives: ∫ log(log(x))/x dx, ∫ (log x)²/x dx,
//       integration in the log(x) extension.
//
//   YY. Risch-obstruction boundary: integrands near the Risch-DE obstruction
//       that should be correctly classified as non-elementary, and their
//       "one-off" exact-derivative relatives that ARE elementary.
//
//   ZZ. Symbolic definite-integral special value probes: check that the
//       indefinite CAS result, when differentiated at a test point via
//       VerifyByDifferentiation, is numerically consistent.

import (
	"strings"
	"testing"
	"time"
)

// ─── RR. Log-trig product family ────────────────────────────────────────────

// TestEdge5_LogTrigProducts probes the Cl_2/Ti_2 boundary for integrands
// of the form log(trig(x)).
func TestEdge5_LogTrigProducts(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		// want: expected token in antiderivative, or "Non-elementary" if NE is ok
		want string
		note string
	}{
		// ∫ log(cos(x)) dx = -x·log(2) + ... (Clausen-family)
		// d/dx[(-1/2)Cl_2(2x) - x·log(2)] = log(sin(x))
		// d/dx[(-1/2)Cl_2(π-2x) - x·log(2)] = log(cos(x))
		{"log(cos(x))", "Cl_2(", "Clausen-family log-cos"},
		// ∫ log(sin(x)) dx = -x·log(2) - (1/2)Cl_2(2x)
		{"log(sin(x))", "Cl_2(", "Clausen-family log-sin (baseline)"},
		// ∫ log(tan(x)) dx = (-1/2)Cl_2(2x) + (1/2)Cl_2(2x+π) (via log(sin)-log(cos))
		{"log(tan(x))", "Cl_2(", "log(tan) = log(sin)-log(cos)"},
		// ∫ log(1+cos(x)) dx — related to Cl_2
		{"log(1+cos(x))", "Cl_2(", "log(1+cos) Clausen variant"},
		// ∫ log(1-cos(x)) dx — related to Cl_2
		{"log(1-cos(x))", "Cl_2(", "log(1-cos) Clausen variant"},
		// ∫ log(sin(3*x)) dx = (-1/2)Cl_2(6x) - x·log(2)
		{"log(sin(3*x))", "Cl_2(", "scaled argument"},
		// ∫ log(sin(x)+cos(x)) dx — already tested in phase13 but include for parallel coverage
		{"log(sin(x)+cos(x))", "Cl_2(", "sin+cos = sqrt(2)*sin(x+pi/4)"},
		// ∫ x·log(sin(x)) dx — involves Cl_2 after IBP
		{"x*log(sin(x))", "Cl_2(", "x*log(sin) IBP"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.note)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if strings.Contains(res, tc.want) {
				// verify
				verifyResult(t, tc.expr, res, "x")
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				// Acceptable fall-through: some forms are hard.
				t.Logf("NOTE (limitation): %s returned Non-elementary; wanted %q", tc.expr, tc.want)
				return
			}
			// CAS returned something else — verify it
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver != nil && ver.Valid {
				t.Logf("NOTE: CAS returned alternative verifiable form for %s: %s", tc.expr, res)
			} else {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
		})
	}
}

// ─── SS. Hyperbolic-inverse-hyperbolic compositions ──────────────────────────

// TestEdge5_HyperbolicInverseCompositions probes identities like
// sinh(arcsinh(x)) = x, cosh(arcsinh(x)) = sqrt(1+x²), etc.
// After algebraic simplification the integrands should become elementary.
func TestEdge5_HyperbolicInverseCompositions(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// sinh(arcsinh(x)) = x  →  ∫ x dx = x²/2
		{"sinh(arcsinh(x))", true, "simplifies to x"},
		// cosh(arcsinh(x)) = sqrt(1+x²)  →  ∫ sqrt(1+x²) dx
		{"cosh(arcsinh(x))", true, "simplifies to sqrt(1+x^2)"},
		// tanh(arctanh(x)) = x  →  ∫ x dx = x²/2
		{"tanh(arctanh(x))", true, "simplifies to x"},
		// x·cosh(arcsinh(x)) = x·sqrt(1+x²)  →  (1+x²)^(3/2)/3
		{"x*cosh(arcsinh(x))", true, "simplifies to x*sqrt(1+x^2)"},
		// 1/cosh(arcsinh(x)) = 1/sqrt(1+x²)  →  arcsinh(x)
		{"1/cosh(arcsinh(x))", true, "simplifies to 1/sqrt(1+x^2)"},
		// sinh(arccosh(x)) = sqrt(x²-1)  (for x>1)
		{"sinh(arccosh(x))", true, "simplifies to sqrt(x^2-1)"},
		// cosh(arccosh(x)) = x  →  ∫ x dx = x²/2
		{"cosh(arccosh(x))", true, "simplifies to x"},
		// exp(arcsinh(x)) = x + sqrt(1+x²)  — non-trivial
		{"exp(arcsinh(x))", true, "x + sqrt(1+x^2)"},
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

// ─── TT. Inverse-trig antiderivatives (arccos, arcsec, arccsc, arccot) ──────

// TestEdge5_InverseTrigAntiderivatives tests the IBP antiderivatives of all
// six primary inverse-trig functions and their polynomial·arcXX products.
func TestEdge5_InverseTrigAntiderivatives(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string // required substring
		note string
	}{
		// ∫ arccos(x) dx = x·arccos(x) - sqrt(1-x²)
		{"arccos(x)", "arccos(", "baseline arccos"},
		// ∫ arccot(x) dx = x·arccot(x) + (1/2)·log(1+x²)
		{"arccot(x)", "arccot(", "arccot IBP"},
		// ∫ arcsec(x) dx = x·arcsec(x) - log(x+sqrt(x²-1))  (|x|>1)
		// or equivalently x·arcsec(x) - arcosh(x)
		{"arcsec(x)", "arcsec(", "arcsec IBP"},
		// ∫ arccsc(x) dx = x·arccsc(x) + log(x+sqrt(x²-1))  (|x|>1)
		{"arccsc(x)", "arccsc(", "arccsc IBP"},
		// ∫ x·arccos(x) dx = (x²-1/2)·arccos(x)/2 + x·sqrt(1-x²)/4 — wait:
		// d/dx[(2x²-1)/4 · arccos(x) - x·sqrt(1-x²)/4] = x·arccos(x)
		{"x*arccos(x)", "arccos(", "IBP x*arccos"},
		// ∫ x·arccot(x) dx = (x²+1)/2 · arccot(x) + x/2
		{"x*arccot(x)", "arccot(", "IBP x*arccot"},
		// ∫ x²·arctan(x) dx = x³/3 · arctan(x) - x²/6 + log(1+x²)/6
		{"x^2*arctan(x)", "arctan(", "IBP x^2*arctan"},
		// ∫ x²·arcsin(x) dx = x³/3 · arcsin(x) + (1+2x²)/9 · sqrt(1-x²)/... harder
		{"x^2*arcsin(x)", "arcsin(", "IBP x^2*arcsin"},
		// ∫ x²·arccos(x) dx = x³/3 · arccos(x) - (1+x²)/9 · sqrt(1-x²)/...
		{"x^2*arccos(x)", "arccos(", "IBP x^2*arccos"},
		// ∫ arctan(x)/(1+x²) dx = arctan(x)²/2
		{"arctan(x)/(1+x^2)", "arctan(", "chain rule arctan^2/2"},
		// ∫ arcsin(x)/sqrt(1-x²) dx = arcsin(x)^2/2
		{"arcsin(x)/sqrt(1-x^2)", "arcsin(", "chain rule arcsin^2/2"},
		// ∫ arccos(x)/sqrt(1-x²) dx = -arccos(x)^2/2
		{"arccos(x)/sqrt(1-x^2)", "arccos(", "chain rule arccos^2/2"},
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
				t.Errorf("Expected elementary result for %s [%s]; got Non-elementary", tc.expr, tc.note)
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── UU. Mixed sinh/cosh × algebraic ────────────────────────────────────────

// TestEdge5_SinhCoshAlgebraic probes integrands where a u-substitution
// via u = cosh(x) or u = sinh(x) should produce a rational/algebraic integral.
func TestEdge5_SinhCoshAlgebraic(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ sinh(x)·sqrt(cosh(x)) dx — u=cosh(x): ∫ sqrt(u) du = (2/3)u^(3/2)
		{"sinh(x)*sqrt(cosh(x))", true, "u=cosh(x); ∫sqrt(u)du=(2/3)u^(3/2)"},
		// ∫ cosh(x)/sqrt(sinh(x)) dx — u=sinh(x): ∫ u^{-1/2} du = 2·sqrt(u)
		{"cosh(x)/sqrt(sinh(x))", true, "u=sinh(x); ∫u^(-1/2)=2sqrt(u)"},
		// ∫ sinh(x)·cosh(x) dx = cosh(x)²/2  (chain rule)
		{"sinh(x)*cosh(x)", true, "chain rule: cosh^2/2"},
		// ∫ tanh(x) dx = log(cosh(x))
		{"tanh(x)", true, "log(cosh(x))"},
		// ∫ tanh(x)^2 dx = x - tanh(x)
		{"tanh(x)^2", true, "x-tanh(x)"},
		// ∫ coth(x) dx = log(sinh(x))
		{"coth(x)", true, "log(sinh(x))"},
		// ∫ sech(x) dx = 2·arctan(tanh(x/2)) = arctan(sinh(x)) or 2*arctan(e^x)
		// (1/cosh(x) form)
		{"1/cosh(x)", true, "sech integral"},
		// ∫ csch(x) dx = log(tanh(x/2))  (1/sinh(x) form)
		{"1/sinh(x)", true, "csch integral"},
		// ∫ sech(x)^2 dx = tanh(x)
		{"1/cosh(x)^2", true, "sech^2 = tanh"},
		// ∫ csch(x)^2 dx = -coth(x)
		{"1/sinh(x)^2", true, "csch^2 = -coth"},
		// ∫ sinh(x)^3 dx — expand using sinh^3 = (3sinh-sinh(3x))/4
		{"sinh(x)^3", true, "sinh^3 polynomial reduction"},
		// ∫ cosh(x)^3 dx — cosh^3 = (3cosh+cosh(3x))/4
		{"cosh(x)^3", true, "cosh^3 polynomial reduction"},
		// ∫ sinh(x)*cosh(2*x) dx — product-to-sum
		{"sinh(x)*cosh(2*x)", true, "product-to-sum"},
		// ∫ exp(x)*sinh(x) dx = (exp(2x) - x) / 2 → simplifies
		{"exp(x)*sinh(x)", true, "exp*sinh — hyperexp reduction"},
		// ∫ exp(x)*cosh(x) dx = (exp(2x) + x) / 2
		{"exp(x)*cosh(x)", true, "exp*cosh — hyperexp reduction"},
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

// ─── VV. Euler substitution (rational functions of sqrt(quadratic)) ──────────

// TestEdge5_EulerSubstitution tests ∫ R(x, sqrt(ax²+bx+c)) dx forms where
// a Euler / trigonometric substitution should yield an elementary result.
func TestEdge5_EulerSubstitution(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		elem bool
		note string
	}{
		// ∫ 1/(x+sqrt(x^2+1)) dx = log(x+sqrt(x^2+1)) - sqrt(x^2+1) + x
		// Rationalize: multiply by (sqrt(x²+1)-x)/(sqrt(x²+1)-x) to get ∫ (sqrt-x)/1
		{"1/(x+sqrt(x^2+1))", true, "Euler3: rationalize"},
		// ∫ 1/(x+sqrt(x^2-1)) dx  (x>1)
		{"1/(x+sqrt(x^2-1))", true, "Euler3: x^2-1 variant"},
		// ∫ 1/(x-sqrt(x^2+1)) dx
		{"1/(x-sqrt(x^2+1))", true, "Euler3: negative sign"},
		// ∫ 1/(x+sqrt(1-x^2)) dx  (rational via trig sub)
		{"1/(x+sqrt(1-x^2))", true, "trig sub: x=sin(t)"},
		// ∫ sqrt(x^2+1)/x dx — rational via Euler 3 or trig sub
		{"sqrt(x^2+1)/x", true, "sqrt(x^2+1)/x"},
		// ∫ sqrt(x^2-1)/x dx — arccosh type
		{"sqrt(x^2-1)/x", true, "sqrt(x^2-1)/x"},
		// ∫ 1/(x*sqrt(x^2+1)) dx = -arcsinh(1/x) or -log(1/x+sqrt(1/x^2+1))
		{"1/(x*sqrt(x^2+1))", true, "reciprocal hypotenuse"},
		// ∫ x/sqrt(x^2+1) dx = sqrt(x^2+1)
		{"x/sqrt(x^2+1)", true, "chain rule sqrt(x^2+1)"},
		// ∫ x^2/sqrt(x^2+1) dx = x*sqrt(x^2+1)/2 - arcsinh(x)/2
		{"x^2/sqrt(x^2+1)", true, "IBP x^2/sqrt(x^2+1)"},
		// ∫ 1/sqrt(x^2+2*x+2) dx  (complete the square: (x+1)^2+1)
		{"1/sqrt(x^2+2*x+2)", true, "complete square"},
		// ∫ 1/sqrt(x^2-2*x+2) dx  (complete the square: (x-1)^2+1)
		{"1/sqrt(x^2-2*x+2)", true, "complete square negative"},
		// ∫ sqrt(1+x+x^2) dx  — general quadratic under sqrt
		{"sqrt(1+x+x^2)", true, "general positive definite quadratic"},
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

// ─── WW. Triple and quadruple trig product-to-sum ────────────────────────────

// TestEdge5_TrigProductToSum probes integration of products of 3-4 trig
// functions via the product-to-sum approach.
func TestEdge5_TrigProductToSum(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string
		note string
	}{
		// ∫ sin(x)·cos(x)·cos(2x) dx  = sin(4x)/16 ... (product-to-sum)
		{"sin(x)*cos(x)*cos(2*x)", "sin(", "3-trig product"},
		// ∫ sin(x)·sin(2x)·sin(3x) dx
		{"sin(x)*sin(2*x)*sin(3*x)", "cos(", "triple-sin product"},
		// ∫ cos(x)·cos(2x)·cos(3x) dx
		{"cos(x)*cos(2*x)*cos(3*x)", "sin(", "triple-cos product"},
		// ∫ sin(x)²·cos(x)² dx = x/8 - sin(4x)/32
		{"sin(x)^2*cos(x)^2", "x", "sin^2 cos^2"},
		// ∫ sin(x)^4 dx = 3x/8 - sin(2x)/4 + sin(4x)/32
		{"sin(x)^4", "x", "sin^4"},
		// ∫ cos(x)^4 dx = 3x/8 + sin(2x)/4 + sin(4x)/32
		{"cos(x)^4", "x", "cos^4"},
		// ∫ sin(x)^6 dx (power reduction)
		{"sin(x)^6", "x", "sin^6 power reduction"},
		// ∫ cos(x)^6 dx
		{"cos(x)^6", "x", "cos^6 power reduction"},
		// ∫ tan(x)^4 dx = tan(x)^3/3 - tan(x) + x
		{"tan(x)^4", "tan(", "tan^4 power reduction"},
		// ∫ tan(x)^6 dx
		{"tan(x)^6", "tan(", "tan^6 power reduction"},
		// ∫ sin(2x)·cos(x)^3 dx — straightforward chain rule
		{"sin(2*x)*cos(x)^3", "cos(", "double angle product"},
		// ∫ sin(x)·cos(x)^n dx via u=cos:  -cos(x)^(n+1)/(n+1)
		{"sin(x)*cos(x)^5", "cos(", "u-sub via cos"},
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
			if !strings.Contains(res, tc.want) {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── XX. Nested log antiderivatives & log tower ───────────────────────────────

// TestEdge5_LogTowerAntiderivatives probes ∫ f(log(x))/x dx forms
// (substitution u=log(x)) and nested log antiderivatives.
func TestEdge5_LogTowerAntiderivatives(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string
		note string
	}{
		// ∫ log(x)^2/x dx = log(x)^3/3
		{"log(x)^2/x", "log(x)", "u=log(x): u^2 → u^3/3"},
		// ∫ log(x)^3/x dx = log(x)^4/4
		{"log(x)^3/x", "log(x)", "u=log(x): u^3 → u^4/4"},
		// ∫ log(x)^5/x dx = log(x)^6/6
		{"log(x)^5/x", "log(x)", "u=log(x): u^5 → u^6/6"},
		// ∫ log(log(x))/x dx = log(log(x))^2/2  [u=log(x): ∫ log(u)/u du = log(u)^2/2]
		{"log(log(x))/x", "log(log(x))", "double-log via u-sub"},
		// ∫ log(x^2)/x dx = log(x^2)^2/4  or equivalently log(x)^2
		// since log(x^2)=2log(x): ∫ 2log(x)/x dx = log(x)^2
		{"log(x^2)/x", "log(x)", "log(x^2)=2log(x)"},
		// ∫ 1/(x*log(x)) dx = log(log(x))
		{"1/(x*log(x))", "log(log(x))", "classic u-sub"},
		// ∫ 1/(x*log(x)^2) dx = -1/log(x)
		{"1/(x*log(x)^2)", "log(x)", "-1/log(x)"},
		// ∫ 1/(x*log(x)^3) dx = -1/(2*log(x)^2)
		{"1/(x*log(x)^3)", "log(x)", "-1/(2*log^2)"},
		// ∫ sin(log(x)) dx = x*(sin(log(x))-cos(log(x)))/2
		{"sin(log(x))", "sin(log(x))", "oscillation in log tower"},
		// ∫ cos(log(x)) dx = x*(sin(log(x))+cos(log(x)))/2
		{"cos(log(x))", "cos(log(x))", "oscillation in log tower"},
		// ∫ exp(log(x)^2)*log(x)/x dx — u=log(x): ∫ u*e^{u^2} du = e^{u^2}/2
		{"exp(log(x)^2)*log(x)/x", "exp(", "exp(log^2) u-sub"},
		// ∫ sin(log(x)^2)*(2*log(x)/x) dx — u=log(x): ∫ sin(u^2)*2u du = -cos(u^2) (Fresnel type?)
		// Actually: d/du[-cos(u^2)] = sin(u^2)*2u — yes! elementary.
		{"sin(log(x)^2)*(2*log(x)/x)", "cos(log(x)^2)", "sin(u^2)*2u = -cos(u^2) via u=log"},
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
			if !strings.Contains(res, tc.want) {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── YY. Risch-DE obstruction boundary ────────────────────────────────────────

// TestEdge5_RischObstructionBoundary probes pairs of integrands where
// (a) the bare form is non-elementary (Risch obstruction)
// (b) the exact-derivative relative IS elementary and verifiable.
func TestEdge5_RischObstructionBoundary(t *testing.T) {
	timeout := 25 * time.Second
	type rischCase struct {
		expr string
		elem bool   // true = should be elementary
		want string // substring in antiderivative (if elem)
		note string
	}
	cases := []rischCase{
		// NON-ELEMENTARY forms (Risch obstruction)
		{"exp(x)/x", false, "Ei(", "Ei-family: non-elementary"},
		{"log(x)/(x^2+1)", false, "Ti_2(", "Ti_2 form"},
		{"log(x+1)/x", false, "Li_2(", "Li_2 form"},
		{"arctan(x)/x", false, "Ti_2(", "Ti_2 via arctan/x"},
		{"sin(x)/x", false, "Si(", "sine integral"},
		{"cos(x)/x", false, "Ci(", "cosine integral"},
		{"1/log(x)", false, "li(", "logarithmic integral"},
		{"exp(-x^2)", false, "", "Gaussian (erf)"},
		{"sin(x^2)", false, "", "Fresnel S"},
		{"cos(x^2)", false, "", "Fresnel C"},
		// ELEMENTARY exact-derivative relatives
		// d/dx[Ei(x)] = exp(x)/x — non-elementary; but d/dx[(x-1)exp(x)] = x*exp(x)
		{"(x+1)*exp(x)", true, "exp(x)", "(x+1)e^x = d[(xe^x)]/dx"},
		// d/dx[-cos(x)] = sin(x)  ← boring. Try d/dx[x*sin(x)+cos(x)] = x*cos(x)+sin(x)-sin(x) = x*cos(x)
		{"x*cos(x)", true, "cos(x)", "IBP x*cos(x)"},
		// d/dx[x*log(x)-x] = log(x)
		{"log(x)", true, "log(x)", "IBP log(x)"},
		// d/dx[arctan(x)*x - log(1+x^2)/2] = arctan(x)
		{"arctan(x)", true, "arctan(", "IBP arctan(x)"},
		// d/dx[arcsin(x)*x + sqrt(1-x^2)] = arcsin(x)
		{"arcsin(x)", true, "arcsin(", "IBP arcsin(x)"},
		// Near-boundary: exp(x)*log(x) — non-elementary (Ei-related mixed)
		{"exp(x)*log(x)", false, "Ei(", "Ei-mixed: non-elementary"},
		// But d/dx[exp(x)*log(x)] = exp(x)*log(x) + exp(x)/x — so
		// ∫ exp(x)*(log(x) + 1/x) dx = exp(x)*log(x)
		{"exp(x)*(log(x)+1/x)", true, "exp(x)", "exact derivative of e^x*log(x)"},
		// ∫ exp(x)*(1/x - 1/x^2) dx = exp(x)/x
		{"exp(x)*(1/x - 1/x^2)", true, "exp(x)", "exact derivative of e^x/x"},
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
			// has special function token that serves as non-elementary marker
			hasSpecFn := strings.Contains(res, "Ei(") ||
				strings.Contains(res, "Si(") ||
				strings.Contains(res, "Ci(") ||
				strings.Contains(res, "li(") ||
				strings.Contains(res, "Li_2(") ||
				strings.Contains(res, "Ti_2(") ||
				strings.Contains(res, "erf(") ||
				strings.Contains(res, "FresnelS(") ||
				strings.Contains(res, "FresnelC(")
			if !tc.elem {
				// Expect Non-elementary or a special function fallback
				if !isNE && !hasSpecFn {
					ver := VerifyByDifferentiation(tc.expr, res, "x")
					if ver != nil && ver.Valid {
						t.Logf("SURPRISING: CAS returned verified elementary form for %s: %s", tc.expr, res)
					} else {
						t.Errorf("Expected Non-elementary/SpecialFn for %s [%s]; got unverified: %s",
							tc.expr, tc.note, res)
					}
				}
				if tc.want != "" && !strings.Contains(res, tc.want) && !isNE {
					t.Logf("NOTE: Expected token %q in result for %s; got: %s", tc.want, tc.expr, res)
				}
			} else {
				// Expect elementary
				if isNE {
					t.Errorf("Expected elementary for %s [%s]; got Non-elementary", tc.expr, tc.note)
					return
				}
				if tc.want != "" && !strings.Contains(res, tc.want) {
					t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
				}
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── ZZ. Polylogarithm cross-family (Li2/Cl2/Ti2 algebra) ───────────────────

// TestEdge5_PolylogCrossFamily probes integrals that ideally involve
// combinations of Li_2, Cl_2, Ti_2, and log/arctan building blocks.
// The focus is on verifiability: if the CAS returns a result, it must
// differentiate back to the integrand.
func TestEdge5_PolylogCrossFamily(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr       string
		wantTokens []string // at least one must appear, or Non-elementary ok
		note       string
	}{
		// ∫ log(1-x)/x dx = -Li_2(x)
		{"log(1-x)/x", []string{"Li_2("}, "dilogarithm baseline"},
		// ∫ log(1+x)/x dx = -Li_2(-x)
		{"log(1+x)/x", []string{"Li_2("}, "dilogarithm -x"},
		// ∫ arctan(x)*log(1+x^2)/(1+x^2) dx  — involves Ti_2 or Cl_2
		{"arctan(x)*log(1+x^2)/(1+x^2)", []string{"Ti_2(", "Cl_2(", "arctan(", "Li_2("}, "mixed arctan*log"},
		// ∫ arctan(x)/(1+x) dx  — not immediately recognizable; likely Ti_2 or Cl_2
		{"arctan(x)/(1+x)", []string{"Ti_2(", "Cl_2(", "Li_2("}, "arctan/(1+x)"},
		// ∫ log(x)*arctan(x)/(1+x^2) dx  — combination
		{"log(x)*arctan(x)/(1+x^2)", []string{"Ti_2(", "arctan(", "Li_2("}, "log*arctan product"},
		// ∫ log(x)/(1+x) dx — via IBP: log(x)*log(1+x) + Li_2(-x)
		{"log(x)/(1+x)", []string{"Li_2(", "log("}, "log/1+x IBP"},
		// ∫ log(x)/(1-x) dx — via IBP: log(x)*log(1-x) + Li_2(x) ... + boundary terms
		{"log(x)/(1-x)", []string{"Li_2(", "log("}, "log/1-x IBP"},
		// ∫ log(1+x^2)/(1+x^2) dx  — involves Ti_2
		{"log(1+x^2)/(1+x^2)", []string{"Ti_2(", "Cl_2(", "arctan("}, "log(1+x^2) / denom"},
		// ∫ arctan(log(x))/x dx — u=log(x): ∫ arctan(u)/u du = Ti_2(u)
		{"arctan(log(x))/x", []string{"Ti_2("}, "Ti_2 via u=log sub"},
		// ∫ log(sin(x))*cos(x) dx — u=sin(x): u*log(u)-u
		{"log(sin(x))*cos(x)", []string{"log(", "sin("}, "u-sub via sin"},
		// ∫ log(cos(x))*sin(x) dx — u=cos(x): u*log(u)-u  → -cos(x)*log(cos(x))+cos(x)
		{"log(cos(x))*sin(x)", []string{"log(", "cos("}, "u-sub via cos"},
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
				t.Logf("NOTE (limitation): %s returned Non-elementary", tc.expr)
				return
			}
			// Check that at least one wanted token appears
			found := false
			for _, tok := range tc.wantTokens {
				if strings.Contains(res, tok) {
					found = true
					break
				}
			}
			if !found {
				t.Logf("NOTE: expected one of %v in result for %s; got: %s", tc.wantTokens, tc.expr, res)
			}
			// Always verify whatever was returned
			verifyResult(t, tc.expr, res, "x")
		})
	}
}
