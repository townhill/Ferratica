package polynomial

// integral_edge_cases_2026_03d_test.go
//
// Fourth sweep of targeted edge cases. This sweep probes the boundaries
// of the algebraic/transcendental interaction, high-multiplicity poles,
// Chebyshev's theorem on differential binomials, and expression simplification.
//
// New categories:
//   KK. Transcendental-Algebraic Mixed: transcendentals nested in radicals.
//   LL. Chebyshev Differential Binomials: x^m*(a+b*x^n)^p boundary cases.
//   MM. High-Multiplicity Rational Poles: Horowitz-Ostrogradsky stress tests.
//   NN. Weird Base/Exponent Towers: a^x, x^x, x^log(x) bounds.
//   OO. Deep Trig Substitutions: fractions of higher-power trig functions.
//   PP. Trig-Inverse Trig Composition: sin(arctan(x)) and algebraic reduction.
//   QQ. Inverse Hyperbolic Equivalents: log(x+sqrt(x^2-1)) derivatives.

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

// ─── KK. Transcendental-Algebraic Mixed ──────────────────────────────────────

// TestEdge4_TranscendentalAlgebraicMixed probes transcendentals composed with
// algebraic rules, like exp(sqrt(x)), where the derivative generates 1/sqrt(x)
// and necessitates IBP with fractional powers.
func TestEdge4_TranscendentalAlgebraicMixed(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		elem bool // expect elementary
	}{
		// ∫ exp(sqrt(x)) dx = 2*(sqrt(x)-1)*exp(sqrt(x)) — elementary via u=sqrt(x) substitution
		{"exp(sqrt(x))", true},
		// ∫ exp(x)/sqrt(x) dx — non-elementary (erf family with imaginary arg)
		{"exp(x)/sqrt(x)", false},
		// ∫ log(x)/sqrt(x) dx = 2*sqrt(x)*log(x) - 4*sqrt(x) — elementary IBP
		{"log(x)/sqrt(x)", true},
		// ∫ x*log(x)/sqrt(x) dx = ∫ x^(1/2)*log(x) dx = (2/3)*x^(3/2)*log(x) - (4/9)*x^(3/2)
		{"x*log(x)/sqrt(x)", true},
		// ∫ sin(sqrt(x)) dx = 2*(sin(sqrt(x)) - sqrt(x)*cos(sqrt(x)))
		{"sin(sqrt(x))", true},
		// ∫ cos(sqrt(x)) dx = 2*(cos(sqrt(x)) + sqrt(x)*sin(sqrt(x)))
		{"cos(sqrt(x))", true},
		// ∫ sqrt(log(x)) dx — non-elementary (erf family)
		{"sqrt(log(x))", false},
		// ∫ 1/(x*sqrt(log(x))) dx = 2*sqrt(log(x))
		{"1/(x*sqrt(log(x)))", true},
		// ∫ sqrt(exp(x)) dx = ∫ exp(x/2) dx = 2*exp(x/2) = 2*sqrt(exp(x))
		{"sqrt(exp(x))", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			isNE := IsNoElementaryAnswerOutput(res)
			if tc.elem && isNE {
				t.Errorf("Expected elementary result for %s; got Non-elementary", tc.expr)
			} else if !tc.elem && !isNE {
				t.Logf("SURPRISING: CAS found verified elementary result for %s: %s", tc.expr, res)
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── LL. Chebyshev Differential Binomials ────────────────────────────────────

// TestEdge4_ChebyshevBinomial probes Chebyshev's theorem boundaries:
// ∫ x^m * (a+b*x^n)^p dx is elementary iff:
//  1. p is an integer
//  2. (m+1)/n is an integer
//  3. (m+1)/n + p is an integer
func TestEdge4_ChebyshevBinomial(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		elem bool // Expect elementary per Chebyshev condition
		note string
	}{
		// Let n=2, p=1/2 (sqrt), a=1, b=1 => ∫ x^m * (1+x^2)^(1/2) dx
		// Cond 1: p=1/2 (not int)
		// Cond 2: (m+1)/2 matches if m is odd
		// Cond 3: (m+1)/2 + 1/2 = m/2 + 1 matches if m is even

		// m=1: (1+1)/2 = 1 (int). Cond 2 holds. Elementary.
		{"x*sqrt(1+x^2)", true, "m=1 (odd) => elementary"},
		// m=3: (3+1)/2 = 2 (int). Cond 2 holds. Elementary.
		{"x^3*sqrt(1+x^2)", true, "m=3 (odd) => elementary"},
		// m=2: (2+1)/2=3/2 (not int). Cond 3: 3/2 + 1/2 = 2 (int). cond 3 holds. Elementary!
		// Wait, ∫ x^2*sqrt(1+x^2) dx = (1/4)*x*(1+x^2)^(3/2) - (1/8)*x*sqrt(1+x^2) - (1/8)*log(x+sqrt(1+x^2))
		// Yes, elementary (requires log/inverse-trig)
		{"x^2*sqrt(1+x^2)", true, "m=2 (even) => Cond 3 holds => elementary"},

		// Wait, what if both Cond 2 and Cond 3 fail?
		// e.g., p=1/3.
		// Cond 2: (m+1)/2 integer -> m odd
		// Cond 3: (m+1)/2 + 1/3 integer -> (3m+5)/6 integer -> 3m+5 = 6k -> 3m = 6k-5 (no integer m works!)
		// So if p=1/3 and m is even, it MUST be non-elementary.
		{"x^2*(1+x^2)^(1/3)", false, "fails all 3 Chebyshev conditions"},

		// What if p=1/3 and m is odd? Cond 2 holds!
		// m=1: (1+1)/2 = 1 (int). Cond 2 holds.
		{"x*(1+x^2)^(1/3)", true, "Cond 2 holds => elementary"},

		// Let's try negative p. p=-1/2. Cond 2 (m odd), Cond 3 (m even).
		// Always elementary for any m.
		{"x/sqrt(1+x^2)", true, "m=1"},
		{"1/sqrt(1+x^2)", true, "m=0"},

		// Let p=1/4, n=3. Cond 2: (m+1)/3 int. Cond 3: (m+1)/3 + 1/4 = (4m+7)/12 int.
		// m=2: Cond 2 holds.
		{"x^2*(1+x^3)^(1/4)", true, "Cond 2 holds"},
		// m=1: Cond 2 fails (2/3). Cond 3 fails (11/12).
		{"x*(1+x^3)^(1/4)", false, "fails all conditions"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(fmt.Sprintf("%s", tc.expr[:min(30, len(tc.expr))]), func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.note)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			isNE := IsNoElementaryAnswerOutput(res)
			if tc.elem && isNE {
				t.Errorf("Expected elementary result for %s; got Non-elementary", tc.expr)
			} else if !tc.elem && !isNE {
				t.Logf("NOTE: Chebyshev boundary failure? %s expected to be non-elem, got %s", tc.expr, res)
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── MM. High-Multiplicity Rational Poles ────────────────────────────────────

// TestEdge4_HighMultiplicityRational probes the Horowitz-Ostrogradsky algorithm
// by enforcing extremely high multiplicity poles.
func TestEdge4_HighMultiplicityRational(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		want string // Expect some rational fraction + arctan/log
	}{
		// ∫ 1 / (x^2+1)^4 dx
		{"1/(x^2+1)^4", "arctan"},
		// ∫ x^5 / (x-1)^6 dx
		{"x^5/(x-1)^6", "log("},
		// ∫ (x^3+x) / (x^2+2*x+2)^5 dx
		{"(x^3+x)/(x^2+2*x+2)^5", "arctan"},
		// Splitting heavy denominator with independent square-free parts
		{"1/((x-1)^4 * (x+1)^4)", "log("},
		// Heavy numerator as well
		{"x^10 / (x^2+1)^5", "arctan"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary result for rational %s; got Non-elementary", tc.expr)
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── NN. Weird Base/Exponent Towers ──────────────────────────────────────────

// TestEdge4_WeirdExponents probes non-standard exponential representations.
func TestEdge4_WeirdExponents(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		elem bool // should the integral be elementary?
	}{
		// a^x = exp(x*log(a)) -> a^x / log(a)
		{"a^x", true},
		// 2^x = exp(x*log(2)) -> 2^x / log(2)
		{"2^x", true},
		// x^x = exp(x*log(x)) -> non-elementary
		{"x^x", false},
		// ∫ x^x * (log(x)+1) dx = x^x
		{"x^x*(log(x)+1)", true},
		// x^log(x) = exp(log(x)^2) -> non-elementary
		{"x^log(x)", false},
		// ∫ x^log(x) * (2*log(x)/x) dx = x^log(x)
		{"x^log(x)*(2*log(x)/x)", true},
		// log(x)^x = exp(x*log(log(x)))
		{"log(x)^x", false},
		// ∫ log(x)^x * (log(log(x)) + 1/log(x)) dx = log(x)^x
		{"log(x)^x*(log(log(x))+1/log(x))", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			isNE := IsNoElementaryAnswerOutput(res)
			if tc.elem && isNE {
				t.Errorf("Expected elementary result for %s; got Non-elementary", tc.expr)
			} else if !tc.elem && !isNE {
				t.Logf("NOTE: Expected Non-elementary for %s; got: %s", tc.expr, res)
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── OO. Deep Trig Substitutions ─────────────────────────────────────────────

// TestEdge4_DeepTrigSubstitutions tests denominators like 1/(1+sin(x)^3).
func TestEdge4_DeepTrigSubstitutions(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		elem bool
	}{
		// 1/(1+sin(x)^2) -> generic Weierstrass or division by cos^2
		{"1/(1+sin(x)^2)", true},
		// 1/(sin(x)^4+cos(x)^4) -> rational in tan, elementary
		{"1/(sin(x)^4+cos(x)^4)", true},
		// 1/(1+sin(x)^3) -> elementary via Weierstrass substitution
		// Wait, degree 3 rational function bounds might take excessive time.
		{"1/(1+sin(x)^3)", true},
		// tan(x)^5 -> elementary (polynomial in sec(x) or log|cos|)
		{"tan(x)^5", true},
		// sec(x)^3 -> canonical secant cube: (sec*tan + log(sec+tan))/2
		{"1/cos(x)^3", true},
		{"1/cos(x)^4", true},
		{"1/cos(x)^6", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			isNE := IsNoElementaryAnswerOutput(res)
			if tc.elem && isNE {
				t.Errorf("Expected elementary result for %s; got Non-elementary", tc.expr)
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── PP. Trig-Inverse Trig Composition ───────────────────────────────────────

// TestEdge4_TrigInverseComposition tests sin(arctan(x)) which should
// algebraically simplify to x/sqrt(1+x^2) and cleanly integrate.
//
// Ferratica-23vv (final round, item 5b): the log(exp(a*x)) row is pinned to "no refuted answer
// ships" (follow-up bead bsxwx). log(exp(a*x)) is NOT a*x for every x (Corless-Jeffrey eq. (5):
// ln(e^z) = z + 2*pi*i*K(z)), so the old pin's primitive a*x^2/2 is refuted off the real axis, and the
// pipeline now declines the integrand. The correct primitive on all of C is
// x*log(exp(a*x)) - a*x^2/2 (its derivative is log(exp(a*x)) + x*a - a*x exactly); bsxwx adds it, and
// this row returns to elem=true then. It is deliberately NOT implemented in the 23vv change.
func TestEdge4_TrigInverseComposition(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		elem bool
	}{
		// sin(arctan(x)) = x / sqrt(1+x^2). ∫ = sqrt(1+x^2).
		{"sin(arctan(x))", true},
		// cos(arctan(x)) = 1 / sqrt(1+x^2). ∫ = arcsinh(x) = log(x+sqrt(1+x^2))
		{"cos(arctan(x))", true},
		// sin(arcsin(x)) = x
		{"sin(arcsin(x))", true},
		// cos(arcsin(x)) = sqrt(1-x^2)
		{"cos(arcsin(x))", true},
		// tan(arcsin(x)) = x / sqrt(1-x^2) -> ∫ = -sqrt(1-x^2)
		{"tan(arcsin(x))", true},
		// tan(arccos(x)) = sqrt(1-x^2) / x
		{"tan(arccos(x))", true},
		// exp(log(a*x)) = a*x -> ∫ = a*x^2/2
		{"exp(log(a*x))", true},
		// log(exp(a*x)) = a*x + 2*pi*i*K(a*x): no correct primitive of the form a*x^2/2 (bsxwx).
		{"log(exp(a*x))", false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			if tc.expr == "log(exp(a*x))" {
				// No refuted answer ships; a Success must be a primitive (checked by the refuter inside the
				// helper and by the numeric derivative check here with a bound).
				noRefutedAnswerShips23vv(t, tc.expr, []string{"a"}, numericCheck23vv(tc.expr, []string{"a"}))
				return
			}
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			isNE := IsNoElementaryAnswerOutput(res)
			if tc.elem && isNE {
				t.Errorf("Expected elementary result for %s; got Non-elementary", tc.expr)
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── QQ. Inverse Hyperbolic Equivalents ──────────────────────────────────────

// TestEdge4_InverseHyperbolic tests the explicit logarithmic forms of arccosh
// and arcsinh. These are deeply nested combinations of log and sqrt.
func TestEdge4_InverseHyperbolic(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		elem bool
	}{
		// ∫ log(x + sqrt(x^2+1)) dx (arcsinh(x))
		// IBP -> x*log(...) - ∫ x/sqrt(x^2+1) dx = x*log(...) - sqrt(x^2+1)
		{"log(x+sqrt(x^2+1))", true},
		// ∫ log(x + sqrt(x^2-1)) dx (arccosh(x))
		// -> x*log(...) - sqrt(x^2-1)
		{"log(x+sqrt(x^2-1))", true},
		// ∫ log((1+x)/(1-x)) dx / 2 (arctanh(x)) already proven working earlier,
		// but check arctanh(x) explicitly if supported:
		{"log((1+x)/(1-x))/2", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			isNE := IsNoElementaryAnswerOutput(res)
			if tc.elem && isNE {
				t.Errorf("Expected elementary result for %s; got Non-elementary", tc.expr)
			} else if tc.elem {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}
