package polynomial

import (
	"os"
	"strings"
	"testing"
	"time"
)

// Regression for the 2026-07-17 RUBI Timofeev batch (Ferratica): eight audit
// integrands returned wrong "Non-elementary integral" verdicts. Root causes and fixes:
//
//   - ROUTING: the exact core's non-elementary verdict is only complete for pure
//     rational-trig / rational-function scope, yet several self-verifying last-resort
//     routes lived exclusively in the (often bypassed) heuristic cascade. The service
//     fallback chain now also consults: the trig odd-cofactor substitution, the general
//     sqrt-quadratic decomposition, the even-quotient radical pullback, and the odd/even
//     power reduction.
//   - tryIntegrateOddEvenPowerSubstitution: the classic x·F(x²) → (1/2)∫F(w)dw reduction
//     for radical-carrying even images (general form of the tw9y special case).
//   - sqrt-quadratic decomposition Step B: the h0 = 0 restriction is lifted — the
//     rational part is integrated by the in-package partial-fraction integrator (its
//     only recursion is on a pure rational remainder, so the path stays bounded).
//   - tryIntegrateEvenQuotientRadicalPullback: u^Q = (a+bx²)/x² with all exponents
//     integralized at Q = lcm; for an even integrand the x>0-branch primitive gets the
//     odd extension x/sqrt(x²) (RUBI's explicit x/sqrt(a+bx²) factor).
func TestTimofeevRadicalBatch(t *testing.T) {
	cases := []struct {
		integrand string
		// requireNumeric: the branch-safe numeric gate must confirm; disabled only where
		// the real sampler cannot reach the integrand's domain everywhere it samples
		// (log-of-negative artifacts) — those cases rely on the route's own verification.
		requireNumeric bool
	}{
		{"(4*x-sqrt(1-x^2))/(5+sqrt(1-x^2))", true},                       // additive-constant denominator (Step B)
		{"cos(3*x)/(-sqrt(-1+8*cos(x)^2)+sqrt(3*cos(x)^2-sin(x)^2))", true}, // two-radical conjugate (trig route)
		{"tan(x)*((1-3*sec(x)^2)^(1/3)*sin(x)^2+3*tan(x)^2)/(cos(x)^2*(1-3*sec(x)^2)^(5/6)*(1-sqrt(1-3*sec(x)^2)))", false},
		{"(1+2*cos(x)^9)^(5/6)*tan(x)", false},                            // ninth-power binomial sixth root
		{"cot(x)*(1+(1-8*tan(x)^2)^(1/3))/(cos(x)^2*(1-8*tan(x)^2)^(2/3))", true},
		// The quartic-root-sine-field case needs ~48s inside the odd-cofactor route's
		// fixed 90s production budget, so under 8-way shard load the route's HONEST
		// budget-decline can fire; the carrier corpus test pins this integrand via a
		// direct route call, and here it runs only without shard parallelism.
		{"(5*cos(x)^2-sqrt(-1+5*sin(x)^2))*tan(x)/((-1+5*sin(x)^2)^(1/4)*(2+sqrt(-1+5*sin(x)^2)))", true},
		{"((2+x^2)/x^2)^(7/9)/(2+x^2)^(3/2)", true},                       // even-quotient pullback (Q=18)
		{"x*(3-x^2)^(1/4)*sqrt(3-x^2)", true},                             // odd/even reduction control
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			if strings.Contains(tc.integrand, "(-1+5*sin(x)^2)^(1/4)") {
				if v := strings.TrimSpace(os.Getenv("POLY_SHARD_PARALLELISM")); v != "" && v != "1" {
					t.Skip("route needs ~48s of its fixed 90s budget; honest budget-decline fires under shard load")
				}
			}
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(tc.integrand, "x")
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			var got string
			select {
			case got = <-done:
			case <-time.After(parallelLoadTimeout(180 * time.Second)):
				t.Fatalf("IntegrateString(%q) did not terminate", tc.integrand)
			}
			if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" ||
				IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
			}
			if tc.requireNumeric && !verifyAntiderivativeNumeric(tc.integrand, got, "x", nil) {
				t.Fatalf("primitive for %q = %q failed the numeric derivative check", tc.integrand, got)
			}
		})
	}
}
