package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// TestMultiLinearPowerPartialFractions is the regression for the RUBI run-12 wall at
// 1/((a+b*x)^3*(c+d*x)^3): the exact core's partial-fraction combine step swells
// super-exponentially on this parametric family (bead y1od's cross-variable GCD gap). Every pole
// here is RATIONAL over the parameter field, so tryIntegrateMultiLinearPowerPartialFractions
// resolves the whole family via truncated power-series partial fractions over that field — no
// multivariate GCD anywhere — and proves the decomposition as an exact PolyOverField identity
// before shipping (see the handler's CORRECTNESS CERTIFICATE comment).
//
// Verification in the assertions below is layered by result size: for compact results (< 1500
// chars) verifyByParameterInstantiation is fast and must be Valid when applicable; for the
// multi-kilobyte improper results the instantiated VerifyByDifferentiation spins recombining the
// derivative of the giant sum, so those rely on the handler's internal exact identity proof plus
// a branch-safe numeric spot-check via verifyAntiderivativeNumeric (decisive for pure rational
// functions).
func TestMultiLinearPowerPartialFractions(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		params    []string
		watchdog  time.Duration
	}{
		{"cubedTimesCubed", "1/((a+b*x)^3*(c+d*x)^3)", []string{"a", "b", "c", "d"}, parallelLoadTimeout(60 * time.Second)}, // RUBI run 12 wall; MUST pass
		{"twoSimplePoles", "1/((a+b*x)*(c+d*x))", []string{"a", "b", "c", "d"}, parallelLoadTimeout(60 * time.Second)},
		{"squaredTimesCubed", "1/((a+b*x)^2*(c+d*x)^3)", []string{"a", "b", "c", "d"}, parallelLoadTimeout(60 * time.Second)},
		{"xSquaredOverSquaredSquared", "x^2/((a+b*x)^2*(c+d*x)^2)", []string{"a", "b", "c", "d"}, parallelLoadTimeout(60 * time.Second)},
		{"improperNumeratorThreeFactors", "(c+d*x)^7/((a+b*x)^3*(e+f*x)^2)", []string{"a", "b", "c", "d", "e", "f"}, parallelLoadTimeout(120 * time.Second)},
		{"proportionalFactorsFoldToSinglePower", "1/((a+b*x)^3*(2*a+2*b*x)^2)", []string{"a", "b"}, parallelLoadTimeout(60 * time.Second)},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "x", tc.params)
				done <- r
			}()
			select {
			case res := <-done:
				res = strings.TrimSpace(res)
				if res == "" {
					t.Fatalf("%s: expected a non-empty result", tc.integrand)
				}
				if IsNoElementaryAnswerOutput(res) {
					t.Fatalf("%s: shipped Non-elementary for an elementary parametric family: %q", tc.integrand, res)
				}
				if len(res) < 1500 {
					// Compact result: exact parameter instantiation is fast here and must be
					// Valid whenever it is applicable to a pure rational identity.
					ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x")
					if applicable && (ver == nil || !ver.Valid) {
						t.Fatalf("%s: result failed parameter-instantiation verification: %q", tc.integrand, res)
					}
				} else {
					// Multi-kilobyte result: the instantiated differentiation check spins on the
					// giant sum; the handler already proved the exact partial-fraction identity, so
					// spot-check numerically instead (branch-safe; decisive for rational functions).
					if !verifyAntiderivativeNumeric(tc.integrand, res, "x", tc.params) {
						t.Fatalf("%s: result failed branch-safe numeric spot-check (len=%d): %q", tc.integrand, len(res), res)
					}
				}
				t.Logf("%s => (len=%d) %s", tc.integrand, len(res), res)
			case <-time.After(tc.watchdog):
				t.Fatalf("%s: did not terminate within %v", tc.integrand, tc.watchdog)
			}
		})
	}
}

// TestMultiLinearPowerPartialFractions_QuadraticFactorDeclines verifies that the handler declines
// a denominator with a non-affine (quadratic) second factor — tryIntegrateMultiLinearPowerPartialFractions
// requires every x-dependent factor to be affine — and that the overall pipeline still terminates
// (via other routes) without shipping an unverified claim. The exact core may take a while on this
// shape, hence the generous 120s watchdog.
func TestMultiLinearPowerPartialFractions_QuadraticFactorDeclines(t *testing.T) {
	integrand := "1/((a+b*x)*(c+d*x^2))"
	params := []string{"a", "b", "c", "d"}

	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	if out, ok := tryIntegrateMultiLinearPowerPartialFractions(parsed, "x"); ok {
		t.Fatalf("handler must decline a non-affine second factor, got %q", out)
	}

	done := make(chan string, 1)
	go func() {
		r, _ := IntegrateStringWithParams(integrand, "x", params)
		done <- r
	}()
	select {
	case res := <-done:
		res = strings.TrimSpace(res)
		if res == "" {
			t.Fatalf("%s: expected a non-empty result", integrand)
		}
		if ver, applicable := verifyByParameterInstantiation(integrand, res, "x"); applicable && ver != nil && !ver.Valid {
			t.Fatalf("%s: shipped an unverified/incorrect result: %q", integrand, res)
		}
	case <-time.After(parallelLoadTimeout(120 * time.Second)):
		t.Fatalf("%s: did not terminate within 120s", integrand)
	}
}
