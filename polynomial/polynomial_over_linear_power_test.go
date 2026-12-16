package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// TestPolynomialOverLinearPower is the regression for the RUBI 1.1.1 parametric family
// (c+d*x)^m/(a+b*x)^n: the exact core's partial-fraction combine step swells super-exponentially
// on this shape (bead y1od's cross-variable GCD gap leaves RationalFunc coefficients unreduced),
// measuring ~108s for ^7/^7 and exceeding 2 HOURS for ^10/^10. tryIntegratePolynomialOverLinearPower
// routes around the combine step entirely via a substitution x=(w-α)/β that reads N's own Taylor
// coefficients directly, so every case here should finish in well under a second — the 60s
// watchdog is a generous no-hang bound, not a speed target.
func TestPolynomialOverLinearPower(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		params    []string
	}{
		{"binomial7over7", "(c+d*x)^7/(a+b*x)^7", []string{"a", "b", "c", "d"}},
		{"binomial10over10", "(c+d*x)^10/(a+b*x)^10", []string{"a", "b", "c", "d"}},
		{"binomial10over8", "(c+d*x)^10/(a+b*x)^8", []string{"a", "b", "c", "d"}},
		{"binomial3over9", "(c+d*x)^3/(a+b*x)^9", []string{"a", "b", "c", "d"}},
		{"generalPolynomialNumerator", "(e+f*x^2+x^5)/(a+b*x)^4", []string{"a", "b", "e", "f"}},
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
				if ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x"); applicable && ver != nil && !ver.Valid {
					t.Fatalf("%s: result failed parameter-instantiation verification: %q", tc.integrand, res)
				}
				t.Logf("%s => %s", tc.integrand, res)
			case <-time.After(parallelLoadTimeout(60 * time.Second)):
				t.Fatalf("%s: did not terminate within 60s (was: ~108s for ^7/^7, >2h for ^10/^10 pre-handler)", tc.integrand)
			}
		})
	}
}

// TestPolynomialOverLinearPower_DegenerateConstantDenominator verifies (c+d*x)^5 — a bare
// polynomial with no x-dependent denominator at all — still integrates via the existing routes;
// tryIntegratePolynomialOverLinearPower must decline (den degree 0) rather than misfire.
func TestPolynomialOverLinearPower_DegenerateConstantDenominator(t *testing.T) {
	integrand := "(c+d*x)^5"
	done := make(chan string, 1)
	go func() {
		r, _ := IntegrateStringWithParams(integrand, "x", []string{"c", "d"})
		done <- r
	}()
	select {
	case res := <-done:
		res = strings.TrimSpace(res)
		if res == "" {
			t.Fatalf("%s: expected a non-empty result", integrand)
		}
		if IsNoElementaryAnswerOutput(res) {
			t.Fatalf("%s: shipped Non-elementary: %q", integrand, res)
		}
		if ver, applicable := verifyByParameterInstantiation(integrand, res, "x"); applicable && ver != nil && !ver.Valid {
			t.Fatalf("%s: result failed parameter-instantiation verification: %q", integrand, res)
		}
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatalf("%s: did not terminate within 60s", integrand)
	}
}

// TestPolynomialOverLinearPower_TwoDistinctLinearFactorsDeclines verifies that the handler
// correctly DECLINES when the denominator has two distinct linear factors (not a single linear
// power). The handler-level decline is asserted directly; the END-TO-END run of this shape used to
// be skipped here because the exact core's partial-fraction combine step hits the y1od
// cross-variable swell on this 6-parameter denominator (>300s observed). That gap is now covered
// by tryIntegrateMultiLinearPowerPartialFractions (Ferratica-lw2k), which routes around the
// combine step via truncated power-series partial fractions over the parameter field; see the
// end-to-end coverage (including this exact shape) in multi_linear_power_partial_fractions_test.go.
func TestPolynomialOverLinearPower_TwoDistinctLinearFactorsDeclines(t *testing.T) {
	parsed, errs := parser.Parse("(c+d*x)^7/((a+b*x)^3*(e+f*x)^2)")
	if len(errs) > 0 || parsed == nil {
		t.Fatal("parse failed")
	}
	if out, ok := tryIntegratePolynomialOverLinearPower(parsed, "x"); ok {
		t.Fatalf("handler must decline two distinct linear factors, got %q", out)
	}
}
