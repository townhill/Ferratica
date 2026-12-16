package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for the RUBI 1.1.1 parametric hang: 1/(x*(a+b*x)^7) integrates in seconds but the
// secondary symbolic verification spun ~1h in multivariate GCD over Q(a,b,x). High-power
// parametric shapes are now verified by exact parameter instantiation.
func TestParametricHighPowerVerificationFast(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"1/(x*(a+b*x)^7)", []string{"a", "b"}},
		{"1/(x^2*(a+b*x)^6)", []string{"a", "b"}},
		{"x^2/(a+b*x)^8", []string{"a", "b"}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "x", tc.params)
				done <- r
			}()
			select {
			case r := <-done:
				if strings.TrimSpace(r) == "" {
					t.Fatalf("%s: expected a result", tc.integrand)
				}
			case <-time.After(parallelLoadTimeout(90 * time.Second)):
				t.Fatalf("%s: did not terminate within 90s (parametric verification hang)", tc.integrand)
			}
		})
	}
}

// Regression for RUBI run 4: integration of 1/(x*(a+b*x)^7) became fast, but the equivalence
// harness (rubiVerifiesIfCheap) still ran the full symbolic verification over Q(a,b,x) on the
// 267-char partial-fraction result (~54min). Parametric high-power shapes now verify by exact
// parameter instantiation inside the equivalence check too.
func TestRubiEquivalenceParametricHighPowerFast(t *testing.T) {
	integrand := "1/(x*(a+b*x)^7)"
	expected := "1/6/(a*(a+b*x)^6)+1/5/(a^2*(a+b*x)^5)+1/4/(a^3*(a+b*x)^4)+1/3/(a^4*(a+b*x)^3)+1/2/(a^5*(a+b*x)^2)+1/(a^6*(a+b*x))+log(x)/a^7-log(a+b*x)/a^7"
	done := make(chan bool, 1)
	go func() {
		result, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b"})
		if err != nil || strings.TrimSpace(result) == "" {
			done <- false
			return
		}
		done <- RubiResultEquivalent(integrand, "x", result, expected)
	}()
	select {
	case ok := <-done:
		if !ok {
			t.Fatalf("expected the computed antiderivative of %s to be certified equivalent to the RUBI reference", integrand)
		}
	case <-time.After(parallelLoadTimeout(120 * time.Second)):
		t.Fatalf("%s: equivalence check did not terminate within 120s (parametric verification hang)", integrand)
	}
}

// TestParametricFractionalPowerNoPanic is the regression for
// IntegrateStringWithParams("x^3*(a+b*x)^(1/3)", "x", []string{"a","b"})
// panicking with "ToPolyMV: non-polynomial coefficient encountered in
// variable \"x\" (coeff=-b^3*a / b^2)" out of the algebraic integral-basis
// descent (algebraic/integral_basis.go). The offending coefficient IS
// polynomial after exact cancellation (-b^3*a/b^2 = -a*b); it reached
// ToPolyMV unsimplified. ToPolyMVOK now retries via exact GCD cancellation
// before declining, and the integral-basis descent no longer panics on a
// genuinely non-polynomial coefficient either — it degrades to a typed
// error that surfaces as a conservative non-elementary remainder.
func TestParametricFractionalPowerNoPanic(t *testing.T) {
	cases := []string{
		"x^3*(a+b*x)^(1/3)",
		"x*(a+b*x)^(2/3)",
		"(a+b*x)^(1/3)/x",
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(integrand, "x", []string{"a", "b"})
				done <- r
			}()
			select {
			case res := <-done:
				res = strings.TrimSpace(res)
				if res != "" && !IsNoElementaryAnswerOutput(res) {
					if ver, applicable := verifyByParameterInstantiation(integrand, res, "x"); applicable && ver != nil && !ver.Valid {
						t.Fatalf("%s: shipped an answer failing instantiation verification: %q", integrand, res)
					}
				}
				t.Logf("%s => %s", integrand, res)
			case <-time.After(parallelLoadTimeout(120 * time.Second)):
				t.Fatalf("%s: did not terminate within 120s", integrand)
			}
		})
	}
}

// RUBI run 9 hang: (c+d*x)^7/(a+b*x)^7 (purely rational, 4 parameters) spun in the exact core's
// combineIntegrationResults — cross-variable GCD misses (bead y1od) leave RationalFunc
// coefficients unreduced, and sizes swelled multiplicatively until every PolyMV.Mul was
// astronomically dense (the ^7/^7 case measured ~108s unloaded, was >54min; ^10/^10 exceeded 2
// HOURS). tryIntegratePolynomialOverLinearPower now routes this entire parametric
// N(x)/(α+β·x)^n family around the combine step via a direct substitution before the exact core
// ever runs, so every case here is sub-second; the watchdog below is tightened accordingly (was
// 900s) and is still a generous no-hang bound, not a speed target. y1od's real cross-variable
// cancellation, when landed, would additionally speed up the general exact-core path this
// handler bypasses.
func TestParametricRationalHighPowerQuotientFast(t *testing.T) {
	cases := []string{
		"(c+d*x)^7/(a+b*x)^7",
		"(c+d*x)^7/(a+b*x)^6",
		"(c+d*x)^5/(a+b*x)^5",
		"(c+d*x)^10/(a+b*x)^10",
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d"})
				done <- r
			}()
			select {
			case res := <-done:
				if strings.TrimSpace(res) == "" {
					t.Fatalf("%s: expected a result", integrand)
				}
			case <-time.After(parallelLoadTimeout(120 * time.Second)):
				t.Fatalf("%s: did not terminate within 120s (was: >54min hang pre-budget, >2h for ^10/^10)", integrand)
			}
		})
	}
}
