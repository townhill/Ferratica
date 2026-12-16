package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for ∫arcsin(−√x+√(1+x)) dx, which returned non-elementary. Two gaps were fixed:
//
//  1. tryIntegrateInverseTrigTimesRationalIBP — ∫w(u)·R(x)dx for w an inverse-trig/log and R a
//     proper-rational multiplier, by parts (∫w·R = w·∫R − ∫(∫R)·w'). The single-term field
//     integrator does not split a multiplier like (t^4−1)/(2t^3) and returns non-elementary.
//  2. tryIntegrateTwoLinearRadicalReciprocal — F(x,√(c·x+a),√(c·x+b)) via the reciprocal
//     substitution t=√(c·x+b)−√(c·x+a), which rationalizes both radicals and x at once, e.g.
//     ∫arcsin(√(1+x)−√x)dx → ∫arcsin(t)·(t^4−1)/(2t^3)dt — then (1) finishes it.
//
// Each test asserts: no hang, an elementary primitive is returned, and d/dx(result) = integrand
// by a branch-safe numeric derivative check.

func assertElementaryNumeric(t *testing.T, integrand, variable string) {
	t.Helper()
	done := make(chan [2]string, 1)
	go func() {
		r, err := IntegrateString(integrand, variable)
		if err != nil {
			done <- [2]string{"ERR", err.Error()}
			return
		}
		done <- [2]string{"OK", r}
	}()
	var res [2]string
	select {
	case res = <-done:
	case <-time.After(parallelLoadTimeout(40 * time.Second)):
		t.Fatalf("%q: hung (>40s)", integrand)
	}
	if res[0] == "ERR" {
		t.Fatalf("%q: errored: %s", integrand, res[1])
	}
	if strings.TrimSpace(res[1]) == "" || IsNoElementaryAnswerOutput(res[1]) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, res[1])
	}
	if !verifyAntiderivativeNumeric(integrand, res[1], variable, nil) {
		t.Fatalf("%q: result failed numeric derivative check: %s", integrand, res[1])
	}
}

// TestInverseTrigNestedRadical_ReportedCase is the exact reported integral.
func TestInverseTrigNestedRadical_ReportedCase(t *testing.T) {
	assertElementaryNumeric(t, "arcsin(-sqrt(x)+sqrt(1+x))", "x")
}

// TestInverseTrigNestedRadical_TwoLinearRadicalFamily covers the reciprocal-substitution family.
func TestInverseTrigNestedRadical_TwoLinearRadicalFamily(t *testing.T) {
	for _, c := range []string{
		"arcsin(-sqrt(x)+sqrt(1+x))",
		"arcsin(sqrt(1+x)-sqrt(x))",
		"arcsin(sqrt(x+2)-sqrt(x))",
	} {
		c := c
		t.Run(c, func(t *testing.T) { assertElementaryNumeric(t, c, "x") })
	}
}

// TestInverseTrigTimesRationalIBP covers w(t)·R(t) with a proper-rational multiplier whose
// antiderivative is rational (so the by-parts remainder is algebraic): the rationalized form of
// the reported integral and an arctan analogue.
func TestInverseTrigTimesRationalIBP(t *testing.T) {
	for _, c := range []string{
		"arcsin(t)*(t^4-1)/(2*t^3)",
		"arctan(t)*(t^2+1)/t^2",
		"arcsin(t)*(t^4-1)/t^3",
	} {
		c := c
		t.Run(c, func(t *testing.T) { assertElementaryNumeric(t, c, "t") })
	}
}

// TestInverseTrigNestedRadical_DeclinesHardVariants confirms the degree guard makes the
// expensive polynomial-multiplier variants decline cleanly (no hang) rather than stall.
func TestInverseTrigNestedRadical_DeclinesHardVariants(t *testing.T) {
	for _, c := range []string{
		"x*arcsin(sqrt(1+x)-sqrt(x))",
		"x^2*arcsin(sqrt(1+x)-sqrt(x))",
	} {
		c := c
		t.Run(c, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateString(c, "x")
				done <- r
			}()
			select {
			case <-done: // any prompt return (result or non-elementary) is acceptable; must not hang
			case <-time.After(parallelLoadTimeout(40 * time.Second)):
				t.Fatalf("%q: hung (>40s) — degree guard should decline it quickly", c)
			}
		})
	}
}
