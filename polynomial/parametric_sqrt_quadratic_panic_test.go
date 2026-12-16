package polynomial

import (
	"strings"
	"testing"
	"time"
)

// TestParametricSqrtQuadraticNoPanic is the regression for the IntegrateLogPart nil-pointer panic
// and subsequent hang family: integrating 1/(r*sqrt(-alpha^2-2*k*r+2*h*r^2)) dr over the parameter
// field Q(h,k,alpha) drove the generic algebraic integrator's residue-polynomial rational-root
// extraction into parameter-dependent algebraic log parts. The 1/r case is elementary by u=1/r,
// reducing it to the standard quadratic-radical primitive over the coefficient field.
func TestParametricSqrtQuadraticNoPanic(t *testing.T) {
	cases := []struct{ expr, variable string }{
		{"1/(r*sqrt(-alpha^2-2*k*r+2*h*r^2))", "r"},
		{"1/(r*sqrt(-alpha^2-epsilon^2-2*k*r+2*h*r^2))", "r"},
		{"1/(r*sqrt(2*h*r^2-2*k*r-alpha^2))", "r"},
		{"1/(r*sqrt(a*r^2+b*r+c))", "r"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				defer func() {
					if p := recover(); p != nil {
						done <- "PANIC"
					}
				}()
				got, err := IntegrateString(c.expr, c.variable, NoOpTracer{})
				if err != nil {
					done <- "ERR"
					return
				}
				done <- got
			}()
			select {
			case res := <-done:
				if res == "PANIC" {
					t.Fatalf("IntegrateString(%q, %q) panicked", c.expr, c.variable)
				}
				if res == "ERR" || strings.TrimSpace(res) == "" {
					t.Fatalf("IntegrateString(%q, %q) returned a hard error / empty instead of a clean verdict", c.expr, c.variable)
				}
				if IsNoElementaryAnswerOutput(res) || !strings.Contains(res, "log(") {
					t.Fatalf("IntegrateString(%q, %q) = %q, want elementary logarithmic primitive", c.expr, c.variable, res)
				}
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q, %q) hung", c.expr, c.variable)
			}
		})
	}

	// The no-1/r sibling is handled by the general symbolic Euler route over
	// Q(parameters, sqrt(leading coefficient)); it should solve, not merely decline.
	got, err := IntegrateString("1/sqrt(2*h*r^2-2*k*r-alpha^2)", "r", NoOpTracer{})
	if err != nil || strings.TrimSpace(got) == "" {
		t.Fatalf("no-1/r sibling returned hard error/empty result: got=%q err=%v", got, err)
	}
	if IsNoElementaryAnswerOutput(got) || !strings.Contains(got, "log(") {
		t.Fatalf("no-1/r sibling = %q, want elementary logarithmic primitive", got)
	}

	// The integrand is constant in x, so integrating w.r.t. x must still give integrand*x (unchanged).
	if got, _ := IntegrateString("1/(r*sqrt(-alpha^2-2*k*r+2*h*r^2))", "x", NoOpTracer{}); !strings.Contains(got, "*x") {
		t.Fatalf("expected integrand*x for the dx integral, got %q", got)
	}

	// Numeric sqrt-quadratic-with-1/r integrals must still integrate correctly.
	// The exact reciprocal substitution may render the primitive as log, arcsin,
	// arctan, or atanh depending on the chosen algebraic-constant presentation;
	// correctness is derivative equality, not a particular inverse-function name.
	for _, expr := range []string{
		"1/(r*sqrt(r^2+1))",
		"1/(r*sqrt(2*r^2-2*r-1))",
	} {
		got, err := IntegrateString(expr, "r", NoOpTracer{})
		if err != nil || IsNoElementaryAnswerOutput(got) || strings.TrimSpace(got) == "" {
			t.Fatalf("numeric control %q regressed: got %q, err=%v", expr, got, err)
		}
		verification := VerifyByDifferentiation(expr, got, "r")
		if verification == nil || !verification.Valid {
			t.Fatalf("numeric control %q returned unverified primitive %q: %#v", expr, got, verification)
		}
	}
}
