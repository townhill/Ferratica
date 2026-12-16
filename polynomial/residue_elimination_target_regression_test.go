package polynomial_test

import (
	"os"
	"strconv"
	"strings"
	"testing"
	"time"

	_ "ferratica/algebraic" // registers the algebraic integrator
	"ferratica/polynomial"
)

// Ferratica-5qyf. Trager's residue resultant used to eliminate against the FULL pole
// denominator, radicand factor included. For y^2 = x^4+1 with a linear pole factor that means
// deg_x 5 instead of 1, so deg R(z) = 10 instead of 2 and 11 interpolation nodes instead of 3.
// Over Q the extra nodes are cheap; over Q(sqrt d) the CRT coefficients reach ~370,000 bits and
// ratGCD inside normalizeDenseRational never finishes -- every "was hanging" case below produced
// no output at all (measured >100s each, ~500MB RSS) before reducedResidueEliminationTarget was
// made unconditional, and each now answers in single-digit seconds.
//
// The radicand factor provably contributes only a power of z to R(z); the preconditions for
// dropping it are unit-tested in algebraic.TestReducedResidueEliminationTargetFiresAndGuards.
//
// This is the measured case Ferratica-770u asked for before reinstating any interpolation
// change: specific integrands that currently fail, with rational siblings as controls.

// retLoadScaledBudget scales a wall-clock guard by the shard parallelism the mandatory gate
// exports, so oversubscribed cores cannot turn a bounded integration into a false failure. The
// internal-package helper parallelLoadTimeout is unreachable here: this file must live in
// polynomial_test to import the algebraic registration without an import cycle.
func retLoadScaledBudget(d time.Duration) time.Duration {
	p := 1
	if v := strings.TrimSpace(os.Getenv("POLY_SHARD_PARALLELISM")); v != "" {
		if n, err := strconv.Atoi(v); err == nil && n > 1 {
			p = n
		}
	}
	const maxScale = 8
	if p > maxScale {
		p = maxScale
	}
	return d * time.Duration(p)
}

// retIntegrateWithBudget fails the test on error or on non-termination within d.
func retIntegrateWithBudget(t *testing.T, expr, variable string, d time.Duration) string {
	t.Helper()
	type result struct {
		out string
		err error
	}
	ch := make(chan result, 1)
	go func() {
		out, err := polynomial.IntegrateString(expr, variable)
		ch <- result{out, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateString(%q) returned error: %v", expr, r.err)
		}
		return r.out
	case <-time.After(d):
		t.Fatalf("IntegrateString(%q) did not terminate within %s", expr, d)
		return ""
	}
}

func TestReducedEliminationTargetUnblocksAlgebraicConstantPoles(t *testing.T) {
	cases := []struct {
		name    string
		expr    string
		wasHang bool
	}{
		// Algebraic constant in the pole factor: the hanging family.
		{"sqrt3 pole", "x/((x+sqrt(3))*sqrt(1+x^4))", true},
		{"negated sqrt3 pole", "x/((x-sqrt(3))*sqrt(1+x^4))", true},
		{"sqrt2 pole", "x/((x+sqrt(2))*sqrt(1+x^4))", true},
		{"sqrt3 pole, constant numerator", "1/((x+sqrt(3))*sqrt(1+x^4))", true},
		// Rational controls: same curve, same shape, already fast. These guard against the
		// reduction changing the Q path, which is where the whole existing suite lives.
		{"rational pole control", "x/((x+1)*sqrt(1+x^4))", false},
		{"rational pole control 2", "x/((x+2)*sqrt(1+x^4))", false},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			got := retIntegrateWithBudget(t, tc.expr, "x", retLoadScaledBudget(60*time.Second))
			// The mathematics here is genuinely non-elementary (the residue divisor of
			// x dx/((x-r)*sqrt(x^4+1)) is non-torsion in Jac(y^2 = x^4+1)), so the assertion is
			// termination with a decided answer -- not a primitive.
			if strings.TrimSpace(got) == "" {
				t.Fatalf("%s: empty result", tc.expr)
			}
			// Internal field generators must not leak into user-visible output.
			for _, leak := range []string{"c1", "y1", "y2"} {
				if strings.Contains(got, leak) {
					t.Fatalf("%s: output leaked internal generator %q: %s", tc.expr, leak, got)
				}
			}
		})
	}
}

// TestReducedEliminationTargetKeepsRationalClosedForms pins the results the reduction must not
// perturb: three integrands on y^2 = x^4+1 whose closed forms were verified by numerical
// differentiation at complex points. A reduction bug that dropped a factor carrying real residues
// would show up here as a lost logarithm or a false non-elementary verdict.
func TestReducedEliminationTargetKeepsRationalClosedForms(t *testing.T) {
	cases := []struct {
		name string
		expr string
		want []string // substrings the primitive must still contain
	}{
		{"bare quartic radical", "x/sqrt(1+x^4)", []string{"log("}},
		{"genus-1 torsion log part", "(x^2+1)/((x^2-1)*sqrt(x^4+1))", []string{"log(", "sqrt(2)"}},
		{"algebraic constant, genus 0 after u=x^2", "x/((x^2+sqrt(3))*sqrt(1+x^4))", []string{"log(", "sqrt(3)"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			got := retIntegrateWithBudget(t, tc.expr, "x", retLoadScaledBudget(60*time.Second))
			if polynomial.IsNoElementaryAnswerOutput(got) {
				t.Fatalf("%s: regressed to a non-elementary verdict: %s", tc.expr, got)
			}
			for _, want := range tc.want {
				if !strings.Contains(got, want) {
					t.Fatalf("%s: primitive lost %q: %s", tc.expr, want, got)
				}
			}
		})
	}
}
