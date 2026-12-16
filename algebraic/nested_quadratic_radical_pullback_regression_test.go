package algebraic_test

// Nested quadratic radical towers: base change to u = sqrt(a*x^2 + sigma*s)
// (Ferratica-l8fi).
//
// THE INTEGRANDS. s = sqrt(c + d*x^4), u = sqrt(a*x^2 + sigma*s). The algebraic core builds the
// degree-4 tower correctly -- Q(x)(y1)(y2) with y1^2 = x^4+1 and y2^2 = x^2+y1 -- and then
// declines, so these were reported non-elementary.
//
// WHY A CHANGE OF VARIABLE IS THE RIGHT ANSWER. Eliminating s from u^2 = a*x^2 + sigma*s gives
// (u^2 - a*x^2)^2 = c + d*x^4, i.e. u^4 - 2a*x^2*u^2 + (a^2-d)*x^4 - c = 0. When d = a^2 the x^4
// term cancels and the relation is LINEAR in x^2:
//
//	x^2 = (u^4-c)/(2a*u^2),   s = sigma*(u^4+c)/(2u^2),   dx = (u^4+c)/(2a*u^3*x)*du
//
// so x is a square root of a rational function of u and the degree-4 tower is re-presented as
// K(u) with ONE quadratic extension, which the ordinary integrator already handles. d = a^2 is
// therefore not a filter fitted to these examples; it is exactly the condition under which the
// substitution rationalizes, and the tests below check both sides of it.
//
// THE BRANCH IS THE SUBTLE PART, and it is why the negative-x samples are not decoration. u is
// EVEN in x, so a primitive written in u alone is even and differentiates to an ODD function --
// while these integrands are even and their primitives must be odd. A naive back-substitution
// (u only) produces an answer that differentiates to the integrand for x > 0 and to MINUS it for
// x < 0. The sign lives in the radical the substitution introduces:
//
//	W := sqrt((u^4-c)/(2a)) = x*u   exactly,
//
// so the inverse map must send W to x*u. Every case below is therefore sampled at negative x as
// well as positive, and at complex points off the real axis.
//
// Verification is external: the printed answer is re-parsed by the gaqc complex-AD harness, which
// shares no code with the integrator, and differentiated by the chain rule.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// nestedRadicalSamples straddle x = 0 deliberately: the defect this route had to fix was a
// primitive that was correct only for x > 0.
var nestedRadicalSamples = []complex128{
	complex(0.7, 0.11), complex(1.3, -0.09), complex(2.1, 0.13),
	complex(-0.8, 0.15), complex(-1.7, -0.12),
	complex(0.5, 0), complex(-0.5, 0), complex(1.0, 0), complex(-1.0, 0),
}

func assertNestedRadicalPrimitive(t *testing.T, integrand string) string {
	t.Helper()
	rendered, err := polynomial.IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("%s: integration failed: %v", integrand, err)
	}
	if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
		t.Fatalf("%s: expected an elementary primitive, got %q", integrand, rendered)
	}
	t.Logf("%s\n  = %s", integrand, rendered)

	checked, negChecked := 0, 0
	for _, x := range nestedRadicalSamples {
		got, e1 := derivativeOfRendered(rendered, x)
		if e1 != nil {
			t.Fatalf("%s: differentiating printed answer at x=%v: %v\nrendered: %s",
				integrand, x, e1, rendered)
		}
		want, e2 := evalIntegrandComplex(integrand, x)
		if e2 != nil {
			t.Fatalf("%s: evaluating integrand at x=%v: %v", integrand, x, e2)
		}
		if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
			continue
		}
		// A removable 0/0 of the printed form lands on rounding noise. In u = sqrt(x^2+sqrt(1+x^4)) the
		// real pole x = -1 of 1/(1+x)^2 and the regular point x = 1 are the same u, so the terms that
		// carry it cancel at x = 1 only in the limit (the answer agrees with the integrand at 1 +- 0.001).
		// Such a sample says nothing; a wrong answer still fails at every other sample.
		if cmplx.Abs(got) > 1e9*(1+cmplx.Abs(want)) {
			continue
		}
		if d := cmplx.Abs(got - want); d > 1e-6*(1+cmplx.Abs(want)) {
			t.Fatalf("%s: PRINTED answer does not differentiate to the integrand\n"+
				"  x=%v\n  d/dx(printed) = %v\n  integrand     = %v\n  |difference|  = %.3e\n"+
				"  rendered: %s", integrand, x, got, want, d, rendered)
		}
		checked++
		if real(x) < 0 {
			negChecked++
		}
	}
	if checked < 6 {
		t.Fatalf("%s: only %d usable samples; need at least 6", integrand, checked)
	}
	// A primitive that is right only on x > 0 is the exact failure this route had to fix, so the
	// negative side must actually have been exercised.
	if negChecked < 2 {
		t.Fatalf("%s: only %d negative-x samples were usable; the branch is then untested",
			integrand, negChecked)
	}
	return rendered
}

// TestNestedQuadraticRadicalReportedFailures covers the Welz members the base change reaches.
func TestNestedQuadraticRadicalReportedFailures(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(x^2+sqrt(1+x^4))/sqrt(1+x^4)",
		"sqrt(-x^2+sqrt(1+x^4))/sqrt(1+x^4)",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertNestedRadicalPrimitive(t, integrand)
		})
	}
}

// TestNestedQuadraticRadicalFamilyVariations sweeps (a, c, sigma) rather than only the reported
// points, so the route cannot be satisfied by anything tuned to 1 + x^4. Every case here still
// satisfies d = a^2.
func TestNestedQuadraticRadicalFamilyVariations(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(x^2+sqrt(4+x^4))/sqrt(4+x^4)",       // c = 4
		"sqrt(-x^2+sqrt(4+x^4))/sqrt(4+x^4)",      // c = 4, negative-a companion
		"sqrt(x^2+sqrt(9+x^4))/sqrt(9+x^4)",       // c = 9
		"sqrt(2*x^2+sqrt(1+4*x^4))/sqrt(1+4*x^4)", // a = 2, d = 4
		"sqrt(3*x^2+sqrt(2+9*x^4))/sqrt(2+9*x^4)", // a = 3, d = 9, c = 2
	} {
		t.Run(integrand, func(t *testing.T) {
			assertNestedRadicalPrimitive(t, integrand)
		})
	}
}

// TestNestedQuadraticRadicalBoundary pins where the route must NOT apply, in both directions.
//
// d != a^2 is the boundary of the rationalization itself: the x^4 term no longer cancels, the
// relation stays quartic in x, x is not a square root of a rational function of u, and the change
// of variable buys nothing. Claiming these would mean claiming a substitution that is not one.
//
// The 1/(1+x)^k members are a different limit and are recorded here so the distinction is not
// lost: the base change applies to them perfectly well, but the transformed integrand keeps x
// itself rather than only 1/x, so it sits on w^2 = 2v^3 - 2v (v = u^2, w = x*u) -- an ELLIPTIC
// curve -- instead of descending to genus 0. Their primitives exist but need divisor principality
// on that curve (Ferratica-hoqq). Since Ferratica-kdpkl opened the sole-orbit
// divisor-sum rescue to degree-2 curves they are answered, in about a minute each, and the branch
// below checks the printed answer. A decline is still accepted here: the route is not theirs.
func TestNestedQuadraticRadicalBoundary(t *testing.T) {
	cases := []struct {
		integrand string
		why       string
	}{
		{"sqrt(x^2+sqrt(1+2*x^4))/sqrt(1+2*x^4)", "d = 2 != a^2 = 1, so the substitution does not rationalize"},
		{"sqrt(x^2+sqrt(1+x^4))/((1+x)*sqrt(1+x^4))", "transformed integrand stays on the genus-1 curve"},
		{"sqrt(x^2+sqrt(1+x^4))/((1+x)^2*sqrt(1+x^4))", "transformed integrand stays on the genus-1 curve"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Logf("declined with error (acceptable): %v", err)
				return
			}
			if polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Logf("declines, as expected (%s)", tc.why)
				return
			}
			// If a later change makes one of these come out, it must be RIGHT.
			t.Logf("now answered, verifying: %s", rendered)
			assertNestedRadicalPrimitive(t, tc.integrand)
		})
	}
}
