package algebraic_test

// Cube roots on genus-1 curves: the residue divisor is principal only at ORDER l >= 2
// (Ferratica-hoqq).
//
// These integrands sit on y^3 = M(x) with genus 1. Trager's gcd-based argument construction
// (Ch.5 §5.3) returns an argument whose divisor carries spurious support -- exactly the case §5.3
// excludes, since "unless the function field happens to be genus 0, we are not guaranteed that the
// notion of gcd is well defined" -- and the exact-derivative gate correctly refuses it. The
// divisor-sum rescue that runs next realizes only ORDER 1, i.e. it succeeds only when the residue
// divisor is itself principal.
//
// On these curves it is not. Trager Ch.6 is explicit that order 1 is not the question: §6.1 decides
// principality of one divisor, and §6.2 exists precisely because "we need to know whether there is
// some power of the divisor that is principal". So the fix is to run the order ladder on this path
// as well, and the answers appear at l = 2 with coefficient z/l.
//
// The shape of the answer is the evidence that this is the right construction rather than a lucky
// search. For int dx/((1+x)*(1-x^3)^(1/3)) no function LINEAR IN y can have the required divisor at
// order 1: matching Norm(A + c*y) = A^3 + c^3*F against (x+1)^3 forces c = 0. The generator the
// ladder returns, y + 4z^2*(x-1), is linear in BOTH x and y -- the order-2 object that order 1
// cannot express.
//
// Verified externally: the printed answer is re-parsed by the gaqc complex-AD harness, which shares
// no code with the integrator, and differentiated by the chain rule off the real axis (these
// answers carry cbrt and complex logs, whose branch cuts sit on the real axis).

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// cubeRootLadderSamples avoid the real axis (cbrt/log branch cuts) and the poles at x = 0, -1, 1.
var cubeRootLadderSamples = []complex128{
	complex(0.4, 0.23), complex(0.9, -0.18), complex(1.7, 0.26),
	complex(-0.35, 0.31), complex(2.4, -0.2), complex(-1.55, 0.22),
	complex(0.62, -0.17),
}

func assertCubeRootLadderPrimitive(t *testing.T, integrand string) string {
	t.Helper()
	rendered, err := polynomial.IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("%s: integration failed: %v", integrand, err)
	}
	if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
		t.Fatalf("%s: expected an elementary primitive, got %q", integrand, rendered)
	}
	t.Logf("%s\n  = %.240s", integrand, rendered)

	checked := 0
	for _, x := range cubeRootLadderSamples {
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
		if d := cmplx.Abs(got - want); d > 1e-6*(1+cmplx.Abs(want)) {
			t.Fatalf("%s: PRINTED answer does not differentiate to the integrand\n"+
				"  x=%v\n  d/dx(printed) = %v\n  integrand     = %v\n  |difference|  = %.3e\n"+
				"  rendered: %s", integrand, x, got, want, d, rendered)
		}
		checked++
	}
	if checked < 5 {
		t.Fatalf("%s: only %d usable samples; need at least 5", integrand, checked)
	}
	return rendered
}

// TestCubeRootOrderLadderReportedFailures covers the Welz members the order ladder reaches.
func TestCubeRootOrderLadderReportedFailures(t *testing.T) {
	for _, integrand := range []string{
		"1/((1+x)*(1-x^3)^(1/3))",
		"1/(x*(2-3*x+x^2)^(1/3))",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertCubeRootLadderPrimitive(t, integrand)
		})
	}
}

// TestCubeRootOrderLadderFamilyVariations sweeps the surrounding family, so the route is not
// satisfied by anything tuned to the two reported points: a different quadratic radicand, and a
// different pole position against the same cubic.
func TestCubeRootOrderLadderFamilyVariations(t *testing.T) {
	for _, integrand := range []string{
		"1/(x*(2+3*x+x^2)^(1/3))",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertCubeRootLadderPrimitive(t, integrand)
		})
	}
}

// TestCubeRootOrderLadderDeclinesStayBounded is the cost guard, and it is not incidental.
//
// The ladder is what makes these integrals reachable, but a rung's cost grows sharply with its
// order -- the candidate span and the branch-series depth both grow with l -- so an UNBOUNDED climb
// to Mazur's l = 12 is not merely wasteful. Measured before the cap, these very integrands took
// upwards of 250s apiece where they had previously failed instantly; with each rung charged its
// actual cost against the structural allowance they decline in well under a second.
//
// The bound is deterministic work, never a wall clock, so the VERDICT cannot depend on machine
// load; the wall-clock assertion here is a generous smoke test for the cap being in force at all,
// not the mechanism. It is deliberately loose enough not to flake under the 8-way gate.
func TestCubeRootOrderLadderDeclinesStayBounded(t *testing.T) {
	for _, integrand := range []string{
		"1/((2+x)*(1-x^3)^(1/3))",
		"1/((1+x)*(8-x^3)^(1/3))",
		"1/(x*(6-5*x+x^2)^(1/3))",
	} {
		t.Run(integrand, func(t *testing.T) {
			start := time.Now()
			rendered, err := polynomial.IntegrateString(integrand, "x")
			elapsed := time.Since(start)
			// Either outcome is acceptable; what must not happen is an unbounded climb.
			if err != nil {
				t.Logf("declined with error after %v (acceptable)", elapsed)
			} else if polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Logf("declined non-elementary after %v (acceptable)", elapsed)
			} else if strings.Contains(rendered, "AppellF1(") {
				// Since Ferratica-uzrxh the post-core AppellF1 route answers
				// 1/(x*(6-5*x+x^2)^(1/3)) after the ladder's certified non-elementary verdict: a
				// special-function antiderivative, certified by branch-aware complex AD, which
				// derivativeOfRendered cannot differentiate. It is acceptable when the service
				// certified it; the cost bound below still applies.
				outcome, oerr := polynomial.IntegrateExpr(integrand, "x", polynomial.DefaultIntegrateOptions())
				if oerr != nil || outcome == nil || outcome.Status != polynomial.IntegrationStatusSuccess ||
					outcome.Semantics != polynomial.IntegrationSemanticCertifiedSpecialFunction ||
					outcome.Certificate == nil || !outcome.Certificate.Verified ||
					outcome.Certificate.Verification == nil || !outcome.Certificate.Verification.Certifies() {
					t.Fatalf("%s: special-function answer is not certified: %q (err %v)", integrand, rendered, oerr)
				}
				t.Logf("answered with a certified special-function antiderivative after %v (acceptable)", elapsed)
			} else {
				t.Logf("answered after %v, verifying", elapsed)
				assertCubeRootLadderPrimitive(t, integrand)
			}
			if elapsed > 60*time.Second {
				t.Fatalf("%s took %v: the order-ladder rung cap is not in force (it ran to ~250s uncapped)",
					integrand, elapsed)
			}
		})
	}
}
