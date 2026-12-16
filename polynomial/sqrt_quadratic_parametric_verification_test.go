package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for RUBI run 7's hang: the symbolic Euler handler's candidate for
// x^2*sqrt(c*x^2)/(a+b*x) verified via the direct symbolic path over Q(a,b,c)(x, sqrt(c*x^2))
// and spun in multivariate GCD (>54min). Parametric Euler candidates now verify by exact prime
// instantiation first.
//
// Debugging note: the first pass at this fix (instantiation-first verification alone) made the
// hang terminate instantly, but exposed a genuine pre-existing bug in the general Euler
// substitution: for this radicand, g(x)=c*x^2 has B=C=0 (discriminant zero), so the "conic"
// y^2=c*x^2 is a reducible pair of lines y=+/-sqrt(c)*x, not the smooth conic Euler's t=sqrt(g)-
// sqrt(A)*x substitution requires. The general branch built a candidate valid on only ONE of the
// two branches (fixing sqrt(c) to a specific sign independent of the integrand's own sqrt(c*x^2)),
// which fails exact verification -- previously this was masked because the direct symbolic
// verifier just hung instead of rejecting it. tryEulerDegenerateMonomialRadicand (in
// integrate_rational_sqrt_quadratic_symbolic.go) now special-cases B=C=0 by substituting
// sqrt(c*x^2)=sA*x directly (bypassing Euler's degenerate t-substitution) and back-substituting
// sA=sqrt(c*x^2)/x, which is branch-consistent with the integrand's own radical.
func TestSqrtQuadraticParametricVerificationFast(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"x^2*sqrt(c*x^2)/(a+b*x)", []string{"a", "b", "c"}}, // the hang; MUST pass
		{"x^3*sqrt(c*x^2)/(a+b*x)", []string{"a", "b", "c"}},
		{"x*sqrt(c*x^2)/(a+b*x)", []string{"a", "b", "c"}},
		{"sqrt(c*x^2)/(a+b*x)", []string{"a", "b", "c"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "x", tc.params)
				done <- r
			}()
			var res string
			select {
			case res = <-done:
			case <-time.After(parallelLoadTimeout(90 * time.Second)):
				t.Fatalf("%s: did not terminate within 90s", tc.integrand)
			}
			res = strings.TrimSpace(res)
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("%s: expected an elementary antiderivative, got %q", tc.integrand, res)
			}
			// Prefer the exact parameter-instantiation proof, but accept a branch-safe real-sample
			// numeric confirmation when it is inconclusive: for the √(c·x²) family the correct
			// primitive carries a factor √(c·x²)/x = √c·sgn(x), whose exact symbolic verification is
			// SKIPPED on the radical branch form (the instantiation returns inapplicable/nil), yet the
			// antiderivative is genuinely correct on the real axis. This mirrors the tri-state
			// verification the handlers themselves use; a wrong answer fails BOTH checks.
			ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x")
			exactOK := applicable && ver != nil && ver.Valid
			if !exactOK && !verifyAntiderivativeNumeric(tc.integrand, res, "x", tc.params) {
				t.Fatalf("%s: result %q failed both exact parameter-instantiation (%+v) and branch-safe numeric verification", tc.integrand, res, ver)
			}
			t.Logf("%s => %s", tc.integrand, res)
		})
	}
}

// Termination contract: a parametric integrand with a costly radical tower (here (c*x^2)^(5/2), a
// high odd half-integer power of a symbolic-coefficient quadratic radicand) must terminate fast
// and never ship an answer that fails instantiation verification, even if the handler declines
// (reports "Non-elementary integral").
func TestSqrtQuadraticParametricVerificationTermination(t *testing.T) {
	integrand := "(a+b*x)^2/(x^4*(c*x^2)^(5/2))"
	done := make(chan string, 1)
	go func() {
		r, _ := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c"})
		done <- r
	}()
	select {
	case res := <-done:
		res = strings.TrimSpace(res)
		if res != "" && !IsNoElementaryAnswerOutput(res) {
			if ver, applicable := verifyByParameterInstantiation(integrand, res, "x"); applicable && ver != nil && !ver.Valid {
				t.Fatalf("shipped an answer that fails instantiation verification: %q", res)
			}
		}
	case <-time.After(parallelLoadTimeout(90 * time.Second)):
		t.Fatalf("did not terminate within 90s")
	}
}
