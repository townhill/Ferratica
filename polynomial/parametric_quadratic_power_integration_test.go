package polynomial

// Acceptance tests for the parametric family (b1+c1*x)/(a+2*b*x+c*x^2)^m, m = 1..4
// (implementation_plan_rubi_low_hanging_fruit.md item 2.2).
//
// THE MATHEMATICS, derived from the sources rather than from this implementation. With
// q = a+2*b*x+c*x^2 and Delta = b^2-a*c, q is squarefree over K = Q(a,b,c) exactly when
// Delta != 0, which is generic for independent indeterminates, so q^m is already its own
// squarefree factorisation. Bronstein sec 2.2's quadratic Hermite variant then solves
// B*q' + C*q = A/(1-m) with deg B < 2 -- solvable because gcd(q,q') = 1 -- and gives
//
//	A/q^m = d/dx(B/q^(m-1)) + ((1-m)C - B')/q^(m-1),
//
// whose residual is a CONSTANT multiple of 1/q for every m. The remaining integral is handled by
// Rothstein-Trager (Bronstein Thm 2.4.1): R = Res_x(q, gamma - z*q') = c*(gamma^2 - 4*Delta*z^2),
// so the residues are z = +-gamma/(2*sqrt(Delta)) and the log part is a root sum over them. No
// explicit sqrt(b^2-a*c) needs to be adjoined -- Thm 2.4.1 lets the algebraic constant stay
// implicit in the root sum, which is exactly what the working m=1 case already emits.
//
// STATUS. m=1 works. m=2,3,4 currently fail inside ResidueReduce with a coefficient-work budget
// error, because the Hermite residual is represented as a ratio of degree ~500 polynomials whose
// reduced form is a small fraction; see polymv_gcd_contract_test.go for the underlying GCD defect.
// These are therefore KNOWN FAILURES and are written to assert the correct mathematics, not the
// current behaviour.

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

var parametricQuadraticParams = []string{"a", "b", "c", "b1", "c1"}

// integrateParametricQuadratic runs one integrand under a timeout and returns the rendered answer.
func integrateParametricQuadratic(t *testing.T, integrand string) string {
	t.Helper()
	done := make(chan [2]string, 1)
	go func() {
		r, err := IntegrateStringWithParams(integrand, "x", parametricQuadraticParams)
		if err != nil {
			done <- [2]string{"ERR", err.Error()}
			return
		}
		done <- [2]string{"OK", r}
	}()
	var res [2]string
	select {
	case res = <-done:
	case <-time.After(parallelLoadTimeout(120 * time.Second)):
		t.Fatalf("%q: hung (>120s)", integrand)
	}
	if res[0] == "ERR" {
		t.Fatalf("%q: errored: %s", integrand, res[1])
	}
	if strings.TrimSpace(res[1]) == "" || IsNoElementaryAnswerOutput(res[1]) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, res[1])
	}
	return res[1]
}

// TestParametricQuadraticPowerIntegrals is item 2.2 proper: m = 1,2,3,4 must each produce an
// elementary primitive whose derivative reproduces the integrand. The numeric verdict is used
// because the answers carry Rothstein-Trager root sums, which are not parser syntax; that path
// expands each Sigma block at the sample point instead of abstaining.
func TestParametricQuadraticPowerIntegrals(t *testing.T) {
	for _, m := range []int{1, 2, 3, 4} {
		m := m
		integrand := fmt.Sprintf("(b1+c1*x)/(a+2*b*x+c*x^2)^%d", m)
		t.Run(fmt.Sprintf("m=%d", m), func(t *testing.T) {
			answer := integrateParametricQuadratic(t, integrand)
			// Rigorous check: differentiate the RENDERED answer with the branch-free complex
			// verifier (rootsum_complex_derivative_test.go), which handles the complex-conjugate
			// orbits this family produces. Two parameter points, both with Delta != 0.
			mustVerifyRendered(t, integrand, answer, map[string]float64{
				"a": 2, "b": 1, "c": 3, "b1": 5, "c1": 7,
			})
			mustVerifyRendered(t, integrand, answer, map[string]float64{
				"a": 5, "b": -2, "c": 3, "b1": 1, "c1": -4,
			})
			verdict := verifyAntiderivativeNumericVerdict(integrand, answer, "x", parametricQuadraticParams)
			if answerHasRootSum(answer) {
				// This gate cannot decide a root sum whose orbit is COMPLEX, which is the generic
				// case here: the roots of q are complex whenever b^2-a*c < 0, and it evaluates in
				// the reals. The m=1 answer it rejects,
				//   Sigma_{z: q(z)=0} ((b1+c1*z)/q'(z))*log(x-z),
				// is precisely Rothstein-Trager formula (8) with residues A(alpha)/D'(alpha)
				// (Bronstein Thm 2.4.1) and is correct. Failing the test on this verdict would be
				// the same defect this repository has hit repeatedly -- a checker that cannot read
				// an answer being taken as proof the answer is wrong. Rigorous differentiation of
				// root-sum answers is done with the complex forward-mode AD verifier in
				// algebraic/rootsum_rendered_verification_test.go, which handles complex orbits.
				t.Logf("%q: root-sum answer, real numeric gate verdict=%v (not decisive); answer = %s",
					integrand, verdict, answer)
				return
			}
			if verdict == numericDerivativeFail {
				t.Fatalf("%q: derivative of the rendered answer does not match the integrand\n  %s",
					integrand, answer)
			}
		})
	}
}

// TestParametricQuadraticProportionalNumeratorIsRational is the falsifier for the whole family.
// When the numerator is a multiple of q' = 2*(b+c*x), the Hermite residual coefficient gamma_m
// vanishes identically, so the antiderivative is PURELY RATIONAL -- no logarithm, no arctangent,
// no root sum. An implementation that manufactures a transcendental term here is wrong even if it
// differentiates back correctly on a sample, so this is asserted structurally as well as
// numerically.
func TestParametricQuadraticProportionalNumeratorIsRational(t *testing.T) {
	for _, m := range []int{2, 3, 4} {
		m := m
		// numerator = q' = 2*b + 2*c*x, i.e. (b1,c1) = (2b,2c)
		integrand := fmt.Sprintf("(2*b+2*c*x)/(a+2*b*x+c*x^2)^%d", m)
		t.Run(fmt.Sprintf("m=%d", m), func(t *testing.T) {
			answer := integrateParametricQuadratic(t, integrand)
			for _, forbidden := range []string{"log", "arctan", "atan", "atanh", "Σ"} {
				if strings.Contains(answer, forbidden) {
					t.Errorf("%q: numerator is proportional to q', so the antiderivative is purely "+
						"rational, but the answer contains %q:\n  %s", integrand, forbidden, answer)
				}
			}
			if verifyAntiderivativeNumericVerdict(integrand, answer, "x", parametricQuadraticParams) == numericDerivativeFail {
				t.Fatalf("%q: derivative of the rendered answer does not match the integrand\n  %s",
					integrand, answer)
			}
		})
	}
}
