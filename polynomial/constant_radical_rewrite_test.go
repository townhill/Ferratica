package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for RUBI run 5's hang + wrong verdict: ∫1/(a+x*sqrt(a))dx spun in a degenerate
// Euler substitution (sqrt of an x-free parameter is an algebraic CONSTANT, not a curve), and
// after the degeneracy gate the cascade shipped "Non-elementary integral" for an elementary
// integrand. The constant-radical rewrite must produce a verified elementary answer, fast.
func TestConstantRadicalRewriteFamily(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"1/(a+x*sqrt(a))", []string{"a"}},       // the RUBI 1.1.1 case
		{"1/(b+x*sqrt(a))", []string{"a", "b"}},  // radical and non-radical parameters mixed
		{"x/(a+x^2*sqrt(a))", []string{"a"}},     // dlog over an algebraic constant coefficient
		{"sqrt(a)*x^2 + a^(3/2)", []string{"a"}}, // polynomial in x, half-integer parameter powers
		{"a^(1/3)/(x+a^(1/3))", []string{"a"}},   // cube-root constant (Q=3)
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
			ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x")
			if !applicable || ver == nil || !ver.Valid {
				t.Fatalf("%s: result %q failed exact parameter-instantiation verification", tc.integrand, res)
			}
		})
	}
}

// The degeneracy gate itself: sqrt of an x-free radicand must never enter the Euler machinery
// (it used to build a spurious sA²=0 transform and hang). Termination is the contract here even
// for shapes the rewrite handler declines.
func TestConstantRadicalTermination(t *testing.T) {
	for _, integrand := range []string{
		"1/(x^2+sqrt(a))",       // rewrite may decline (nested radical back-sub); must not hang or hand back garbage
		"sqrt(a+b)/(x*(a+b*x))", // composite radicand
	} {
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
						t.Fatalf("%s: shipped an answer that fails instantiation verification: %q", integrand, res)
					}
				}
			case <-time.After(parallelLoadTimeout(90 * time.Second)):
				t.Fatalf("%s: did not terminate within 90s", integrand)
			}
		})
	}
}
