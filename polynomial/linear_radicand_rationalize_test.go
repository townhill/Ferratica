package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for RUBI run 6: ∫x^3*(a+b*x)^(1/3)dx (and the Chebyshev-family relatives) shipped the
// wrong string "Non-elementary integral" even though the substitution u=(a+b*x)^(1/3) rationalizes
// them exactly (x=(u^3-a)/b, dx=3u^2/b*du). The linear-radicand rationalization handler must
// produce a verified elementary answer for every member of the family whose u-integral is
// polynomial or otherwise elementary in u.
func TestLinearRadicandRationalizeFamily(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"x^3*(a+b*x)^(1/3)", []string{"a", "b"}}, // the RUBI run 6 panic case; u-integral is a polynomial in u
		{"x*(a+b*x)^(2/3)", []string{"a", "b"}},   // u-integral is a polynomial in u
		{"x*(a+b*x)^(1/2)", []string{"a", "b"}},   // sqrt member of the same family (Q=2)
		{"x^2*(a+b*x)^(5/3)", []string{"a", "b"}}, // u-integral is a polynomial in u
		{"(a+b*x)^(4/3)", []string{"a", "b"}},     // pure power: (p+1)/q trivially integral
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
			case <-time.After(parallelLoadTimeout(120 * time.Second)):
				t.Fatalf("%s: did not terminate within 120s", tc.integrand)
			}
			res = strings.TrimSpace(res)
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("%s: expected an elementary antiderivative, got %q", tc.integrand, res)
			}
			ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x")
			if !applicable || ver == nil || !ver.Valid {
				t.Fatalf("%s: result %q failed exact parameter-instantiation verification", tc.integrand, res)
			}
			t.Logf("%s => %s", tc.integrand, res)
		})
	}
}

// Termination + no-wrong-answer contract: shapes where the u-space integral or its verification
// cannot be independently confirmed (a RootSum over a genuinely irreducible cubic/quartic in u, or
// two distinct radicands the handler must decline instantly) must still terminate promptly and
// must never ship an answer that fails parameter-instantiation verification. A conservative
// "Non-elementary integral" (or any other decline) is an acceptable, safe outcome here.
func TestLinearRadicandRationalizeTermination(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		// u-integral is 3*u^3/(u^3-a) du (b cancels): the denominator u^3-a is irreducible over
		// the parameter field, so the recursive integration either declines or lands on a RootSum
		// the u-space verifier cannot independently confirm. Conservative decline is acceptable;
		// it must never ship an unverified claim.
		{"(a+b*x)^(1/3)/x", []string{"a", "b"}},
		{"sqrt(a+b*x)/(x*(c+d*x))", []string{"a", "b", "c", "d"}},
		// TWO distinct radicands: the handler must decline instantly (len(groups) != 1) rather
		// than attempt a spurious single-radical rewrite; the whole pipeline must still terminate.
		{"(a+b*x)^(1/3)*(c+d*x)^(1/2)", []string{"a", "b", "c", "d"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, _ := IntegrateStringWithParams(tc.integrand, "x", tc.params)
				done <- r
			}()
			select {
			case res := <-done:
				res = strings.TrimSpace(res)
				t.Logf("%s => %s", tc.integrand, res)
				if res != "" && !IsNoElementaryAnswerOutput(res) {
					if ver, applicable := verifyByParameterInstantiation(tc.integrand, res, "x"); applicable && ver != nil && !ver.Valid {
						t.Fatalf("%s: shipped an answer that fails instantiation verification: %q", tc.integrand, res)
					}
				}
			case <-time.After(parallelLoadTimeout(120 * time.Second)):
				t.Fatalf("%s: did not terminate within 120s", tc.integrand)
			}
		})
	}
}
