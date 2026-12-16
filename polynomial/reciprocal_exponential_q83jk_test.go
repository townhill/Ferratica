package polynomial

// RUBI 2.2 line 380 (batch 09): (a+b*x)^(-1+1/2*n)/F^(c*(a+b*x)^n). Its sibling line 379, F^(c*(a+b*x)^n)*
// (a+b*x)^(-1+1/2*n), is answered by the monomial-power-exponential route on the image u = a+b*x. Line 380 differs
// only in spelling the exponential as a DENOMINATOR, and mpeSplit declined every inverse factor that is not a
// power-monomial. 1/B^g = B^(-g) for B free of x, and 1/exp(g) = exp(-g), are identities of values (NIST Handbook
// 4.2.26, 4.2.32), so the factor is read as a numerator (speReciprocalExponential); the affine-power route
// (speSplit) reads it the same way.

import (
	"strings"
	"testing"
)

func q83jkIntegrate(t *testing.T, integrand string, params []string) string {
	t.Helper()
	answer, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	return answer
}

func q83jkHasAnswer(answer string) bool {
	return !isNonElementaryOutputString(answer) && !strings.Contains(answer, UndecidedIntegralText)
}

func TestReciprocalExponentialWithSymbolicPower_q83jk(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"(a+b*x)^(-1+1/2*n)/F^(c*(a+b*x)^n)", []string{"F", "a", "b", "c", "n"}}, // the reported row
		{"F^(c*(a+b*x)^n)*(a+b*x)^(-1+1/2*n)", []string{"F", "a", "b", "c", "n"}}, // line 379
		{"F^(-c*(a+b*x)^n)*(a+b*x)^(-1+1/2*n)", []string{"F", "a", "b", "c", "n"}},
		{"(a+b*x)^(-1+1/2*n)/E^(c*(a+b*x)^n)", []string{"E", "a", "b", "c", "n"}},
		{"(a+b*x)^(-1+1/2*n)/exp(c*(a+b*x)^n)", []string{"a", "b", "c", "n"}},
		{"(p+q*x)^(-1+1/2*k)/G^(r*(p+q*x)^k)", []string{"G", "p", "q", "r", "k"}},
		{"(a+b*x)^(-1+3/2*n)/F^(c*(a+b*x)^n)", []string{"F", "a", "b", "c", "n"}},
		{"(a+b*x)^m/F^(c*(a+b*x)^n)", []string{"F", "a", "b", "c", "m", "n"}},
		{"x^(-1+1/2*n)/F^(c*x^n)", []string{"F", "c", "n"}},
		{"x^(-1+1/2*n)/(F^(c*x^n)*G^(d*x^n))", []string{"F", "G", "c", "d", "n"}},
		{"x^(-1+1/2*n)/(F^(c*x^n))^2", []string{"F", "c", "n"}},
		{"x^(-1-n)/2^(x^n)", []string{"n"}},
		{"(e*x)^m/F^(a+b/x^2)", []string{"F", "a", "b", "e", "m"}},
		{"x^(-1+1/2*n)*cosh(c*x^n)/F^(c*x^n)", []string{"F", "c", "n"}},
		// the affine-power route (n = 1)
		{"(a+b*x)^m/F^(c*x)", []string{"F", "a", "b", "c", "m"}},
		{"x^m/exp(c*x)", []string{"c", "m"}},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			answer := q83jkIntegrate(t, c.integrand, c.params)
			if !q83jkHasAnswer(answer) {
				t.Fatalf("no answer: %s", answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, answer, "x"); !ver.Certifies() {
				t.Errorf("the answer does not certify (%+v): %s", ver, answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, "(11/10)*("+answer+")", "x"); ver.Certifies() {
				t.Errorf("an 11/10 copy of the answer certifies: %+v", ver)
			}
		})
	}
}

// (a+b*x)^(-1+j*n) with an integer j >= 1 has an elementary antiderivative, which the earlier routes find: the
// reciprocal reading must not replace it with an incomplete Gamma function.
func TestReciprocalExponentialKeepsElementaryAnswers_q83jk(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"(a+b*x)^(-1+n)/F^(c*(a+b*x)^n)", []string{"F", "a", "b", "c", "n"}},
		{"(a+b*x)^(-1+2*n)/F^(c*(a+b*x)^n)", []string{"F", "a", "b", "c", "n"}},
		{"(a+b*x)^2/F^(c*(a+b*x)^3)", []string{"F", "a", "b", "c"}},
		{"x/exp(x^2)", nil},
	} {
		answer := q83jkIntegrate(t, c.integrand, c.params)
		if !q83jkHasAnswer(answer) {
			t.Errorf("%s: no answer: %s", c.integrand, answer)
		}
		if containsNamedSpecialFunction(answer) {
			t.Errorf("%s: special function in place of the elementary answer: %s", c.integrand, answer)
		}
	}
}

// A denominator that is not one exponential is not read: the reading declines and the routes do as before.
func TestReciprocalExponentialReadsOnlyExponentials_q83jk(t *testing.T) {
	for _, c := range []struct {
		expr string
		want string // "" = declined
	}{
		{"F^(c*x^n)", "F^(-(c*x^n))"},
		{"exp(c*x^n)", "exp(-(c*x^n))"},
		{"(F^(c*x^n))^2", "(F^(-(c*x^n)))^2"},
		{"cosh(c*x^n)", ""},
		{"x^n", ""},
		{"F^c", ""},
		{"(F^(c*x^n))^(1/2)", ""},
		{"1+exp(x)", ""},
		{"x^x", ""},
	} {
		got, ok := speReciprocalExponential(ve7d1Parse(t, c.expr), "x")
		if ok != (c.want != "") {
			t.Errorf("%s: read = %v, want %v", c.expr, ok, c.want != "")
			continue
		}
		if !ok {
			continue
		}
		if g, w := strings.TrimSpace(formatExpr(got)), strings.TrimSpace(formatExpr(ve7d1Parse(t, c.want))); g != w {
			t.Errorf("%s: got %s, want %s", c.expr, g, w)
		}
	}
	for _, integrand := range []string{"x^(-1+1/2*n)/cosh(c*x^n)"} {
		if answer := q83jkIntegrate(t, integrand, []string{"c", "n"}); strings.Contains(answer, "GAMMA(") {
			t.Errorf("%s: an incomplete Gamma answer for a denominator that is not an exponential: %s", integrand, answer)
		}
	}
}
