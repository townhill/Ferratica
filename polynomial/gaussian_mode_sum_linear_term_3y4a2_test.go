package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-3y4a2: Gaussian modes with a linear term, reduced by the recurrences of
// integrate_gaussian_mode_sum.go; the I_(-1) coefficient must cancel per exponential.

func TestGaussianModeSumLinearTermAnswers3y4a2(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"x*cosh(a+b*x+c*x^2)", []string{"a", "b", "c"}},
		{"x*sinh(a+b*x+c*x^2)", []string{"a", "b", "c"}},
		{"x^2*sinh(a+b*x-c*x^2)^2", []string{"a", "b", "c"}},
		{"x^2*cosh(a+b*x+c*x^2)", []string{"a", "b", "c"}},
		{"x^2*sinh(a+b*x-c*x^2)", []string{"a", "b", "c"}},
		{"x*cosh(a+b*x-c*x^2)^2", []string{"a", "b", "c"}},
		{"x^3*cosh(a+b*x+c*x^2)", []string{"a", "b", "c"}},
		{"(d+e*x)^2*cosh(a+b*x+c*x^2)", []string{"a", "b", "c", "d", "e"}},
		{"x*cosh(1/4+x+x^2)", nil},
		{"x^2*sinh(2+3*x+x^2)", nil},
		{"cosh(a+b*x+c*x^2)/x^2-b*sinh(a+b*x+c*x^2)/x", []string{"a", "b", "c"}},
		{"sinh(a+b*x+c*x^2)/x^2-b*cosh(a+b*x+c*x^2)/x", []string{"a", "b", "c"}},
		{"cosh(a+b*x-c*x^2)/x^2-b*sinh(a+b*x-c*x^2)/x", []string{"a", "b", "c"}},
		{"sinh(a+b*x-c*x^2)/x^2-b*cosh(a+b*x-c*x^2)/x", []string{"a", "b", "c"}},
	}
	for _, tc := range cases {
		res, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil || strings.TrimSpace(res) == "" {
			t.Errorf("%s: no answer (err %v)", tc.integrand, err)
			continue
		}
		if !RubiResultEquivalent(tc.integrand, "x", res, "0") {
			t.Errorf("%s: answer %s is not certified", tc.integrand, res)
		}
	}
}

// Cancellation with a higher pole: d/dx[-cosh(Q)/x^2] + k*sinh(Q) has I_(-1) coefficients that cancel only
// after the reduction of I_(-3), I_(-2).
func TestGaussianModeSumLinearTermHigherPoleCancels3y4a2(t *testing.T) {
	integrand := "2*cosh(a+b*x+c*x^2)/x^3-(b+2*c*x)*sinh(a+b*x+c*x^2)/x^2+3*sinh(a+b*x+c*x^2)"
	params := []string{"a", "b", "c"}
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	ans, ok := gaussianModeSumAnswer(parsed, "x")
	if !ok {
		t.Fatalf("route declined %s", integrand)
	}
	res, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil || strings.TrimSpace(res) == "" || !RubiResultEquivalent(integrand, "x", res, "0") {
		t.Errorf("not certified: pipeline %q (err %v), route %s", res, err, ans)
	}
}

// The I_(-1) coefficient does not cancel: the route must decline (this is not a proof of non-elementarity).
func TestGaussianModeSumLinearTermDeclinesWithoutCancellation3y4a2(t *testing.T) {
	for _, integrand := range []string{
		"cosh(a+b*x+c*x^2)/x",
		"cosh(1+x+x^2)/x^2",
		"sinh(a+b*x+c*x^2)/x^3",
		"cosh(a+c*x^2)/x",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", integrand, errs)
		}
		if ans, ok := gaussianModeSumAnswer(parsed, "x"); ok {
			t.Errorf("%s: route answered %s", integrand, ans)
		}
	}
}
