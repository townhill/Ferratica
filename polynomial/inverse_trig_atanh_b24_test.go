package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// The identity of inverse_trig_atanh_rewrite.go: arctan(z) = -i*atanh(i*z) on the principal branches, on
// both sides of the cuts i*(-inf,-1] and i*[1,inf) and on the real line.
func TestArctanAtanhIdentityB24(t *testing.T) {
	for _, z := range []complex128{
		complex(0.3, 0), complex(-2, 0), complex(5, 0.5), complex(-5, -0.5), complex(0.2, 2), complex(0.2, -2),
		complex(-0.2, 3), complex(-0.2, -3), complex(0, 0.5), complex(0, -0.5), complex(1e-3, 1.5), complex(-1e-3, 1.5),
	} {
		want := cmplx.Atan(z)
		got := -1i * cmplx.Atanh(1i*z)
		if cmplx.Abs(want-got) > 1e-12*(1+cmplx.Abs(want)) {
			t.Errorf("z=%v: arctan z = %v, -i atanh(i z) = %v", z, want, got)
		}
	}
}

// The closed form of inverse_trig_power_by_parts.go, certified by complex AD and on the real axis, with the
// 1001/1000 and 11/10 copies refuted: k = 1, 2, 3, other prefactors and signs.
func TestArctanPowerByPartsB24(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"(d*x)^m*(a+b*arctan(c*x))", []string{"a", "b", "c", "d", "m"}},
		{"(d*x)^m*(a+b*arctan(c*x^2))", []string{"a", "b", "c", "d", "m"}},
		{"(d*x)^m*(a+b*arctan(c*x^3))", []string{"a", "b", "c", "d", "m"}},
		{"x^m*arctan(c*x^2)", []string{"c", "m"}},
		{"(d*x)^m*arctan(c*x)", []string{"c", "d", "m"}},
		{"x^m*(a-b*arctan(c*x^3))", []string{"a", "b", "c", "m"}},
		{"(d*x)^m*(a+b*arctan(x^2))/e", []string{"a", "b", "d", "e", "m"}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			opts := &IntegrateOptions{Params: tc.params}
			out, ok := inverseTrigPowerByPartsFallbackOutcome(tc.integrand, "x", nil, opts, nil)
			if !ok || out == nil {
				t.Fatalf("no answer for %s", tc.integrand)
			}
			answer := out.Formatted
			if v := verifyHypergeometricAnswerByComplexAD(tc.integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %s: %+v", answer, v)
			}
			if real, why := lpRealAxisAccept(tc.integrand, answer, "x"); !real && why != lpNoRealSample {
				t.Fatalf("real axis: %s", why)
			}
			for _, factor := range []string{"1001/1000", "11/10"} {
				if v := verifyHypergeometricAnswerByComplexAD(tc.integrand, "("+factor+")*("+answer+")", "x"); v.Certifies() {
					t.Fatalf("the %s control certified", factor)
				}
			}
		})
	}
}

// The classes the route declines: the logarithmic exponent Q+1 = 0, a second arctan, a non-monomial argument.
func TestArctanPowerByPartsDeclinesB24(t *testing.T) {
	for _, integrand := range []string{"arctan(c*x)/x", "x^m*arctan(c*x)^2", "x^m*arctan(c*x+1)", "x^m*arctan(c*x)*arctan(x)"} {
		if _, ok := inverseTrigPowerByPartsFallbackOutcome(integrand, "x", nil, &IntegrateOptions{Params: []string{"c", "m"}}, nil); ok {
			t.Errorf("%s: answered", integrand)
		}
	}
}

// The rewrite route: arctan families answered through atanh, certified against the original integrand.
func TestArctanAtanhRewriteRowsB24(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"x*(a+b*arctan(c*x^2))^2", []string{"a", "b", "c"}},
		{"(a+b*arctan(c*x^2))/(d+e*x)", []string{"a", "b", "c", "d", "e"}},
		{"arctan(a*x^n)/x", []string{"a", "n"}},
		{"arctan(c*x^2)^2/x^2", []string{"c"}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatal(err)
			}
			if isNonElementaryOutputString(answer) || strings.Contains(answer, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(tc.integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %s: %+v", answer, v)
			}
			if real, why := lpRealAxisAccept(tc.integrand, answer, "x"); !real && why != lpNoRealSample {
				t.Fatalf("real axis: %s", why)
			}
			if v := verifyHypergeometricAnswerByComplexAD(tc.integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("the 11/10 control certified")
			}
		})
	}
}
