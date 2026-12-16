package polynomial

// RUBI batch 24, 5.1/5.2 "Special" tables: the theta = arcsin(c*x) image integrated by the polylogarithm
// ladder (integrate_inverse_trig_polylog_b24.go). Each answer is checked against the ORIGINAL integrand by
// the complex-AD certificate and on the real axis (lpRealAxisAccept); a decline fails the test.

import (
	"strings"
	"testing"
)

func TestInverseTrigPolylogB24Rows(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		// 1/(f+g*x) against sqrt(d-c^2*d*x^2): E-quadratic denominators.
		{"(a+b*arcsin(c*x))/((f+g*x)*sqrt(d-c^2*d*x^2))", []string{"a", "b", "c", "d", "f", "g"}},
		{"(a+b*arcsin(c*x))/((f+g*x)^2*sqrt(d-c^2*d*x^2))", []string{"a", "b", "c", "d", "f", "g"}},
		{"(a+b*arcsin(c*x))^2/((f+g*x)*sqrt(d-c^2*d*x^2))", []string{"a", "b", "c", "d", "f", "g"}},
		// arccos: x = cos(theta)/c.
		{"(a+b*arccos(c*x))/((f+g*x)*sqrt(d-c^2*d*x^2))", []string{"a", "b", "c", "d", "f", "g"}},
		// d + e*x^2 split through the root of -d/e.
		{"(a+b*arcsin(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}},
		{"x^2*(a+b*arcsin(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}},
		// powers of a linear denominator.
		{"(a+b*arcsin(c*x))^2/(d+e*x)^3", []string{"a", "b", "c", "d", "e"}},
		// R(theta)*log(G(x)) by parts inside the image (integrate_inverse_trig_log_b24.go).
		{"(a+b*arcsin(c*x))*log(h*(f+g*x)^m)/sqrt(1-c^2*x^2)", []string{"a", "b", "c", "f", "g", "h", "m"}},
		{"(a+b*arccos(c*x))*log(h*(f+g*x)^m)/sqrt(1-c^2*x^2)", []string{"a", "b", "c", "f", "g", "h", "m"}},
		// u = c*e^(a+b*x): theta*cot(theta)/b (integrate_inverse_trig_exp_b24.go).
		{"arcsin(e^(a+b*x)*c)", []string{"a", "b", "c", "e"}},
		{"arcsin(c*e^(b*x))^2", []string{"b", "c", "e"}},
		// e^theta times trigonometric functions of theta: the pipeline's 2F1 chart on the image.
		{"e^arcsin(a*x)/x", []string{"a", "e"}},
		{"e^arcsin(a*x)/(1-a^2*x^2)^(3/2)", []string{"a", "e"}},
		// (A + B*arcsin) by parts, the remainder a binomial power product (integrate_inverse_circular_by_parts_b24.go).
		{"(f*x)^m*(d+e*x^2)*(a+b*arcsin(c*x))", []string{"a", "b", "c", "d", "e", "f", "m"}},
		{"x^m*(a+b*arccos(c*x))", []string{"a", "b", "c", "m"}},
		// paired half-integer powers of d+c*d*x and e-c*e*x.
		{"(a+b*arcsin(c*x))^2/((d+c*d*x)^(3/2)*sqrt(e-c*e*x))", []string{"a", "b", "c", "d", "e"}},
	}
	for _, c := range cases {
		out, err := IntegrateStringWithParams(c.expr, "x", c.params)
		if err != nil || strings.HasPrefix(out, "Undecided") || strings.HasPrefix(out, "Non-elementary") {
			t.Errorf("%s: %q, %v", c.expr, out, err)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, out, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s", c.expr, ver.Details)
		}
		if ok, why := lpRealAxisAccept(c.expr, out, "x"); !ok && why != lpNoRealSample {
			t.Errorf("%s: refuted on the real axis: %s", c.expr, why)
		}
	}
}
