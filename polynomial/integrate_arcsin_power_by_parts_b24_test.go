package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Every integrand below is certified by branch-aware complex AD against the original integrand and passes the
// real-axis check (asbpCertified runs both); the family is affine powers (j = 0..2), the radical R^(-1/2) and
// integer R^p cofactors, and the monomial / x^N arguments of the non-affine file.
func TestArcsinPowerByPartsCertifiedB24(t *testing.T) {
	cases := []string{
		"(b*x)^m*arcsin(a*x)",
		"(b*x)^m*arcsin(a*x)^2",
		"(b*x)^m*arccos(a*x)^2",
		"(d*x)^(5/2)*(a+b*arcsin(c*x))",
		"(a+b*arcsin(c*x))/(d*x)^(3/2)",
		"(a+b*arccos(c*x))^2/(d*x)^(1/2)",
		"(c*e+d*e*x)^(7/2)*(a+b*arcsin(c+d*x))^2",
		"(c*e+d*e*x)^m*(a+b*arcsin(c+d*x))",
		"x^m*(d-c^2*d*x^2)^2*(a+b*arcsin(c*x))",
		"x^m*(d-c^2*d*x^2)*(a+b*arcsin(c*x))^2",
		"x^m*arcsin(a*x)/sqrt(1-a^2*x^2)",
		"(f*x)^(3/2)*(a+b*arcsin(c*x))/sqrt(d-c^2*d*x^2)",
		"x^2*(a+b*arcsin(c*x^n))",
		"x^m*(a+b*arccos(c*x^n))",
		"(a+b*arcsin(c*x^2))/x^4",
		"x^4*(a+b*arcsin(c+d*x^2))",
		"(a+b*arcsin(c+d*x^2))/x^2",
	}
	for _, c := range cases {
		p, errs := parser.Parse(c)
		if len(errs) > 0 || p == nil {
			t.Fatalf("%s: parse", c)
		}
		ans, ver, ok := asbpCertified(p, "x")
		if !ok || ver == nil || !ver.Certifies() {
			t.Errorf("%s: not certified", c)
			continue
		}
		if real, why := lpRealAxisAccept(c, ans, "x"); !real && why != lpNoRealSample {
			t.Errorf("%s: real axis refuted: %s", c, why)
		}
	}
}

// Declines: m = -1 (a logarithm), degree 3 in arcsin, a base not proportional to the argument with a radical.
func TestArcsinPowerByPartsDeclinesB24(t *testing.T) {
	for _, c := range []string{
		"arcsin(a*x)/x",
		"x^m*arcsin(a*x)^3",
		"x^m*arcsin(c+d*x)/sqrt(1-(c+d*x)^2)",
		// half-odd radical powers are in the class since the second round (rubi_b24_round2_test.go); outside
		// it: a half-odd power beside P of degree 2, and a power beyond asbpMaxRadicalPower
		"x^m*(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))^2",
		"x^m*(d-c^2*d*x^2)^(11/2)*(a+b*arcsin(c*x))",
	} {
		p, errs := parser.Parse(c)
		if len(errs) > 0 || p == nil {
			t.Fatalf("%s: parse", c)
		}
		if ans, _, ok := asbpCertified(p, "x"); ok {
			t.Errorf("%s: unexpectedly answered %s", c, ans)
		}
	}
}
