package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Ferratica-mdz9k: RUBI 4.2.10 rows x*g with g = cos^(-3/2) + cos^(1/2) (and similar) are
// x times an exact derivative; their two terms are separately non-elementary and the exact core
// declines (x is a coefficient over K(tan(x/2))(sqrt(cos))). Repeated integration by parts through
// the elementary antiderivatives of g answers them.
func TestMonomialCofactorIBPMdz9k(t *testing.T) {
	for _, integrand := range []string{
		"x/cos(x)^(3/2)+x*sqrt(cos(x))",
		"x/cos(x)^(5/2)-1/3*x/sqrt(cos(x))",
		"x/cos(x)^(7/2)+3/5*x*sqrt(cos(x))",
		"x/sec(x)^(3/2)-1/3*x*sqrt(sec(x))",
		"x/sec(x)^(5/2)-3/5*x/sqrt(sec(x))",
		"x/sec(x)^(7/2)-5/21*x*sqrt(sec(x))",
		"x*cos(a+b*x)^(3/2)-1/3*x/sqrt(cos(a+b*x))",
		"x/cos(a+b*x)^(3/2)+x*sqrt(cos(a+b*x))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("%s: parse %v", integrand, errs)
		}
		exact := false
		out, ok := tryIntegrateMonomialCofactorIBP(parsed, "x", &exact)
		if !ok {
			t.Fatalf("%s: route declined", integrand)
		}
		if v := verifyRenderedAnswerNumeric(integrand, out, "x"); v != renderedMatch {
			t.Fatalf("%s: answer not verified (%s): %s", integrand, v, out)
		}
		if v := verifyRenderedAnswerNumeric(integrand, "(101/100)*("+out+")", "x"); v == renderedMatch {
			t.Fatalf("%s: tampered answer verified", integrand)
		}
		t.Logf("%s exact=%v: %s", integrand, exact, out)
	}
	for _, integrand := range []string{
		"x*cos(x)",                        // no radical: the Risch machinery owns it
		"x/cos(x)^(3/2)+x^2*sqrt(cos(x))", // different monomial powers
		"x*sqrt(cos(x))",                  // a single non-elementary term: G_1 is not elementary
		"sqrt(cos(x))/x",                  // x in a denominator
		// G_3 = integral of -4*sqrt(cos(x)) is an elliptic integral, so the x^2 row is not elementary.
		"x^2/cos(x)^(3/2)+x^2*sqrt(cos(x))",
	} {
		parsed, _ := parser.Parse(integrand)
		if out, ok := tryIntegrateMonomialCofactorIBP(parsed, "x", nil); ok {
			t.Fatalf("%s: expected a decline, got %s", integrand, out)
		}
	}
}
