package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Ferratica-mdz9k: x^k*(a +- a*cos(x))^(n/2) (RUBI 4.2.10) declined; c0*(1 +- cos t) and
// c0*(1 +- sin t) are constants times perfect squares in t/2, so the constant-ratio route integrates
// Q^k times the cofactor.
func TestHalfAngleSquareRadicandMdz9k(t *testing.T) {
	for _, integrand := range []string{
		"x*sqrt(a+a*cos(x))", "x^2*sqrt(a+a*cos(x))", "x^3*sqrt(a+a*cos(x))",
		"x*sqrt(a-a*cos(x))", "x^3*sqrt(a-a*cos(x))", "x^2*(a+a*cos(x))^(3/2)",
		"x*sqrt(a+a*cos(c+d*x))", "x^3*sqrt(a+a*cos(c+d*x))",
		"x*sqrt(a+a*sin(x))", "x^2*sqrt(a-a*sin(c+d*x))", "x*sqrt(3+3*cos(2*x))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("%s: parse %v", integrand, errs)
		}
		exact := false
		out, ok := tryIntegrateHalfAngleSquareRadicand(parsed, "x", &exact, nil)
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
	// The plain constant-ratio entry does not use the half-angle squares.
	parsed, _ := parser.Parse("x*sqrt(a+a*cos(x))")
	if out, ok := tryIntegrateConstantRatioSquareRadicand(parsed, "x", nil, nil); ok {
		t.Fatalf("constant-ratio entry took a half-angle square: %s", out)
	}
	// A rational-in-T cofactor stays with the half-angle substitution route in the pipeline.
	if res, err := IntegrateStringWithParams("sqrt(a+a*cos(x))/(2+cos(x))", "x", []string{"a"}); err != nil || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("sqrt(a+a*cos(x))/(2+cos(x)): %v %s", err, res)
	}
}

// Ferratica-mdz9k: sqrt((1-cos(x))/(a-cos(x))) (RUBI 4.2.2.1) declined; splitting the
// radical of the quotient with the constant ratio lambda = sqrt(A/B)*sqrt(B)/sqrt(A) hands the
// half-angle substitution route sqrt(1-cos(x))*(a-cos(x))^(-1/2).
func TestTrigRadicalQuotientSplitMdz9k(t *testing.T) {
	for _, integrand := range []string{
		"sqrt((1-cos(x))/(a-cos(x)))",
		"sqrt((1+cos(x))/(a+cos(x)))",
		"sqrt((1+sin(c+d*x))/(b+sin(c+d*x)))",
		"sqrt((1-cos(x))/(3-cos(x)))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("%s: parse %v", integrand, errs)
		}
		out, ok := tryIntegrateTrigRadicalQuotientSplit(parsed, "x", nil, nil)
		if !ok {
			t.Fatalf("%s: route declined", integrand)
		}
		if v := verifyRenderedAnswerNumeric(integrand, out, "x"); v != renderedMatch {
			t.Fatalf("%s: answer not verified (%s): %s", integrand, v, out)
		}
		if v := verifyRenderedAnswerNumeric(integrand, "(11/10)*("+out+")", "x"); v != renderedMismatch {
			t.Fatalf("%s: tampered answer is %s, want Mismatch", integrand, v)
		}
	}
	// No trig: not this route's job.
	parsed, _ := parser.Parse("sqrt((1-x)/(a-x))")
	if out, ok := tryIntegrateTrigRadicalQuotientSplit(parsed, "x", nil, nil); ok {
		t.Fatalf("non-trig quotient radical taken: %s", out)
	}
}
