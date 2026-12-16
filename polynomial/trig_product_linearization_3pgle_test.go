package polynomial

import (
	"testing"

	"ferratica/parser"
)

// RUBI batch 14 (Ferratica-3pgle): trig products of linear arguments (4.7.1, 4.7.3, 4.7.7) by
// the post-failure linearization route, and trig of imaginary multiples of log(x) (4.7.5) by the
// Euler substitution w = exp(i*theta) = K*x^(-q). Every answer is checked against the ORIGINAL
// integrand, with an 101/100 negative control.

func trigLinCheckAnswer(t *testing.T, integrand, answer string) {
	t.Helper()
	if containsNamedSpecialFunction(answer) {
		if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
			t.Fatalf("complex AD does not certify %q: %+v\nanswer: %s", integrand, v, answer)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
			t.Fatalf("negative control certified for %q", integrand)
		}
		return
	}
	if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got != renderedMatch {
		if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
			t.Fatalf("answer for %q: numeric verdict %v, complex AD %+v\nanswer: %s", integrand, got, v, answer)
		}
	}
	if verifyRenderedAnswerNumeric(integrand, "(101/100)*("+answer+")", "x") == renderedMatch {
		t.Fatalf("negative control matched for %q", integrand)
	}
}

func TestTrigProductLinearizationPlan(t *testing.T) {
	cases := []struct {
		integrand string
		ok        bool
		terms     int
	}{
		{"sin(a+b*x)*sin(c+d*x)", true, 2},
		{"sin(a+b*x)*sin(c+d*x)^3", true, 4},
		{"cos(a+b*x)*sin(a+b*x)/(c+d*x)", true, 1},
		{"cos(a+b*x)^2*sin(a+b*x)^3/(c+d*x)^3", true, 3},
		// multiple angles of one class, an exact quotient: sin(3t)/sin(t) = 1 + 2 cos(2t)
		{"csc(x)*sin(3*x)/(c+d*x)", true, 2},
		{"csc(a+b*x)*sin(3*a+3*b*x)", true, 2},
		// sec(t) sin(3t) is not a trig polynomial: no exact division
		{"sec(a+b*x)*sin(3*a+3*b*x)/(c+d*x)", false, 0},
		// a denominator over two classes is not handled
		{"csc(c+b*x)*sin(a+b*x)", false, 0},
		// A single first power is left to other routes; nonlinear phases
		// use the same exact Euler identity (Ferratica-p7n1z).
		{"sin(a+b*x)/(c+d*x)", false, 0},
		{"sin(a+b*x^2)*cos(a+b*x^2)", true, 1},
		// trig inside the cofactor
		{"sin(x)*cos(x)/(1+sin(x))", false, 0},
	}
	for _, c := range cases {
		parsed, errs := parser.Parse(c.integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", c.integrand, errs)
		}
		plan, ok := trigLinearizationPlan(parsed, "x", extractSymbolicParams(parsed, "x"))
		if ok != c.ok {
			t.Fatalf("%q: ok=%v, want %v", c.integrand, ok, c.ok)
		}
		if ok && len(plan.terms) != c.terms {
			t.Fatalf("%q: %d terms, want %d", c.integrand, len(plan.terms), c.terms)
		}
	}
}

func TestTrigProductLinearizationRows(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		// 4.7.1: different arguments, elementary
		{"sin(a+b*x)*sin(c+d*x)", []string{"a", "b", "c", "d"}},
		{"sin(a+b*x)*sin(c+d*x)^3", []string{"a", "b", "c", "d"}},
		{"cos(a+b*x)^2*cos(c+d*x)^3", []string{"a", "b", "c", "d"}},
		{"sin(a+b*x)^2*cos(c+d*x)", []string{"a", "b", "c", "d"}},
		// 4.7.3: (c+d x)^m times a product of one argument, Si/Ci and Fresnel
		{"cos(a+b*x)*sin(a+b*x)/(c+d*x)", []string{"a", "b", "c", "d"}},
		{"cos(a+b*x)^2*sin(a+b*x)^3/(c+d*x)^3", []string{"a", "b", "c", "d"}},
		{"(c+d*x)^(3/2)*cos(a+b*x)^2*sin(a+b*x)", []string{"a", "b", "c", "d"}},
		{"csc(x)*sin(3*x)/(c+d*x)", []string{"c", "d"}},
		{"csc(a+b*x)*sin(3*a+3*b*x)/(c+d*x)^2", []string{"a", "b", "c", "d"}},
		// variations: numeric slopes, a constant factor, a power cofactor
		{"-3*sin(2*x+1)*cos(5*x)^2/7", nil},
		{"x^2*sin(x)*cos(3*x)", nil},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			outcome, err := IntegrateExpr(row.integrand, "x", &IntegrateOptions{
				Params: row.params, AllowSplit: true, AllowHeuristics: true, Verify: true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			})
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr(%q): %v", row.integrand, err)
			}
			if outcome.Status != IntegrationStatusSuccess || isNonElementaryOutputString(outcome.Formatted) {
				t.Fatalf("%q: status %s, answer %q", row.integrand, outcome.Status, outcome.Formatted)
			}
			trigLinCheckAnswer(t, row.integrand, outcome.Formatted)
		})
	}
}

func TestTrigImaginaryLogRows(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		{"tan(a+i*log(x))", []string{"a"}},
		{"x^2*cot(a+i*log(x))^2", []string{"a"}},
		{"tan(a+i*log(x))^2/x^3", []string{"a"}},
		{"1/sin(a-2*i*log(c*x))^(3/2)", []string{"a", "c"}},
		{"sec(a+2*log(c*x^(1/2*i)))^3", []string{"a", "c"}},
		{"x*csc(a+2*log(c*x^i))^3", []string{"a", "c"}},
		// variations: numeric phase, a fractional q
		{"x*tan(1+i*log(x))", nil},
		{"cos(a+(1/2)*i*log(x))^2", []string{"a"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			outcome, err := IntegrateExpr(row.integrand, "x", &IntegrateOptions{
				Params: row.params, AllowSplit: true, AllowHeuristics: true, Verify: true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			})
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr(%q): %v", row.integrand, err)
			}
			if outcome.Status != IntegrationStatusSuccess || isNonElementaryOutputString(outcome.Formatted) {
				t.Fatalf("%q: status %s, answer %q", row.integrand, outcome.Status, outcome.Formatted)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, outcome.Formatted, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %q: %+v\nanswer: %s", row.integrand, v, outcome.Formatted)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, "(101/100)*("+outcome.Formatted+")", "x"); v.Certifies() {
				t.Fatalf("negative control certified for %q", row.integrand)
			}
		})
	}
	// q is read off theta' = i*q/x; a real multiple of log(x) (w = K*x^(-i*q) is not algebraic) and a
	// non-logarithmic argument are not this route's.
	for _, c := range []struct {
		theta string
		ok    bool
		q     string
	}{
		{"a+i*log(x)", true, "1"},
		{"a-2*i*log(c*x)", true, "-2"},
		{"a+2*log(c*x^(1/2*i))", true, "1"},
		{"a+(1/2)*i*log(x)", true, "1/2"},
		{"a+log(x)", false, ""},
		{"a+b*x", false, ""},
	} {
		theta, err := parseStandaloneExpr(c.theta)
		if err != nil {
			t.Fatalf("parse %q: %v", c.theta, err)
		}
		q, ok := trigImagLogQ(theta, "x", []string{"a", "b", "c"})
		if ok != c.ok || (ok && q.RatString() != c.q) {
			t.Fatalf("trigImagLogQ(%q) = %v, %v; want %v, %s", c.theta, q, ok, c.ok, c.q)
		}
	}
}
