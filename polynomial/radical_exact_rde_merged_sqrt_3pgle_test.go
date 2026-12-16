package polynomial

import (
	"testing"

	"ferratica/parser"
)

// RUBI batch 14 (4.7.6, Ferratica-3pgle): integrands that are exact derivatives y*B^r with y in
// the base field (integrate_radical_exact_rde.go), and a product of two square roots of non-rational
// radicands whose merged radicand is a function of tan (integrate_merged_square_root_transport.go).

func TestRadicalExactPartByRDE(t *testing.T) {
	rows := []string{
		// the RUBI rows
		"sqrt(csc(x))*(x*cos(x)-4*sec(x)*tan(x))",
		"x^4/(b*sqrt(x^3+3*sin(a+b*x)))+x^2*cos(a+b*x)/sqrt(x^3+3*sin(a+b*x))+4/3*x*sqrt(x^3+3*sin(a+b*x))/b",
		// variations: other towers (exp, log, tan), other exponents, a parameter in the radicand
		"(1+x)*exp(x)*(1+x^2)^(1/3)+2*x^2*exp(x)/(3*(1+x^2)^(2/3))",
		"sqrt(x+sin(x))/x+log(x)*(1+cos(x))/(2*sqrt(x+sin(x)))",
		"sec(x)^2/sqrt(c+cos(x))+tan(x)*sin(x)/(2*(c+cos(x))^(3/2))",
	}
	for _, in := range rows {
		in := in
		t.Run(in, func(t *testing.T) {
			parsed, errs := parser.Parse(in)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			answer, ok := radicalExactPartByRDE(parsed, "x", extractSymbolicParams(parsed, "x"))
			if !ok {
				t.Fatalf("route declined %q", in)
			}
			if v := verifyHypergeometricAnswerByComplexAD(in, answer, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify %q: %+v", answer, v)
			}
			if v := verifyRenderedAnswerNumeric(in, answer, "x"); v != renderedMatch {
				t.Fatalf("rendered verdict %v for %q", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(in, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
	// No solution of the RDE in the base field: a decline, never an answer (RUBI CannotIntegrate row,
	// and a radical whose integral is not y*B^r).
	for _, in := range []string{
		"x^2*cos(a+b*x)/sqrt(x^3+3*sin(a+b*x))",
		"sqrt(x+sin(x))",
		"sqrt(csc(x))*x*cos(x)",
	} {
		parsed, _ := parser.Parse(in)
		if answer, ok := radicalExactPartByRDE(parsed, "x", extractSymbolicParams(parsed, "x")); ok {
			t.Fatalf("%q: route answered %q, want a decline", in, answer)
		}
	}
}

func TestMergedSquareRootTransport(t *testing.T) {
	rows := []string{
		// the RUBI row: sqrt(M) = sqrt(1 + tan(x)) with a log part
		"csc(x)*sqrt(cos(x)+sin(x))/cos(x)^(3/2)",
		// variations: an odd power of the merged root in the answer, other coefficients, a parameter
		"sec(x)^2*sqrt(cos(x)+sin(x))/sqrt(cos(x))",
		"sqrt(sin(x)+2*cos(x))/cos(x)^(5/2)",
		"sqrt(a*cos(x)+b*sin(x))/cos(x)^(5/2)",
	}
	for _, in := range rows {
		in := in
		t.Run(in, func(t *testing.T) {
			parsed, errs := parser.Parse(in)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			answer, _, ok := mergedSquareRootTransport(parsed, in, "x", extractSymbolicParams(parsed, "x"))
			if !ok {
				t.Fatalf("route declined %q", in)
			}
			if v := verifyRenderedAnswerNumeric(in, answer, "x"); v != renderedMatch {
				t.Fatalf("rendered verdict %v for %q", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(in, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
	// A merged radicand that is a constant times a square is no radical, and one rational in x belongs to the
	// compositum routes: the route declines BEFORE the nested integration (which ran for minutes on the
	// RUBI-unintegrable row and the compositum hang-guard row below).
	for _, m := range []string{
		"(a-a*sin(e+f*x))/(c+c*sin(e+f*x))",
		"(a-a*sin(e+f*x))*(c+c*sin(e+f*x))",
		"(1-cos(x))/(1+cos(x))",
		"(a+a*cos(2*x))*(b-b*cos(2*x))",
		// rational in x: owned by radical_branch_transport.go and the compositum routes
		"(1+x^3)/(1-2*x+x^5)",
		"(1+x^3)*(1-2*x+x^5)",
	} {
		parsed, _ := parser.Parse(m)
		if !mergedRadicandDeclines(parsed, "x", extractSymbolicParams(parsed, "x")) {
			t.Fatalf("%q: the route does not decline this merged radicand", m)
		}
	}
	for _, m := range []string{"(cos(x)+sin(x))/cos(x)", "1+tan(x)", "(a*cos(x)+b*sin(x))/cos(x)", "x+sin(x)"} {
		parsed, _ := parser.Parse(m)
		if mergedRadicandDeclines(parsed, "x", extractSymbolicParams(parsed, "x")) {
			t.Fatalf("%q: the route declines a genuine non-rational radical", m)
		}
	}
	for _, in := range []string{
		"sqrt(a-a*sin(e+f*x))/((g+h*x)*sqrt(c+c*sin(e+f*x)))",
		"sqrt(1-cos(x))/(x*sqrt(1+cos(x)))",
		"x*sqrt(1+x^3)*sqrt(1-2*x+x^5)",
	} {
		parsed, _ := parser.Parse(in)
		if answer, _, ok := mergedSquareRootTransport(parsed, in, "x", extractSymbolicParams(parsed, "x")); ok {
			t.Fatalf("%q: route answered %q, want a decline", in, answer)
		}
	}
	// One radical only, or three: not this route's shape.
	for _, in := range []string{"sqrt(cos(x))*sin(x)", "sqrt(cos(x))*sqrt(sin(x))*sqrt(1+sin(x))"} {
		parsed, _ := parser.Parse(in)
		if _, _, _, ok := mergedSquareRootSplit(parsed, "x", -1); ok {
			t.Fatalf("%q: split accepted", in)
		}
	}
}
