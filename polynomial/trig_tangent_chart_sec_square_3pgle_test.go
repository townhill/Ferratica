package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// RUBI batch 14 (4.5.3 and 4.6.2, Ferratica-3pgle): radicals of a + b*sec(theta)^2 (and
// a + b*csc(theta)^2) times trig monomials. The kappa charts u = sin / u = cos leave the rational
// radicand a + b/(1-u^2) NEXT TO sqrt(1-u^2), two radicals the inner pipeline ground on for a minute
// and then declined; the tangent chart has the single polynomial radicand a + b + b*u^2, so it is now
// tried first whenever its image needs fewer radicals (oddParityFewerRadicals). Odd-parity rows keep
// the u = sin chart; their rational radicand ((a+b-a*u^2)/(1-u^2))^p is split by the binomial
// matcher into two binomial bases and a locally constant unit (splitBinomialQuotientBase).

func TestTangentChartPreferredForSecSquareRadicands(t *testing.T) {
	preferred := []string{
		"sqrt(a+b*sec(e+f*x)^2)",
		"1/sqrt(a+b*sec(e+f*x)^2)",
		"sin(e+f*x)^4*sqrt(a+b*sec(e+f*x)^2)",
		"cos(e+f*x)^2*(a+b*sec(e+f*x)^2)^(3/2)",
		"tan(e+f*x)^2/sqrt(a+b*sec(e+f*x)^2)",
		"(a+b*sec(e+f*x)^2)^p*sin(e+f*x)^2",
		"sqrt(a+b*csc(c+d*x)^2)",
		"-3*sqrt(2+5*sec(2*x+1)^2)/7",
	}
	for _, integrand := range preferred {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", integrand, errs)
		}
		_, _, cands, ok := oddParityPlan(parsed, "x")
		if !ok || len(cands) == 0 {
			t.Fatalf("%q: plan declined", integrand)
		}
		if !cands[0].chart.tangent {
			t.Fatalf("%q: first chart %+v, want a tangent chart", integrand, cands[0].chart)
		}
		if len(cands) < 2 {
			t.Fatalf("%q: the older charts must stay as fallbacks, got %d candidates", integrand, len(cands))
		}
	}
	// Inputs whose older chart image is no worse keep that chart first.
	kept := []string{
		"sin(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)",
		"sec(e+f*x)*(a+b*sec(e+f*x)^2)^p",
		"cos(e+f*x)^3*(a+b*sec(e+f*x)^2)^p",
		"sin(e+f*x)*sqrt(a+b*tan(e+f*x)^2)",
	}
	for _, integrand := range kept {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", integrand, errs)
		}
		_, _, cands, ok := oddParityPlan(parsed, "x")
		if !ok || len(cands) == 0 {
			t.Fatalf("%q: plan declined", integrand)
		}
		if cands[0].chart.tangent {
			t.Fatalf("%q: tangent chart moved first, want an older chart kept", integrand)
		}
	}
}

func TestTangentChartRadicandIsExpanded(t *testing.T) {
	parsed, errs := parser.Parse("(a+b*sec(e+f*x)^2)^p*sin(e+f*x)^2")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	_, _, cands, ok := oddParityPlan(parsed, "x")
	if !ok || len(cands) == 0 || !cands[0].chart.tangent {
		t.Fatalf("plan: ok=%v cands=%d", ok, len(cands))
	}
	image := formatExpr(cands[0].image)
	if !strings.Contains(image, "(a + b + b*u^2)^p") {
		t.Fatalf("tangent image %q does not carry the expanded binomial radicand (a + b + b*u^2)^p", image)
	}
}

func TestTangentChartSecSquareRouteRows(t *testing.T) {
	rows := []string{
		"sqrt(a+b*sec(e+f*x)^2)",
		"1/sqrt(a+b*sec(e+f*x)^2)",
		"(a+b*sec(e+f*x)^2)^(3/2)",
		"sin(e+f*x)^2*sqrt(a+b*sec(e+f*x)^2)",
		"sin(e+f*x)^4/sqrt(a+b*sec(e+f*x)^2)",
		"cos(e+f*x)^2/(a+b*sec(e+f*x)^2)^(5/2)",
		"tan(e+f*x)^2*(a+b*sec(e+f*x)^2)^(3/2)",
		"cot(e+f*x)^2*(a+b*sec(e+f*x)^2)^(3/2)",
		// csc^2 mirror (4.6.2) and variations: numeric slope/offset and coefficients, a constant factor
		"sqrt(a+b*csc(c+d*x)^2)",
		"(a+b*csc(c+d*x)^2)^(5/2)",
		"sqrt(3+2*sec(2*x+1)^2)",
		"-2*cos(3*x)^2*sqrt(a+b*sec(3*x)^2)/c",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, _, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			t.Logf("%q: %v", integrand, elapsed.Round(time.Millisecond))
			if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got != renderedMatch {
				t.Fatalf("answer for %q: numeric verdict %v, want Match\nanswer: %s", integrand, got, answer)
			}
			oddParityRenderedNegativeControl(t, integrand, answer)
		})
	}
}

func TestTangentChartSecSquareAppellF1Rows(t *testing.T) {
	rows := []string{
		// even parity: tangent chart, image u^m (1+u^2)^(-k) (a+b+b*u^2)^p
		"(a+b*sec(e+f*x)^2)^p",
		"(a+b*sec(e+f*x)^2)^p*sin(e+f*x)^2",
		"cos(e+f*x)^4*(a+b*sec(e+f*x)^2)^p",
		// odd parity: u = sin chart, rational radicand ((a+b-a*u^2)/(1-u^2))^p split by the matcher
		"sec(e+f*x)*(a+b*sec(e+f*x)^2)^p",
		"sec(e+f*x)^3*(a+b*sec(e+f*x)^2)^p",
		"cos(e+f*x)*(a+b*sec(e+f*x)^2)^p",
		"cos(e+f*x)^3*(a+b*sec(e+f*x)^2)^p",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, _, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			if !strings.Contains(answer, "AppellF1") {
				t.Fatalf("answer does not contain AppellF1: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
}

// The binomial matcher reads a radicand that is a QUOTIENT of two binomials of one degree as two
// bases plus a locally constant unit, and merges a symbolic exponent with a rational one on the
// same base (z^a z^b = z^(a+b) for principal powers of one z).
func TestBinomialQuotientBaseAppellF1(t *testing.T) {
	rows := []struct {
		integrand string
		bases     int
	}{
		{"(a+b*(1-x^2)^(-1))^p/(1-x^2)", 2},
		{"(1-x^2)*(a+b/(1-x^2))^p", 2},
		{"x^2*((a+b*x^2)/(c+d*x^2))^p", 2},
		{"((a+b*x^3)/(c+d*x^3))^(1/3)", 2},
		{"x*((2+3*x^2)/(5-x^2))^(1/2)/(5-x^2)", 2},
		// an unexpanded binomial (constant denominator) is the binomial itself, no unit
		{"(a+(x^2+1)*b)^p/(1+x^2)", 2},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(row.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			in, ok := matchBinomialProductIntegrand(parsed, "x")
			if !ok {
				t.Fatalf("matcher declined %q", row.integrand)
			}
			if len(in.bases) != row.bases {
				t.Fatalf("%d bases, want %d", len(in.bases), row.bases)
			}
			answer, ver, ok := appellF1BinomialProductCandidate(parsed, "x")
			if !ok {
				t.Fatalf("no certified AppellF1 answer for %q (verification %+v)", row.integrand, ver)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
	// Two symbolic exponents on one base are not merged.
	parsed, _ := parser.Parse("(1+x^2)^p*(1+x^2)^q*(a+b*x^2)^r")
	if _, ok := matchBinomialProductIntegrand(parsed, "x"); ok {
		t.Fatalf("matcher merged two symbolic exponents")
	}
}
