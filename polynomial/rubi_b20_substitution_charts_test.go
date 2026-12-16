package polynomial

import (
	"os"
	"strings"
	"testing"
)

// b20Certified integrates and requires a certified answer; it returns the answer.
func b20Certified(t *testing.T, integrand string, params []string) string {
	t.Helper()
	got, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("%s: no answer: %s", integrand, got)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, got, "x"); !ver.Certifies() {
		t.Fatalf("%s: answer not certified (%v): %s", integrand, ver.Error, got)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+got+")", "x"); !ver.Refuted() {
		t.Fatalf("%s: tampered answer must be refuted", integrand)
	}
	return got
}

// The identities the derivative-divides route now uses inside a factor (NIST 4.21.12, 4.35.11, 4.2.32),
// checked as images: h(u) must be free of x and equal f/g' at sample points.
func TestDerivativeDividesPartnerImagesB20(t *testing.T) {
	for _, r := range []struct{ f, g, want string }{
		{"cosh(x)*log(1+cosh(x)^2)^2", "sinh(x)", "u^2"},
		{"sinh(x)*log(3+sinh(x)^2)", "cosh(x)", "u^2"},
		{"cos(x)*log(2+cos(x)^2)", "sin(x)", "u^2"},
		{"sin(x)*log(2+sin(x)^4)", "cos(x)", "u^2"},
		{"exp(x)*log(1+exp(x))/(1+exp(2*x))", "exp(x)", "u^2"},
		{"exp(2*x)*log(1+exp(2*x))/(1+exp(-4*x))", "exp(2*x)", "u^(-2)"},
	} {
		h, ok := derivativeDividesImage(mustParseForTest(t, r.f), mustParseForTest(t, r.g), "x", "u")
		if !ok {
			t.Fatalf("%s with g = %s: no image", r.f, r.g)
		}
		text := strings.ReplaceAll(formatExpr(h), " ", "")
		if strings.Contains(text, "x") {
			t.Fatalf("%s with g = %s: image still carries x: %s", r.f, r.g, text)
		}
		if !strings.Contains(text, r.want) {
			t.Fatalf("%s with g = %s: image %s lacks %s", r.f, r.g, text, r.want)
		}
		// h(g(x))*g'(x) = f(x) at sample points.
		back := strings.ReplaceAll("("+formatExpr(h)+")", "u", "("+r.g+")")
		dg, err := DifferentiateString(r.g, "x")
		if err != nil {
			t.Fatal(err)
		}
		if got := verifyRenderedAnswerNumeric("0", "("+back+")*("+dg+") - ("+r.f+")", "x"); got == renderedMismatch {
			t.Fatalf("%s with g = %s: h(g)*g' differs from f", r.f, r.g)
		}
	}
	// Odd powers of the partner are NOT rewritten (they would need a square root).
	if h, ok := derivativeDividesImage(mustParseForTest(t, "cosh(x)*log(1+cosh(x)^3)"), mustParseForTest(t, "sinh(x)"), "x", "u"); ok {
		t.Fatalf("odd partner power must decline, got %s", formatExpr(h))
	}
}

// RUBI Bondarenko lines 26-28 and variations, through the route itself: f(sinh x)*cosh x with cosh^2 inside a
// logarithm, and u = exp(x) with exp(2*x) = u^2.
func TestDerivativeDividesPartnersRouteB20(t *testing.T) {
	for _, in := range []string{
		"cosh(x)*log(1+cosh(x)^2)^2",
		"cosh(x)*log(cosh(x)^2+sinh(x))^2",
		"log(1+exp(x))/(1+exp(2*x))",
		"cos(x)*log(3-cos(x)^2)^2",
		"sinh(x)*log(2+sinh(x)^2)^2",
	} {
		out, ok := derivativeDividesFallbackOutcome(in, "x", nil, DefaultIntegrateOptions(), nil)
		if !ok || out == nil {
			t.Fatalf("%s: route declined", in)
		}
		if !strings.Contains(strings.ToLower(out.Formatted), "polylog") {
			t.Fatalf("%s: expected a dilogarithm answer, got %s", in, out.Formatted)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, out.Formatted, "x"); !ver.Certifies() {
			t.Fatalf("%s: answer not certified (%v): %s", in, ver.Error, out.Formatted)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+out.Formatted+")", "x"); !ver.Refuted() {
			t.Fatalf("%s: tampered answer must be refuted", in)
		}
	}
}

// The same rows through the whole pipeline (minutes: the route is reached after the earlier ones decline).
func TestDerivativeDividesPartnersEndToEndB20(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("set BL_SLOW_TESTS=1")
	}
	for _, in := range []string{"cosh(x)*log(1+cosh(x)^2)^2", "log(1+exp(x))/(1+exp(2*x))"} {
		b20Certified(t, in, nil)
	}
}

// The chart of a chain of linear square roots: x and every radical are polynomials in the outermost radical.
func TestLogRadicalTowerChartB20(t *testing.T) {
	for _, in := range []string{
		"log(1+x)/(x*sqrt(1+sqrt(1+x)))",
		"log(1+x)*sqrt(1+sqrt(1+x))/x",
		"log(2+x)/(x*sqrt(3+2*sqrt(2+x)))",
	} {
		parsed := mustParseForTest(t, in)
		answer, ok := lrtRun(parsed, "x", nil)
		if !ok {
			t.Fatalf("%s: chart declined", in)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, answer, "x"); !ver.Certifies() {
			t.Fatalf("%s: chart answer not certified (%v): %s", in, ver.Error, answer)
		}
		if real, why := lpRealAxisAccept(in, answer, "x"); !real {
			t.Fatalf("%s: wrong on the real axis: %s", in, why)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+answer+")", "x"); !ver.Refuted() {
			t.Fatalf("%s: tampered answer must be refuted", in)
		}
	}
	// Outside the class: a radical of a quadratic, two unrelated radicals, no logarithm.
	for _, in := range []string{
		"log(1+x)/sqrt(1+sqrt(1+x^2))",
		"log(1+x)/(sqrt(1+x)*sqrt(2+sqrt(3+x)))",
		"1/(x*sqrt(1+sqrt(1+x)))",
	} {
		if answer, ok := lrtRun(mustParseForTest(t, in), "x", nil); ok {
			t.Fatalf("%s: expected a decline, got %s", in, answer)
		}
	}
}

func TestLogRadicalTowerChartEndToEndB20(t *testing.T) {
	got := b20Certified(t, "log(1+x)*sqrt(1+sqrt(1+x))/x", nil)
	if !strings.Contains(strings.ToLower(got), "polylog") {
		t.Fatalf("expected a dilogarithm answer, got %s", got)
	}
}
