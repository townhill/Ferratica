package polynomial

import (
	"fmt"
	"math"
	"regexp"
	"strings"
	"testing"
)

func TestDifferentiationFormulas_SourceExamples(t *testing.T) {
	out, err := EndpointDiff3String("x*exp(x)", "2", "0.1", 6)
	if err != nil {
		t.Fatalf("endpoint diff3: %v", err)
	}
	if !strings.Contains(out, "22.032305") {
		t.Fatalf("unexpected endpoint_diff3 output: %q", out)
	}

	out, err = MidpointDiff5String("x*exp(x)", "2", "0.1", 6)
	if err != nil {
		t.Fatalf("midpoint diff5: %v", err)
	}
	if !strings.Contains(out, "22.166996") {
		t.Fatalf("unexpected midpoint_diff5 output: %q", out)
	}

	out, err = SecondDerivativeMidpointString("x*exp(x)", "2", "0.1", 6)
	if err != nil {
		t.Fatalf("second derivative midpoint: %v", err)
	}
	if !strings.Contains(out, "29.593186") {
		t.Fatalf("unexpected second_derivative_midpoint output: %q", out)
	}
}

func TestRichardsonDiff_SourceTableFamily(t *testing.T) {
	out, err := RichardsonDiffString("x*exp(x)", "2", "0.2", 6, "2")
	if err != nil {
		t.Fatalf("richardson diff: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "approximation=22.166996") {
		t.Fatalf("unexpected richardson output: %q", out)
	}
}

func TestBasicQuadratureRules_SourceFamily(t *testing.T) {
	out, err := TrapezoidRuleString("x^2", "0", "2", 6)
	if err != nil {
		t.Fatalf("trapezoid_rule: %v", err)
	}
	if !strings.Contains(out, "4") {
		t.Fatalf("unexpected trapezoid output: %q", out)
	}

	out, err = SimpsonRuleString("x^2", "0", "2", 6)
	if err != nil {
		t.Fatalf("simpson_rule: %v", err)
	}
	if !strings.Contains(out, "2.666667") {
		t.Fatalf("unexpected simpson output: %q", out)
	}

	out, err = NewtonCotesClosedString("x^3", "0", "1", "3", 8)
	if err != nil {
		t.Fatalf("newton_cotes_closed: %v", err)
	}
	if !strings.Contains(out, "0.25") {
		t.Fatalf("unexpected newton_cotes_closed output: %q", out)
	}

	out, err = NewtonCotesOpenString("x", "0", "1", "1", 8)
	if err != nil {
		t.Fatalf("newton_cotes_open: %v", err)
	}
	if !strings.Contains(out, "0.5") {
		t.Fatalf("unexpected newton_cotes_open output: %q", out)
	}
}

func TestCompositeQuadratureAndRomberg_SourceExamples(t *testing.T) {
	out, err := CompositeSimpsonString("sin(x)", "0", "pi", "18", 8)
	if err != nil {
		t.Fatalf("composite_simpson: %v", err)
	}
	val, err := parseStandaloneRealFloat(out)
	if err != nil {
		t.Fatalf("parse composite_simpson output: %v", err)
	}
	if math.Abs(val-2.0) > 2e-5 {
		t.Fatalf("composite_simpson not close to 2: got %.10f", val)
	}

	out, err = RombergString("sin(x)", "0", "pi", "6", 8)
	if err != nil {
		t.Fatalf("romberg: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "approximation=2") {
		t.Fatalf("unexpected romberg output: %q", out)
	}
}

func TestAdaptiveQuadrature_SourceIllustration(t *testing.T) {
	out, err := AdaptiveQuadratureString("(100/x^2)*sin(10/x)", "1", "3", 6, "1e-4", "20")
	if err != nil {
		t.Fatalf("adaptive_quadrature: %v", err)
	}
	val, err := parseStandaloneRealFloat(out)
	if err != nil {
		t.Fatalf("parse adaptive output: %v", err)
	}
	if math.Abs(val-(-1.426014)) > 5e-5 {
		t.Fatalf("unexpected adaptive quadrature value: got %.8f", val)
	}
}

func TestGaussianQuadrature_SourceAndExactness(t *testing.T) {
	out, err := GaussianQuadratureString("exp(x)*cos(x)", "-1", "1", "3", 7)
	if err != nil {
		t.Fatalf("gaussian_quadrature: %v", err)
	}
	if !strings.Contains(out, "1.9333905") {
		t.Fatalf("unexpected gaussian quadrature output: %q", out)
	}

	f, err := compileNumericFunction1D("x^5 + x^4 - 2*x^2 + 1", "x")
	if err != nil {
		t.Fatalf("compile polynomial: %v", err)
	}
	val, err := gaussianQuadrature(f, -1, 1, 3)
	if err != nil {
		t.Fatalf("gaussian exactness test: %v", err)
	}
	exact := 2.0/5.0 - 4.0/3.0 + 2.0
	if math.Abs(val-exact) > 1e-10 {
		t.Fatalf("gaussian quadrature should be exact for degree 5: got %.12f want %.12f", val, exact)
	}
}

func TestGaussianDoubleIntegral_SourceIllustration(t *testing.T) {
	out, err := GaussianDoubleIntegralString("exp(y/x)", "0.1", "0.5", "x^3", "x^2", "5", "5", 11)
	if err != nil {
		t.Fatalf("gaussian_double_integral: %v", err)
	}
	if !strings.Contains(out, "0.03330556611") {
		t.Fatalf("unexpected gaussian double integral output: %q", out)
	}
}

func TestImproperEndpoint_SourceExample(t *testing.T) {
	out, err := ImproperEndpointString("exp(x)", "0", "1", "1/2", "4", 7)
	if err != nil {
		t.Fatalf("improper_endpoint: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "dominant=2.923545") {
		t.Fatalf("unexpected dominant term: %q", out)
	}
	if !strings.Contains(compact, "correction=0.001769") {
		t.Fatalf("unexpected correction term: %q", out)
	}
	if !strings.Contains(compact, "approximation=2.925314") {
		t.Fatalf("unexpected approximation: %q", out)
	}
}

func TestImproperInfinite_SourceExample(t *testing.T) {
	out, err := ImproperInfiniteString("x^(-3/2)*sin(1/x)", "1", "1/2", "16", 8)
	if err != nil {
		t.Fatalf("improper_infinite: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "dominant=0.61904762") {
		t.Fatalf("unexpected dominant term: %q", out)
	}
	approx, err := extractNamedFloat(out, "approximation")
	if err != nil {
		t.Fatalf("parse approximation: %v (output %q)", err, out)
	}
	if math.Abs(approx-0.62053661) > 5e-8 {
		t.Fatalf("unexpected approximation %.10f from %q", approx, out)
	}
}

func TestImproperEndpoint_PolynomialRegularPartFamily(t *testing.T) {
	out, err := ImproperEndpointString("1", "0", "1", "1/2", "4", 6)
	if err != nil {
		t.Fatalf("improper_endpoint constant family: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "dominant=2") || !strings.Contains(compact, "correction=0") || !strings.Contains(compact, "approximation=2") {
		t.Fatalf("unexpected constant-family output: %q", out)
	}
}

func TestImproperEndpoint_VariableExponentUnsupportedDoesNotPanic(t *testing.T) {
	_, err := ImproperEndpointString("x^x", "0", "1", "1/2", "4", 6)
	if err == nil {
		t.Fatalf("expected improper_endpoint to reject unsupported x^x endpoint series")
	}
	if !strings.Contains(err.Error(), "log jet requires positive constant term") {
		t.Fatalf("unexpected improper_endpoint error: %v", err)
	}
}

func extractNamedFloat(raw, field string) (float64, error) {
	re := regexp.MustCompile(field + `\s*=\s*([^,}]+)`)
	match := re.FindStringSubmatch(raw)
	if len(match) != 2 {
		return 0, fmt.Errorf("field %s not found", field)
	}
	return parseStandaloneRealFloat(strings.TrimSpace(match[1]))
}
