package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

func init() { BLRegisterSubprocCase("affine-product-pole-reported", checkAffineProductPoleReported) }

func TestAffineProductPoleReported(t *testing.T) {
	BLRunBounded(t, "affine-product-pole-reported", 30*time.Second)
}

func checkAffineProductPoleReported(t *testing.T) {
	input := "(A+B*x+C*x^2)/((e+f*x)*sqrt(1-d*x)*sqrt(1+d*x))"
	start := time.Now()
	answer, err := IntegrateString(input, "x", NoOpTracer{})
	if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
		t.Fatalf("%s: %v", answer, err)
	}
	t.Logf("%s (%v)", answer, time.Since(start))
	outcome, err := IntegrateExpr(input, "x", nil)
	if err != nil || outcome == nil || outcome.Certificate == nil || outcome.Certificate.Method != "affine-product-pole-hermite-reduction" {
		t.Fatalf("missing direct reduction certificate: %+v, %v", outcome, err)
	}
	for _, params := range []map[string]float64{
		{"a": 2, "b": 3, "c": 5, "d": 2, "e": 3, "f": 1},
		{"a": -3, "b": 7, "c": -2, "d": -2, "e": 1, "f": 5},
	} {
		assertRadicalPullbackDerivative(t, input, answer, params)
	}
}

func TestAffineProductPoleFamilies(t *testing.T) {
	for _, input := range []string{
		"(A+B*x+C*x^2)/((e+f*x)*sqrt(a+b*x)*sqrt(c+d*x))",
		"(1+x^7)/((e+f*x)*sqrt(a+b*x)*sqrt(c+d*x))",
		"(1+x^4)/(sqrt(a+b*x)*sqrt(c+d*x))",
		"(1+x^3)/(sqrt(a+b*x)*sqrt(c+d*x)*(a+b*x))",
		"(1+x^3)/(sqrt(a+b*x)*sqrt(c+d*x)*(c+d*x))",
		"(1+x)/(sqrt(a/b+c*x/d)*sqrt(e/f+g*x/h))",
		"(1+x^2)/((a+b*x)*sqrt(1-2*x)*sqrt(1+3*x))",
	} {
		t.Run(input, func(t *testing.T) {
			expr, errs := parser.Parse(input)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			rest, powers, ok := decomposeTwoAffinePowerIntegrand(expr, "x")
			if !ok {
				t.Fatal("decomposition failed")
			}
			answer, ok := integrateAffineProductPole(rest, powers, "x")
			if !ok {
				t.Fatal("reduction declined")
			}
			for _, params := range []map[string]float64{
				{"a": 2, "b": 3, "c": 5, "d": -2, "e": 4, "f": 3, "g": -2, "h": 7},
				{"a": -3, "b": -2, "c": -2, "d": -3, "e": 1, "f": 2, "g": 3, "h": 2},
			} {
				assertRadicalPullbackDerivative(t, input, answer, params)
			}
		})
	}
}

func TestAffineProductPoleDeclinesOtherFields(t *testing.T) {
	for _, input := range []string{
		"1/((1+x^2)*sqrt(a+b*x)*sqrt(c+d*x))",
		"sin(x)/(sqrt(a+b*x)*sqrt(c+d*x))",
	} {
		expr, _ := parser.Parse(input)
		rest, powers, _ := decomposeTwoAffinePowerIntegrand(expr, "x")
		if answer, ok := integrateAffineProductPole(rest, powers, "x"); ok {
			t.Fatalf("unexpected acceptance %s: %s", input, answer)
		}
	}
	for _, input := range []string{
		"(1+x)*sqrt((a+b*x)/(c+d*x))",
		"1/((e+f*x)*sqrt((a+b*x)/(c+d*x)))",
	} {
		expr, _ := parser.Parse(input)
		if answer, ok := tryIntegrateAffineProductPoleSymbolic(expr, "x"); ok {
			t.Fatalf("split a principal quotient root: %s -> %s", input, answer)
		}
	}
}
