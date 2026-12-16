package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Ferratica-33fku: (c+d*x)^m/(a +- i*a*tan(e+f*x))^k and the cot relatives, read as sums of exponentials by
// speTangentReciprocal and integrated in incomplete Gamma by the 88iku theorem (RUBI 4.3.10 rows 35-37).

var tangent33fkuParams = []string{"a", "c", "d", "e", "f", "m"}

// tangent33fkuSolve integrates through the pipeline and certifies independently; "0" as the expected text so that
// the equal-string shortcut cannot certify anything.
func tangent33fkuSolve(t *testing.T, expr string, params []string) string {
	t.Helper()
	start := time.Now()
	got, err := IntegrateStringWithParams(expr, "x", params)
	if err != nil || strings.Contains(got, "Undecided") || strings.Contains(got, "Non-elementary") || !strings.Contains(got, "GAMMA") {
		t.Fatalf("%s: err=%v result=%q", expr, err, got)
	}
	if !RubiResultEquivalent(expr, "x", got, "0") {
		t.Fatalf("%s: answer not certified: %s", expr, got)
	}
	t.Logf("%s (%.1fs): %s", expr, time.Since(start).Seconds(), got)
	return got
}

func TestTanCotReciprocalPowerExponential33fku(t *testing.T) {
	for _, expr := range []string{
		// RUBI 4.3.10 rows 35-37
		"(c+d*x)^m/(a+i*a*tan(e+f*x))", "(c+d*x)^m/(a+i*a*tan(e+f*x))^2", "(c+d*x)^m/(a+i*a*tan(e+f*x))^3",
		// variations: the other sign, cot with both signs, and the coefficient written i last
		"(c+d*x)^m/(a-i*a*tan(e+f*x))^2", "(c+d*x)^m/(a-i*a*cot(e+f*x))", "(c+d*x)^m/(a+i*a*cot(e+f*x))^2",
		"(c+d*x)^m/(a+a*i*tan(e+f*x))^2",
	} {
		t.Run(expr, func(t *testing.T) { tangent33fkuSolve(t, expr, tangent33fkuParams) })
	}
}

// A numeric non-integer exponent reaches the route only post-failure, after the core; the route is called directly
// (a pipeline test would wait for the core) and its answer certified against the integrand.
func TestTanCotReciprocalNumericExponentRoute33fku(t *testing.T) {
	for _, expr := range []string{
		"(c+d*x)^(1/3)/(a+i*a*tan(e+f*x))^2", "x^(1/2)/(1-i*cot(x))", "x^(-1/2)/(1+i*tan(2*x))^3",
	} {
		t.Run(expr, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(expr)
			if err != nil {
				t.Fatalf("parse %s: %v", expr, err)
			}
			answer, ok := symbolicPowerExponentialAnswer(parsed, "x")
			if !ok || !strings.Contains(answer, "GAMMA") {
				t.Fatalf("%s: route declined (answer %q)", expr, answer)
			}
			if !RubiResultEquivalent(expr, "x", answer, "0") {
				t.Fatalf("%s: answer not certified: %s", expr, answer)
			}
			// Tamper control: the same answer scaled by 11/10 must not certify.
			if RubiResultEquivalent(expr, "x", "11/10*("+answer+")", "0") {
				t.Fatalf("%s: an 11/10-scaled answer certified", expr)
			}
		})
	}
}

// Coefficients other than +-i*alpha for tan (-+i*alpha for cot) are not a finite sum of exponentials, and a product
// (not a reciprocal) of a + i*a*tan is RUBI-unintegrable: the reading declines them all.
func TestTanCotReciprocalDeclines33fku(t *testing.T) {
	for _, expr := range []string{
		"(c+d*x)^m/(a+b*tan(e+f*x))", "(c+d*x)^m/(a+a*tan(e+f*x))", "(c+d*x)^m/(a-a*cot(e+f*x))^2",
		"(c+d*x)^m/(a+i*b*tan(e+f*x))", "(c+d*x)^m*(a+i*a*tan(e+f*x))", "(c+d*x)^m*(a+i*a*tan(e+f*x))^2",
		"(c+d*x)^m/(a+i*a*tan(e+f*x)^2)",
	} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatalf("parse %s: %v", expr, err)
		}
		if text, ok := symbolicPowerExponentialAnswer(parsed, "x"); ok {
			t.Errorf("%s: route answered %s", expr, text)
		}
	}
}
