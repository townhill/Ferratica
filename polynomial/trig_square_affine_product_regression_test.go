package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func TestIntegrateString_TrigSquareAffineProductToSum(t *testing.T) {
	cases := []string{
		"cos(x)^2*sin(3+2*x)",
		"sin(x)^2*sin(3+2*x)",
		"sin(x)^2*cos(3+2*x)",
		"2*cos(x+1)^2*cos(3+2*x)",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 2*time.Second)
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary product-to-sum primitive", expr, got)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, got, ver)
			}
		})
	}
}

func TestTryIntegrateTrigSquareAffineProductToSumZeroFrequency(t *testing.T) {
	parsed, errs := parser.Parse("cos(x)^2*sin(3+2*x)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateTrigSquareTimesAffineTrigProduct(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateTrigSquareTimesAffineTrigProduct did not match shifted square product")
	}
	if !strings.Contains(got, "x*sin(3)") {
		t.Fatalf("result %q did not preserve the zero-frequency product-to-sum term", got)
	}
	ver := VerifyByDifferentiation("cos(x)^2*sin(3+2*x)", got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("verification failed for %q: %+v", got, ver)
	}
}
