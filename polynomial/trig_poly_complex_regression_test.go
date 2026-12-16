package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

func TestTryIntegrateTrigPolyComplexEulerRoute(t *testing.T) {
	const expr = "cos(x)^4*cos(4*x)"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse(%q) failed: %v", expr, errs)
	}
	got, ok := tryIntegrateTrigPolyComplex(parsed, "x", NoOpTracer{})
	if !ok {
		t.Fatalf("tryIntegrateTrigPolyComplex(%q) did not recognize a finite trig polynomial", expr)
	}
	if !trigFDmatches(t, got, expr) {
		t.Fatalf("Euler trig-polynomial primitive does not differentiate back: %q", got)
	}
}

func TestIntegrateStringTrigPolyComplexNoHang(t *testing.T) {
	cases := []string{
		"cos(x)^4*cos(4*x)",
		"x*cos(x)^2*cos(4*x)",
		"sin(x)^4*cos(3*x)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 2*time.Second)
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary finite Fourier primitive", expr, got)
			}
			if !trigFDmatches(t, got, expr) {
				t.Fatalf("primitive for %q does not differentiate back to integrand: %q", expr, got)
			}
		})
	}
}
