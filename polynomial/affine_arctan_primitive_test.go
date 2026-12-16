package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestAffineArctanPrimitive(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		points []float64
	}{
		{
			name:   "reported-sqrt2-affine",
			expr:   "arctan((2*x-sqrt(2))/sqrt(2))",
			points: []float64{-0.5, -0.1, 0.2, 0.6},
		},
		{
			name:   "negative-sqrt2-slope",
			expr:   "arctan(1-x*sqrt(2))",
			points: []float64{-0.5, -0.1, 0.2, 0.6},
		},
		{
			name:   "rational-affine",
			expr:   "arctan((x+1)/2)",
			points: []float64{-0.5, -0.1, 0.2, 0.6},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", 3*time.Second)
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary affine arctan primitive", tc.expr, got)
			}
			for _, want := range []string{"arctan", "log"} {
				if !strings.Contains(got, want) {
					t.Fatalf("primitive for %q = %q, missing %q", tc.expr, got, want)
				}
			}
			if containsExposedInternalVar(got, "x") || strings.Contains(got, "∫") || strings.Contains(got, "Integral") {
				t.Fatalf("primitive for %q is unresolved/internal: %q", tc.expr, got)
			}
			if !trigFDmatchesAtPoints(t, got, tc.expr, tc.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically: %q", tc.expr, got)
			}
		})
	}
}

func TestPolynomialArctanPrimitiveDoesNotHang(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		points []float64
	}{
		{
			name:   "quadratic",
			expr:   "arctan(x^2)",
			points: []float64{-0.8, -0.3, 0.2, 0.7},
		},
		{
			name:   "cubic",
			expr:   "arctan(x^3)",
			points: []float64{-0.7, -0.2, 0.3, 0.8},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", 3*time.Second)
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary polynomial arctan primitive", tc.expr, got)
			}
			for _, want := range []string{"arctan", "log"} {
				if !strings.Contains(got, want) {
					t.Fatalf("primitive for %q = %q, missing %q", tc.expr, got, want)
				}
			}
			if containsExposedInternalVar(got, "x") || strings.Contains(got, "∫") || strings.Contains(got, "Integral") {
				t.Fatalf("primitive for %q is unresolved/internal: %q", tc.expr, got)
			}
			if !trigFDmatchesAtPoints(t, got, tc.expr, tc.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically: %q", tc.expr, got)
			}
		})
	}
}
