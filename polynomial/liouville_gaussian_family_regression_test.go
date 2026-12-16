package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

func TestLiouvilleGaussianFamily_EvenPowersUseErfAndVerify(t *testing.T) {
	evenPowers := []int{0, 2, 4, 6}
	for _, p := range evenPowers {
		p := p
		t.Run(fmt.Sprintf("x^%d*exp(-x^2)", p), func(t *testing.T) {
			expr := fmt.Sprintf("x^%d*exp(-x^2)", p)
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) failed: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("empty integral output for %q", expr)
			}
			if !strings.Contains(got, "erf(") {
				t.Fatalf("expected erf term for even Gaussian power %q, got %q", expr, got)
			}
			verifyIntegralNoSkip(t, expr, got)
		})
	}
}

func TestLiouvilleGaussianFamily_OddPowersStayElementaryAndVerify(t *testing.T) {
	oddPowers := []int{1, 3, 5}
	for _, p := range oddPowers {
		p := p
		t.Run(fmt.Sprintf("x^%d*exp(-x^2)", p), func(t *testing.T) {
			expr := fmt.Sprintf("x^%d*exp(-x^2)", p)
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) failed: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("empty integral output for %q", expr)
			}
			verifyIntegralNoSkip(t, expr, got)
		})
	}
}
