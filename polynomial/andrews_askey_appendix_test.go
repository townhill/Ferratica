package polynomial

import (
	"strings"
	"testing"
)

func TestAbelMeanString_CFiniteAlternatingExamples(t *testing.T) {
	for input, want := range map[string]string{
		"(-1)^n":       "abel_mean = 1/2",
		"(n+1)*(-1)^n": "abel_mean = 1/4",
	} {
		got, err := AbelMeanString(input, "n")
		if err != nil {
			t.Fatalf("AbelMeanString(%s) failed: %v", input, err)
		}
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output for %s:\n%s", want, input, got)
		}
		if !strings.Contains(got, "ordinary_generating_function") {
			t.Fatalf("missing recovered OGF in output:\n%s", got)
		}
	}
}

func TestCesaroMeanString_FiniteGrandiMean(t *testing.T) {
	got, err := CesaroMeanString("(-1)^n", "n", "1", "2")
	if err != nil {
		t.Fatalf("CesaroMeanString failed: %v", err)
	}
	for _, want := range []string{
		"source = Andrews-Askey Appendix B",
		"finite_cesaro_mean = 2/3",
		"formula = N!/(alpha+1)_N",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestFractionalIntegralString_NormalizedPowerLaw(t *testing.T) {
	got, err := FractionalIntegralString("t^2", "t", "1/2")
	if err != nil {
		t.Fatalf("FractionalIntegralString failed: %v", err)
	}
	for _, want := range []string{
		"source = Andrews-Askey Appendix B",
		"operator = I_1/2",
		"rule = I_alpha(t^p)",
		"t^(5/2)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestLagrangeInversionString_GeometricInverse(t *testing.T) {
	got, err := LagrangeInversionString("1+x", "x", "x", "y", "4")
	if err != nil {
		t.Fatalf("LagrangeInversionString failed: %v", err)
	}
	for _, want := range []string{
		"source = Andrews-Askey Appendix E",
		"functional_equation = x = y*(1+x)",
		"coefficient_rule",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
	for _, want := range []string{"y", "y^2", "y^3", "y^4"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected expansion term %q in output:\n%s", want, got)
		}
	}
}

func TestInfiniteProductDataString(t *testing.T) {
	got, err := InfiniteProductDataString("1/n^2", "n")
	if err != nil {
		t.Fatalf("InfiniteProductDataString failed: %v", err)
	}
	for _, want := range []string{
		"Theorems A.1.2-A.1.5",
		"sum log(1 + a_n)",
		"product converges absolutely iff sum a_n converges absolutely",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}
