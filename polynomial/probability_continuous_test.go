package polynomial

import (
	"strings"
	"testing"
)

func TestContinuousUniformAndExponentialData(t *testing.T) {
	uniform, err := ContinuousUniformDataString("2", "10")
	if err != nil {
		t.Fatalf("ContinuousUniformDataString returned error: %v", err)
	}
	for _, want := range []string{"distribution = Uniform(2, 10)", "pdf = 1/(8)", "mean = 6", "variance = 16/3", "quantile = 2 + 8*u"} {
		if !strings.Contains(uniform, want) {
			t.Fatalf("expected %q in %q", want, uniform)
		}
	}
	q, err := ContinuousUniformQuantileString("2", "10", "9/10")
	if err != nil {
		t.Fatalf("ContinuousUniformQuantileString returned error: %v", err)
	}
	if q != "46/5" {
		t.Fatalf("uniform quantile = %q, want 46/5", q)
	}

	exp, err := ExponentialDataString("2/3")
	if err != nil {
		t.Fatalf("ExponentialDataString returned error: %v", err)
	}
	for _, want := range []string{"distribution = Exponential(2/3)", "mean = 3/2", "variance = 9/4", "memoryless = true"} {
		if !strings.Contains(exp, want) {
			t.Fatalf("expected %q in %q", want, exp)
		}
	}
}

func TestGammaNormalChiSquareAndCLTData(t *testing.T) {
	gamma, err := GammaIntegerDataString("3", "2")
	if err != nil {
		t.Fatalf("GammaIntegerDataString returned error: %v", err)
	}
	for _, want := range []string{"distribution = Gamma(3, 2)", "pdf = 4*y^2*exp(-2*y)", "mean = 3/2", "variance = 3/4"} {
		if !strings.Contains(gamma, want) {
			t.Fatalf("expected %q in %q", want, gamma)
		}
	}

	normal, err := NormalDataString("102", "8/5")
	if err != nil {
		t.Fatalf("NormalDataString returned error: %v", err)
	}
	for _, want := range []string{"distribution = Normal(102, 64/25)", "standardization = z = (x - 102)/(8/5)", "quantile = 102 + 8/5*z_u"} {
		if !strings.Contains(normal, want) {
			t.Fatalf("expected %q in %q", want, normal)
		}
	}

	chi, err := ChiSquareDataString("10")
	if err != nil {
		t.Fatalf("ChiSquareDataString returned error: %v", err)
	}
	for _, want := range []string{"distribution = ChiSquare(10)", "gamma_relation = Gamma(5, 1/2)", "mean = 10", "variance = 20"} {
		if !strings.Contains(chi, want) {
			t.Fatalf("expected %q in %q", want, chi)
		}
	}

	clt, err := CLTDataString("90", "2", "3")
	if err != nil {
		t.Fatalf("CLTDataString returned error: %v", err)
	}
	for _, want := range []string{"sample_mean_approx = Normal(2, 1/30)", "sum_approx = Normal(180, 270)"} {
		if !strings.Contains(clt, want) {
			t.Fatalf("expected %q in %q", want, clt)
		}
	}
}

func TestExponentialMemorylessAndMinimum(t *testing.T) {
	mem, err := ExponentialMemorylessDataString("3", "2", "5")
	if err != nil {
		t.Fatalf("ExponentialMemorylessDataString returned error: %v", err)
	}
	if !strings.Contains(mem, "P(X>s+t | X>s) = exp(-3*(5))") || !strings.Contains(mem, "memoryless = true") {
		t.Fatalf("unexpected memoryless output: %q", mem)
	}

	minimum, err := ExponentialMinimumDataString("[1, 2/3, 1/3]")
	if err != nil {
		t.Fatalf("ExponentialMinimumDataString returned error: %v", err)
	}
	for _, want := range []string{"minimum_distribution = Exponential(2)", "survival = exp(-(2)*t)", "mean = 1/2"} {
		if !strings.Contains(minimum, want) {
			t.Fatalf("expected %q in %q", want, minimum)
		}
	}
}
