package polynomial

import (
	"strings"
	"testing"
)

func TestFourierSeriesString_Constant(t *testing.T) {
	got, err := FourierSeriesString("1", "t", "3")
	if err != nil {
		t.Fatalf("FourierSeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"period = 2*pi",
		"a_0 = 2",
		"a_1 = 0",
		"b_1 = 0",
		"partial_sum_3 = 1",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Fourier series output to contain %q, got %q", want, got)
		}
	}
}

func TestFourierSeriesString_Cosine(t *testing.T) {
	got, err := FourierSeriesString("cos(t)", "t", "2")
	if err != nil {
		t.Fatalf("FourierSeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"a_0 = 0",
		"a_1 = 1",
		"b_1 = 0",
		"partial_sum_2 = cos(t)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected cosine series output to contain %q, got %q", want, got)
		}
	}
}

func TestFourierConvolutionString_Gaussian(t *testing.T) {
	got, err := FourierConvolutionString("exp(-t^2)", "exp(-t^2)", "t")
	if err != nil {
		t.Fatalf("FourierConvolutionString returned error: %v", err)
	}
	for _, want := range []string{
		"convolution = int(",
		"left_transform = sqrt(pi/(1))*exp(-(w^2)/(4*(1)))",
		"right_transform = sqrt(pi/(1))*exp(-(w^2)/(4*(1)))",
		"transform_product = pi*exp((-1/2)*w^2)",
		"closed_form =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Fourier convolution output to contain %q, got %q", want, got)
		}
	}
	if strings.Contains(got, "tan(") {
		t.Fatalf("expected Gaussian convolution closed form to stay in the time variable, got %q", got)
	}
}

func TestFourierPDESolveString_Wave(t *testing.T) {
	got, err := FourierPDESolveString("wave", "a", "f(x)", "x", "t", "g(x)")
	if err != nil {
		t.Fatalf("FourierPDESolveString wave returned error: %v", err)
	}
	for _, want := range []string{
		"problem = whole-line wave equation",
		"equation = u_tt = (a^2)*u_xx",
		"solution = (1/2)*((f(x+a*t)) + (f(x-a*t))) + (1/(2*(a)))*int(g(xi), xi, x - (a)*t, x + (a)*t)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected wave PDE output to contain %q, got %q", want, got)
		}
	}
}

func TestFourierPDESolveString_Heat(t *testing.T) {
	got, err := FourierPDESolveString("heat", "a", "f(x)", "x", "t")
	if err != nil {
		t.Fatalf("FourierPDESolveString heat returned error: %v", err)
	}
	for _, want := range []string{
		"problem = whole-line heat equation",
		"equation = u_t = (a^2)*u_xx",
		"solution = (1/(2*(a)*sqrt(pi*t)))*int((f(tau))*(exp(-((x - tau)^2)/(4*(a^2)*t))), tau, -inf, inf)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected heat PDE output to contain %q, got %q", want, got)
		}
	}
}
