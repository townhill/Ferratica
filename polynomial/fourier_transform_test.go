package polynomial

import (
	"strings"
	"testing"
)

func TestFourierString_Gaussian(t *testing.T) {
	got, err := FourierString("exp(-t^2)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString Gaussian returned error: %v", err)
	}
	for _, want := range []string{"sqrt(pi/(1))", "exp(-(w^2)/(4*(1)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Gaussian Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestFourierString_CausalExponential(t *testing.T) {
	got, err := FourierString("u(t)*exp(-2*t)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString causal exponential returned error: %v", err)
	}
	if got != "1/((2) + i*w)" {
		t.Fatalf("FourierString causal exponential = %q, want %q", got, "1/((2) + i*w)")
	}
}

func TestFourierString_AbstractAffine(t *testing.T) {
	got, err := FourierString("y(2*t-3)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString abstract affine returned error: %v", err)
	}
	for _, want := range []string{"exp(i*((-3)/(2))*w)", "(1/abs(2))", "F_y((w)/(2))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected abstract affine Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestFourierString_Derivative(t *testing.T) {
	got, err := FourierString("diff(y(t), t)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString derivative returned error: %v", err)
	}
	if !strings.Contains(got, "F_y(w)") {
		t.Fatalf("expected derivative Fourier transform to contain %q, got %q", "F_y(w)", got)
	}
	if !strings.Contains(got, "i*w") && !strings.Contains(got, "(0+1i)*w") {
		t.Fatalf("expected derivative Fourier transform to contain an imaginary frequency factor, got %q", got)
	}
}

func TestInverseFourierString_Gaussian(t *testing.T) {
	got, err := InverseFourierString("exp(-w^2)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString Gaussian returned error: %v", err)
	}
	for _, want := range []string{"1/(2*sqrt(pi*(1)))", "exp(-(t^2)/(4*(1)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected inverse Gaussian Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestInverseFourierString_GaussianConstantFactorStaysInTimeVariable(t *testing.T) {
	got, err := InverseFourierString("pi*exp((-1/2)*w^2)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString scaled Gaussian returned error: %v", err)
	}
	if strings.Contains(got, "tan(") {
		t.Fatalf("expected scaled Gaussian inverse Fourier transform to stay in t, got %q", got)
	}
	for _, want := range []string{"sqrt(pi", "exp(-((t^2))/2)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected scaled Gaussian inverse Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestInverseFourierString_Lorentzian(t *testing.T) {
	got, err := InverseFourierString("4/(w^2+4)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString Lorentzian returned error: %v", err)
	}
	if got != "exp(-(2)*abs(t))" {
		t.Fatalf("InverseFourierString Lorentzian = %q, want %q", got, "exp(-(2)*abs(t))")
	}
}

func TestInverseFourierString_CausalPole(t *testing.T) {
	got, err := InverseFourierString("1/(2+i*w)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString causal pole returned error: %v", err)
	}
	if got != "u(t)*exp(-(2)*t)" {
		t.Fatalf("InverseFourierString causal pole = %q, want %q", got, "u(t)*exp(-(2)*t)")
	}
}

func TestInverseFourierString_ProductRule(t *testing.T) {
	got, err := InverseFourierString("F_y(w)*F_z(w)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString product rule returned error: %v", err)
	}
	for _, want := range []string{"(1/(2*pi))", "conv(y(tau), z(t), tau, t)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected inverse product rule to contain %q, got %q", want, got)
		}
	}
}

func TestInverseFourierMethodString_ResidueLorentzian(t *testing.T) {
	got, err := InverseFourierMethodString("4/(w^2+4)", "w", "t", "residue")
	if err != nil {
		t.Fatalf("InverseFourierMethodString Lorentzian returned error: %v", err)
	}
	if got != "exp(-(2)*abs(t))" {
		t.Fatalf("InverseFourierMethodString Lorentzian = %q, want %q", got, "exp(-(2)*abs(t))")
	}
}

func TestInverseFourierMethodString_ResidueCausalPole(t *testing.T) {
	got, err := InverseFourierMethodString("1/(2+i*w)", "w", "t", "residue")
	if err != nil {
		t.Fatalf("InverseFourierMethodString causal pole returned error: %v", err)
	}
	if got != "u(t)*exp(-(2)*t)" {
		t.Fatalf("InverseFourierMethodString causal pole = %q, want %q", got, "u(t)*exp(-(2)*t)")
	}
}
