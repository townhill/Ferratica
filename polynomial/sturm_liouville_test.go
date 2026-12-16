package polynomial

import (
	"strings"
	"testing"
)

func TestSturmLiouvilleSolveString_Legendre(t *testing.T) {
	got, err := SturmLiouvilleSolveString(
		"-(diff((1-x^2)*diff(y(x), x), x))",
		"1",
		"[regular, regular]",
		"x",
		"-1",
		"1",
	)
	if err != nil {
		t.Fatalf("SturmLiouvilleSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Legendre",
		"eigenvalues = n*(n+1)",
		"normalization = int(P_n(x)^2, x, -1, 1) = 2/(2*n+1)",
		"suggested_expansion = fourier_legendre(f, x, N)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}

func TestSturmLiouvilleSolveString_FourierBessel(t *testing.T) {
	got, err := SturmLiouvilleSolveString(
		"-(diff(x*diff(y(x), x), x)) + (nu^2/x)*y(x)",
		"x",
		"[regular, dirichlet]",
		"x",
		"0",
		"1",
	)
	if err != nil {
		t.Fatalf("SturmLiouvilleSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Fourier-Bessel",
		"order = nu",
		"eigenvalues = (besselj_zero(nu, n)/(1))^2",
		"suggested_expansion = fourier_bessel(f, x, N, nu)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}

func TestFourierLegendreString_PolynomialClosure(t *testing.T) {
	got, err := FourierLegendreString("x^2", "x", "2")
	if err != nil {
		t.Fatalf("FourierLegendreString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Fourier-Legendre",
		"coeff_0 = 1/3",
		"coeff_1 = 0",
		"coeff_2 = 2/3",
		"partial_sum_2 = x^2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}

func TestOrthogonalExpandString_BesselFormula(t *testing.T) {
	got, err := OrthogonalExpandString("exp(x)", "bessel(0)", "x", "0", "1", "2")
	if err != nil {
		t.Fatalf("OrthogonalExpandString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Fourier-Bessel",
		"basis_1 = BesselJ(0, ((besselj_zero(0, 1))/(1))*x)",
		"coeff_1_formula = ((2)/((1^2/2)*BesselJ(1, besselj_zero(0, 1))^2))*defint(x*(exp(x))*(BesselJ(0, ((besselj_zero(0, 1))/(1))*x)), x, 0, 1)",
		"partial_sum_2 =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}
