package polynomial

import (
	"strings"
	"testing"
)

func TestCauchyPrincipalValueString(t *testing.T) {
	got, err := CauchyPrincipalValueString("z0", "z0")
	if err != nil {
		t.Fatalf("CauchyPrincipalValueString returned error: %v", err)
	}
	for _, want := range []string{
		"principal_value = pv_cauchy(zeta, zeta, z0)",
		"half_trace_identity = (1/(2*pi*i))*pv_cauchy(zeta, zeta, z0) = F(z0^-) - (1/2)*(z0) = F(z0^+) + (1/2)*(z0)",
		"full_trace_identity = (1/(pi*i))*pv_cauchy(zeta, zeta, z0) = G(z0^-) - (z0) = G(z0^+) + (z0)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestCauchyJumpString(t *testing.T) {
	got, err := CauchyJumpString("z0", "z0")
	if err != nil {
		t.Fatalf("CauchyJumpString returned error: %v", err)
	}
	for _, want := range []string{
		"cauchy_transform(z) = (1/(2*pi*i))*cauchy_contour(zeta, zeta, z)",
		"inside_trace = (1/2)*(z0) + (1/(2*pi*i))*pv_cauchy(zeta, zeta, z0)",
		"outside_trace = (-1/2)*(z0) + (1/(2*pi*i))*pv_cauchy(zeta, zeta, z0)",
		"jump = z0",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestCauchySingularSolveString(t *testing.T) {
	got, err := CauchySingularSolveString("z0", "z0")
	if err != nil {
		t.Fatalf("CauchySingularSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"equation = (1/(pi*i))*pv_cauchy(f(zeta), zeta, z0) = z0",
		"solution = (1/(pi*i))*pv_cauchy(zeta, zeta, z0)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestPoincareBertrandString(t *testing.T) {
	got, err := PoincareBertrandString("z0", "z0")
	if err != nil {
		t.Fatalf("PoincareBertrandString returned error: %v", err)
	}
	for _, want := range []string{
		"g(tau) = (1/(2*pi*i))*pv_cauchy(zeta, zeta, tau)",
		"h(z0) = (1/(2*pi*i))*pv_cauchy(g(tau), tau, z0)",
		"composition = (1/4)*(z0)",
		"nested_identity = (1/((2*pi*i)^2))*pb_cauchy(zeta, zeta, tau, z0) = (1/4)*(z0)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestCauchyLinearSolveString(t *testing.T) {
	got, err := CauchyLinearSolveString("z", "1", "2", "z")
	if err != nil {
		t.Fatalf("CauchyLinearSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"equation = z = (1)*f(z) + (2/(pi*i))*pv_cauchy(f(z0), z0, z)",
		"nonsingularity_condition = 3 != 0",
		"solution = (1/(3))*(z) - (2/(pi*i*(3)))*pv_cauchy(z0, z0, z)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestDoubleLayerJumpString(t *testing.T) {
	got, err := DoubleLayerJumpString("z0", "z0")
	if err != nil {
		t.Fatalf("DoubleLayerJumpString returned error: %v", err)
	}
	for _, want := range []string{
		"boundary_principal_value = double_layer_pv(zeta, zeta, z0)",
		"inside_limit = double_layer_pv(zeta, zeta, z0) + pi*(z0)",
		"outside_limit = double_layer_pv(zeta, zeta, z0) - pi*(z0)",
		"jump = 2*pi*(z0)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}

func TestDoubleLayerDirichletString(t *testing.T) {
	got, err := DoubleLayerDirichletString("1", "z0")
	if err != nil {
		t.Fatalf("DoubleLayerDirichletString returned error: %v", err)
	}
	for _, want := range []string{
		"kernel = K(zeta, z0) = d_n(log(abs(zeta - z0))) = -cos(theta)/abs(zeta - z0)",
		"fredholm_equation = f(z0) = 2*(1) + (1/pi)*double_layer_contour(f(zeta), zeta, z0)",
		"uniqueness_principle = if the homogeneous Fredholm equation has only f = 0, then the nonhomogeneous Dirichlet problem has a unique solution",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in %q", want, got)
		}
	}
}
