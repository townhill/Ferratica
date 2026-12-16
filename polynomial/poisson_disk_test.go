package polynomial

import (
	"strings"
	"testing"
)

func TestPoissonKernelDiskString(t *testing.T) {
	got, err := PoissonKernelDiskString("R", "r", "theta", "phi")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := "(R^2 - r^2)/(R^2 + r^2 - 2*R*r*cos(theta - phi))"
	if got != want {
		t.Fatalf("kernel mismatch:\n got: %s\nwant: %s", got, want)
	}
}

func TestPoissonIntegralStringBoundaryFormula(t *testing.T) {
	got, err := PoissonIntegralString("g(phi)", "R", "r", "theta", "phi")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"source = Dettman Theorem 6.2.2 and Corollary 6.2.1",
		"kernel = (R^2 - r^2)/(R^2 + r^2 - 2*R*r*cos(theta - phi))",
		"solution = u(r, theta) = (1/(2*pi))*integral_0^(2*pi) ((R^2 - r^2)*(g(phi)))/(R^2 + r^2 - 2*R*r*cos(theta - phi)) d_phi",
		"boundary_limit = lim_{r -> R-} u(r, theta) = g(theta) at continuity points",
		"normalization = (1/(2*pi))*integral_0^(2*pi) (R^2 - r^2)/(R^2 + r^2 - 2*R*r*cos(theta - phi)) d_phi = 1",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}

func TestPoissonIntegralStringConstantBoundary(t *testing.T) {
	got, err := PoissonIntegralString("c", "R", "r", "theta", "phi")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(got, "constant_boundary_solution = c") {
		t.Fatalf("constant boundary normalization not reported: %q", got)
	}
}

func TestDirichletDiskSolveStringIncludesUniqueness(t *testing.T) {
	got, err := DirichletDiskSolveString("g(phi)", "1", "rho", "tau", "phi")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"problem = disk_dirichlet",
		"uniqueness = Dettman Theorem 6.2.1",
		"domain = disk |z| < 1",
		"kernel = (1^2 - rho^2)/(1^2 + rho^2 - 2*1*rho*cos(tau - phi))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}

func TestConformalDirichletDiskString(t *testing.T) {
	got, err := ConformalDirichletDiskString("f(z)", "g(phi)", "rho", "tau", "phi")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"source = Dettman Theorem 6.2.3",
		"conformal_map = zeta = f(z)",
		"unit_disk_kernel = (1 - rho^2)/(1 + rho^2 - 2*rho*cos(tau - phi))",
		"original_solution = u(z) = U(abs(f(z)), arg(f(z)))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}

func TestGreensFunctionDiskString(t *testing.T) {
	got, err := GreensFunctionDiskString("R", "z", "z0")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"source = Dettman Theorem 6.3.5",
		"map_to_unit_disk = f(z) = R*(z - z0)/(R^2 - conjugate(z0)*z)",
		"green = G(z, z0) = -(1/(2*pi))*log(abs(R*(z - z0)/(R^2 - conjugate(z0)*z)))",
		"boundary_condition = G = 0 on |z| = R",
		"symmetry = G(z, z0) = G(z0, z)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}

func TestGreensFunctionDiskStringUnitAndCenter(t *testing.T) {
	got, err := GreensFunctionDiskString("1", "z", "0")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"map_to_unit_disk = f(z) = z/1",
		"green = G(z, 0) = -(1/(2*pi))*log(abs(z/1))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}

func TestDirichletSemidiskExampleString(t *testing.T) {
	got, err := DirichletSemidiskExampleString()
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{
		"source = Dettman Example 6.2.1",
		"map_to_unit_disk = zeta = (2*i*z + z^2 + 1)/(2*i*z - z^2 - 1)",
		"inverse_map = z = i*(zeta - 1 + sqrt(2*(1 + zeta^2)))/(1 + zeta)",
		"solution = U(rho, tau) = (1/(2*pi))*integral_{-pi/2}^{pi/2} (1 - rho^2)/(1 + rho^2 - 2*rho*cos(phi - tau)) d_phi",
		"sample_point = z = i/2 maps to zeta = 1/7, rho = 1/7, tau = 0",
		"sample_value = u(0, 1/2) = (1/(2*pi))*integral_{-pi/2}^{pi/2} (1 - (1/7)^2)/(1 + (1/7)^2 - (2/7)*cos(phi)) d_phi",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("output missing %q in %q", want, got)
		}
	}
}
