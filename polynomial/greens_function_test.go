package polynomial

import (
	"strings"
	"testing"
)

func TestGreensFunctionString_DirichletPoisson(t *testing.T) {
	got, err := GreensFunctionString("diff(y(x), x, 2)", "[dirichlet, dirichlet]", "x", "0", "1")
	if err != nil {
		t.Fatalf("GreensFunctionString returned error: %v", err)
	}
	for _, want := range []string{
		"family = constant coefficient",
		"phi(x) = x",
		"psi(x) = 1 - x",
		"wronskian_constant = -1",
		"solution_template = y(x) = int(G(x, t)*f(t), t, 0, 1)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Green output to contain %q, got %q", want, got)
		}
	}

	left := extractGreenBranch(t, got, "green_left = ")
	assertGreenEquivalent(t, left, "t*(1-x)", "x")

	right := extractGreenBranch(t, got, "green_right = ")
	assertGreenEquivalent(t, right, "x*(1-t)", "x")
}

func TestGreensFunctionString_HelmholtzDirichlet(t *testing.T) {
	got, err := GreensFunctionString("diff(y(x), x, 2) + 4*y(x)", "[dirichlet, dirichlet]", "x", "0", "1")
	if err != nil {
		t.Fatalf("GreensFunctionString returned error: %v", err)
	}
	for _, want := range []string{
		"family = constant coefficient",
		"normalized_equation = y'' + (4)*y = 0",
		"phi(x) = sin((2)*(x))/(2)",
		"psi(x) = sin((2)*(1 - x))/(2)",
		"wronskian_constant = -(sin((2)*(1))/(2))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Helmholtz Green output to contain %q, got %q", want, got)
		}
	}
}

func TestGreensFunctionString_FormalVariableCoefficientKernel(t *testing.T) {
	got, err := GreensFunctionString("diff((1+x)*diff(y(x), x), x) - x*y(x)", "[dirichlet, neumann]", "x", "0", "1")
	if err != nil {
		t.Fatalf("GreensFunctionString returned error: %v", err)
	}
	for _, want := range []string{
		"left_solution = phi(t), where phi solves L[phi] = 0 with phi(0) = 0, phi'(0) = 1",
		"right_solution = psi(t), where psi solves L[psi] = 0 with psi(1) = 1, psi'(1) = 0",
		"wronskian_constant = k = (t+1)*(phi(t)*psi'(t) - psi(t)*phi'(t))",
		"green_left = -(psi(x)*phi(t))/k for 0 <= t <= x",
		"green_right = -(phi(x)*psi(t))/k for x <= t <= 1",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected formal Green output to contain %q, got %q", want, got)
		}
	}
}

func TestGreensFunctionString_RejectsNonDivergenceForm(t *testing.T) {
	_, err := GreensFunctionString("diff(y(x), x, 2) + x*diff(y(x), x)", "[dirichlet, dirichlet]", "x", "0", "1")
	if err == nil || !strings.Contains(err.Error(), "divergence form") {
		t.Fatalf("expected non-divergence operator rejection, got %v", err)
	}
}

func extractGreenBranch(t *testing.T, output, prefix string) string {
	t.Helper()
	for _, line := range strings.Split(output, "\n") {
		if strings.HasPrefix(line, prefix) {
			rest := strings.TrimPrefix(line, prefix)
			if idx := strings.Index(rest, " for "); idx >= 0 {
				return strings.TrimSpace(rest[:idx])
			}
			return strings.TrimSpace(rest)
		}
	}
	t.Fatalf("missing line with prefix %q in %q", prefix, output)
	return ""
}

func assertGreenEquivalent(t *testing.T, got, want, variable string) {
	t.Helper()
	diff, err := subtractStandaloneStrings(got, want, variable)
	if err != nil {
		t.Fatalf("failed to compare %q and %q: %v", got, want, err)
	}
	if strings.TrimSpace(diff) != "0" {
		t.Fatalf("expressions not equivalent: got %q, want %q, diff %q", got, want, diff)
	}
}
