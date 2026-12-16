package polynomial

import (
	"strings"
	"testing"
)

func TestVolterraSolveString_SecondKindExample(t *testing.T) {
	got, err := VolterraSolveString("-tau", "1", "t")
	if err != nil {
		t.Fatalf("VolterraSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"kind = second",
		"transform_solution = U(s) =",
		"s^2 + 1",
		"solution = cos(",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Volterra second-kind output to contain %q, got %q", want, got)
		}
	}
}

func TestVolterraSolveString_FirstKindFormal(t *testing.T) {
	got, err := VolterraSolveString("exp(-tau)", "f(t)", "t", "first")
	if err != nil {
		t.Fatalf("VolterraSolveString first-kind returned error: %v", err)
	}
	for _, want := range []string{
		"kind = first",
		"laplace_forcing = L_f(s)",
		"laplace_kernel = 1 / (s + 1)",
		"transform_solution = U(s) =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Volterra first-kind output to contain %q, got %q", want, got)
		}
	}
}

func TestAbelSolveString_WorkedExample(t *testing.T) {
	got, err := AbelSolveString("t", "t")
	if err != nil {
		t.Fatalf("AbelSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"alpha = 1/2",
		"transform_solution = U(s) =",
		"solution =",
		"sqrt(t)",
		"Gamma(1/2)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Abel solver output to contain %q, got %q", want, got)
		}
	}
}

func TestAbelSolveString_GeneralAlphaFormal(t *testing.T) {
	got, err := AbelSolveString("f(t)", "t", "1/3")
	if err != nil {
		t.Fatalf("AbelSolveString general alpha returned error: %v", err)
	}
	for _, want := range []string{
		"alpha = 1/3",
		"laplace_forcing = L_f(s)",
		"transform_solution = U(s) =",
		"solution =",
		"diff(",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected generalized Abel output to contain %q, got %q", want, got)
		}
	}
}

func TestWienerHopfString_GaussianExample(t *testing.T) {
	got, err := WienerHopfString("exp(-abs(t))", "sqrt(2*pi)*exp(-t^2/2)", "t")
	if err != nil {
		t.Fatalf("WienerHopfString returned error: %v", err)
	}
	for _, want := range []string{
		"solution =",
		"half_line_status = not_solved_formal_setup_only",
		"half_line_reason = certified Wiener-Hopf factorization and Hardy plus/minus split are not implemented",
		"half_line_solution_returned = false",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Wiener-Hopf output to contain %q, got %q", want, got)
		}
	}
	for key, want := range map[string]string{
		"fourier_forcing":    "2*pi*exp((-1/2)*w^2)",
		"fourier_kernel":     "(2*(1))/(((1))^2 + w^2)",
		"transform_solution": "U(w) = (w^2 + 1)*exp((-1/2)*w^2)*pi",
		"solution":           "pi/(2*(pi/sqrt(pi*2)))*(exp(-((t^2))/2)-diff(exp(-((t^2))/2), t, 2))",
	} {
		if gotLine := integralEquationOutputLine(got, key); gotLine != want {
			t.Fatalf("unexpected %s:\n got: %q\nwant: %q\nfull output:\n%s", key, gotLine, want, got)
		}
	}
	if strings.Contains(got, "half_line_solution =") || strings.Contains(got, "half_line_solution_template") || strings.Contains(got, "Q_-(w)/K_-(w)") {
		t.Fatalf("full-line Wiener-Hopf solve must not claim a certified half-line solution, got %q", got)
	}
}

func integralEquationOutputLine(output, key string) string {
	prefix := key + " = "
	for _, line := range strings.Split(output, "\n") {
		if strings.HasPrefix(line, prefix) {
			return strings.TrimSpace(strings.TrimPrefix(line, prefix))
		}
	}
	return ""
}
