package polynomial

import (
	"strings"
	"testing"
)

func TestFrobeniusSolveString_OrdinaryPoint(t *testing.T) {
	got, err := FrobeniusSolveString("diff(y(x), x, 2) + y(x)", "y", "x", "0", "5")
	if err != nil {
		t.Fatalf("FrobeniusSolveString ordinary-point case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = ordinary point",
		"radius_lower_bound = infinity",
		"recurrence = (n+2)(n+1)a_(n+2)",
		"basis_1 = 1 - 1/2*x^2 + 1/24*x^4",
		"basis_2 = x - 1/6*x^3 + 1/120*x^5",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected ordinary-point output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_OrdinaryPointInhomogeneousForcing(t *testing.T) {
	got, err := FrobeniusSolveString("-diff(y(x),x,2)-3*x*diff(y(x),x)+2*y(x)-exp(3*x)", "y", "x", "0", "5")
	if err != nil {
		t.Fatalf("FrobeniusSolveString inhomogeneous ordinary-point case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = ordinary point",
		"normalized_p = 3*x",
		"normalized_q = -2",
		"normalized_forcing = -exp(3*x)",
		"forcing_series = -1 - 3*x - 9/2*x^2 - 9/2*x^3",
		"recurrence = (n+2)(n+1)a_(n+2) + sum_{k=0}^n p_(n-k)*(k+1)*a_(k+1) + sum_{k=0}^n q_(n-k)*a_k = r_n",
		"particular_series = -1/2*x^2 - 1/2*x^3 - 5/24*x^4 - 1/20*x^5",
		"general_local_solution = C1*(",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected inhomogeneous ordinary-point output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_OrdinaryPointPolynomialForcing(t *testing.T) {
	got, err := ODESeriesString("diff(y(x),x,2)+y(x)-x", "y", "x", "0", "5")
	if err != nil {
		t.Fatalf("ODESeriesString polynomial forcing case returned error: %v", err)
	}
	for _, want := range []string{
		"normalized_forcing = x",
		"forcing_series = x",
		"particular_series = 1/6*x^3 - 1/120*x^5",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected polynomial-forcing output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_OrdinaryPointTrigForcing(t *testing.T) {
	got, err := ODESeriesString("diff(y(x),x,2)+y(x)-sin(x)", "y", "x", "0", "5")
	if err != nil {
		t.Fatalf("ODESeriesString trig forcing case returned error: %v", err)
	}
	for _, want := range []string{
		"normalized_forcing = sin(x)",
		"forcing_series = x - 1/6*x^3 + 1/120*x^5",
		"particular_series = 1/6*x^3 - 1/60*x^5",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected trig-forcing output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_OrdinaryPointLogTrigProductForcing(t *testing.T) {
	got, err := ODESeriesString("diff(y(x),x,2)-log(1+x)*cos(x)", "y", "x", "0", "5")
	if err != nil {
		t.Fatalf("ODESeriesString log-trig product forcing case returned error: %v", err)
	}
	for _, want := range []string{
		"normalized_forcing = ",
		"forcing_series = x - 1/2*x^2 - 1/6*x^3 + 3/40*x^5",
		"particular_series = 1/6*x^3 - 1/24*x^4 - 1/120*x^5",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected log-trig-product forcing output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_OrdinaryPointNonAffineExpForcing(t *testing.T) {
	got, err := ODESeriesString("diff(y(x),x,2)-exp(x^2)", "y", "x", "0", "5")
	if err != nil {
		t.Fatalf("ODESeriesString non-affine exp forcing case returned error: %v", err)
	}
	for _, want := range []string{
		"normalized_forcing = exp(x^2)",
		"forcing_series = 1 + x^2 + 1/2*x^4",
		"particular_series = 1/2*x^2 + 1/12*x^4",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected non-affine-exp forcing output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_RegularSingularDistinctRoots(t *testing.T) {
	got, err := FrobeniusSolveString("x^2*diff(y(x), x, 2) - x*diff(y(x), x) - 3*y(x)", "y", "x", "0", "4")
	if err != nil {
		t.Fatalf("FrobeniusSolveString Euler-Cauchy case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = regular singular point",
		"indicial = r^2 - 2*r - 3",
		"roots = [3, -1]",
		"log_term = not indicated",
		"basis_1 = x^3",
		"basis_2 = (-1/4)*(1/(x))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected regular-singular output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_RegularSingularInhomogeneousAnalyticForcing(t *testing.T) {
	got, err := FrobeniusSolveString("x^2*diff(y(x), x, 2) + x*diff(y(x), x) - y(x) - x^2", "y", "x", "0", "4")
	if err != nil {
		t.Fatalf("FrobeniusSolveString regular-singular forced case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = regular singular point",
		"normalized_forcing = 1",
		"regular_singular_rhs_series = x^2",
		"particular_recurrence = (n*(n-1)+b_0*n+c_0)*a_n",
		"particular_series = 1/3*x^2",
		"general_local_solution = C1*(",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected regular-singular forced output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_RegularSingularInhomogeneousLaurentForcing(t *testing.T) {
	got, err := FrobeniusSolveString("x^2*diff(y(x), x, 2) + x*diff(y(x), x) - y(x) - x", "y", "x", "0", "4")
	if err != nil {
		t.Fatalf("FrobeniusSolveString regular-singular Laurent-forced case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = regular singular point",
		"normalized_forcing = 1 / x",
		"forcing_series = 1/(x)",
		"regular_singular_rhs_series = x",
		"particular_series = unavailable (resonance at n=1 requires logarithmic/compatibility handling)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected regular-singular Laurent-forced output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_RepeatedRootLogBranch(t *testing.T) {
	got, err := FrobeniusSolveString("x^2*diff(y(x), x, 2) - x*diff(y(x), x) + y(x)", "y", "x", "0", "4")
	if err != nil {
		t.Fatalf("FrobeniusSolveString repeated-root case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = regular singular point",
		"roots = [1, 1]",
		"log_term = forced",
		"basis_1 = x",
		"basis_2 = x*log(x)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected repeated-root output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_BesselParameterDependent(t *testing.T) {
	got, err := FrobeniusSolveString("x^2*diff(y(x), x, 2) + x*diff(y(x), x) + (x^2 - nu^2)*y(x)", "y", "x", "0", "4")
	if err != nil {
		t.Fatalf("FrobeniusSolveString Bessel-style case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = regular singular point",
		"indicial = r^2 - nu^2",
		"log_term = parameter-dependent",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Bessel-style output to contain %q, got %q", want, got)
		}
	}
}

func TestFrobeniusSolveString_IrregularSingularPoint(t *testing.T) {
	got, err := FrobeniusSolveString("x^3*diff(y(x), x, 2) + y(x)", "y", "x", "0", "4")
	if err != nil {
		t.Fatalf("FrobeniusSolveString irregular-singular case returned error: %v", err)
	}
	for _, want := range []string{
		"classification = irregular singular point",
		"frobenius = unavailable",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected irregular-singular output to contain %q, got %q", want, got)
		}
	}
}
