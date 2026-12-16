package polynomial

import (
	"strings"
	"testing"
)

func TestDirichletBetaIntegralString(t *testing.T) {
	got, err := DirichletBetaIntegralString("a", "b", "c")
	if err != nil {
		t.Fatalf("DirichletBetaIntegralString returned error: %v", err)
	}
	for _, want := range []string{"simplex_dimension = 2", "Gamma(a)*Gamma(b)*Gamma(c)/Gamma(a + b + c)", "Re(alpha_i) > 0"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestSelbergIntegralString(t *testing.T) {
	got, err := SelbergIntegralString("2", "a", "b", "g")
	if err != nil {
		t.Fatalf("SelbergIntegralString returned error: %v", err)
	}
	for _, want := range []string{
		"Selberg integral S_n(alpha,beta,gamma)",
		"Gamma(a)*Gamma(b)*Gamma(1 + g)",
		"Gamma(a + g)*Gamma(b + g)*Gamma(1 + 2*g)",
		"Re(gamma)>-min(1/2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestSelbergIntegralStringN1ReducesToEulerBeta(t *testing.T) {
	got, err := SelbergIntegralString("1", "a", "b", "g")
	if err != nil {
		t.Fatalf("SelbergIntegralString returned error: %v", err)
	}
	for _, want := range []string{
		"value = Gamma(a)*Gamma(b)/Gamma(a + b)",
		"assumptions = Re(alpha)>0, Re(beta)>0",
		"finite_field_analog = not evaluated",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
	if strings.Contains(got, "Gamma(1 + g)/Gamma(1 + g)") {
		t.Fatalf("n=1 Selberg output should reduce to Euler beta without gamma cancellation noise:\n%s", got)
	}
}

func TestAomotoIntegralString(t *testing.T) {
	got, err := AomotoIntegralString("3", "2", "a", "b", "g")
	if err != nil {
		t.Fatalf("AomotoIntegralString returned error: %v", err)
	}
	for _, want := range []string{
		"extra_factor = prod_{i=1}^{k} x_i",
		"(a + 2*g)/(a + b + 4*g)",
		"(a + g)/(a + b + 3*g)",
		"recurrence = I_k",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	if _, err := AomotoIntegralString("2", "3", "a", "b", "g"); err == nil {
		t.Fatalf("expected k > n to be rejected")
	}
}

func TestAomotoExtensionString(t *testing.T) {
	got, err := AomotoExtensionString("4", "1", "1", "0", "a", "b", "g")
	if err != nil {
		t.Fatalf("AomotoExtensionString returned error: %v", err)
	}
	for _, want := range []string{"mixed Aomoto extension", "j = 1", "k = 1", "ell = 0", "j+k-ell <= n"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	if _, err := AomotoExtensionString("3", "2", "2", "0", "a", "b", "g"); err == nil {
		t.Fatalf("expected j+k-ell > n to be rejected")
	}
}

func TestSelbergRecurrenceAndAndersonDataStrings(t *testing.T) {
	got, err := SelbergRecurrenceDataString("2", "a", "b", "g")
	if err != nil {
		t.Fatalf("SelbergRecurrenceDataString returned error: %v", err)
	}
	for _, want := range []string{
		"Aomoto-Selberg functional equations",
		"I_k = ((alpha+(n-k)*gamma)/(alpha+beta+(2*n-k-1)*gamma))*I_{k-1}",
		"S_n(alpha+1,beta,gamma)",
		"finite_field_analog = deliberately not evaluated",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	anderson := SelbergAndersonProofDataString()
	for _, want := range []string{"Anderson continuous proof", "Dirichlet multidimensional beta integral", "finite-field character sums"} {
		if !strings.Contains(anderson, want) {
			t.Fatalf("expected %q in output:\n%s", want, anderson)
		}
	}
}

func TestSelbergLimitIntegrals(t *testing.T) {
	laguerre, err := LaguerreSelbergIntegralString("2", "1", "a", "g")
	if err != nil {
		t.Fatalf("LaguerreSelbergIntegralString returned error: %v", err)
	}
	for _, want := range []string{"Laguerre-Selberg", "(a + g)", "Gamma(a)", "Gamma(a + g)"} {
		if !strings.Contains(laguerre, want) {
			t.Fatalf("expected %q in output:\n%s", want, laguerre)
		}
	}

	mehta, err := MehtaDysonIntegralString("3", "g")
	if err != nil {
		t.Fatalf("MehtaDysonIntegralString returned error: %v", err)
	}
	for _, want := range []string{"Mehta-Dyson", "(2*pi)^(3/2)", "Gamma(1 + 3*g)"} {
		if !strings.Contains(mehta, want) {
			t.Fatalf("expected %q in output:\n%s", want, mehta)
		}
	}
}

func TestClassicalOrthogonalDiscriminantStrings(t *testing.T) {
	jacobi, err := JacobiDiscriminantString("3", "alpha", "beta")
	if err != nil {
		t.Fatalf("JacobiDiscriminantString returned error: %v", err)
	}
	for _, want := range []string{
		"Jacobi polynomial discriminant",
		"2^(6)",
		"(alpha + 2)^(1)",
		"(beta + 3)^(2)",
		"normalization_note",
	} {
		if !strings.Contains(jacobi, want) {
			t.Fatalf("expected %q in output:\n%s", want, jacobi)
		}
	}

	laguerre, err := LaguerreDiscriminantString("3", "alpha")
	if err != nil {
		t.Fatalf("LaguerreDiscriminantString returned error: %v", err)
	}
	for _, want := range []string{"Laguerre polynomial discriminant", "(2)^(2)*(alpha + 2)^(1)", "(3)^(3)*(alpha + 3)^(2)"} {
		if !strings.Contains(laguerre, want) {
			t.Fatalf("expected %q in output:\n%s", want, laguerre)
		}
	}

	hermite, err := HermiteDiscriminantString("3")
	if err != nil {
		t.Fatalf("HermiteDiscriminantString returned error: %v", err)
	}
	for _, want := range []string{"Hermite polynomial discriminant", "1/(2^(12))", "(3)^(3)"} {
		if !strings.Contains(hermite, want) {
			t.Fatalf("expected %q in output:\n%s", want, hermite)
		}
	}
}

func TestSelbergSimplexAndStieltjesStrings(t *testing.T) {
	simplex, err := SelbergSimplexIntegralString("2", "1", "a", "b", "g")
	if err != nil {
		t.Fatalf("SelbergSimplexIntegralString returned error: %v", err)
	}
	for _, want := range []string{"Selberg simplex", "Gamma(b)/Gamma(b + 1 + 2*a + 2*g)", "sum_i x_i <= 1"} {
		if !strings.Contains(simplex, want) {
			t.Fatalf("expected %q in output:\n%s", want, simplex)
		}
	}

	stieltjes, err := StieltjesJacobiEquilibriumString("3", "p", "q")
	if err != nil {
		t.Fatalf("StieltjesJacobiEquilibriumString returned error: %v", err)
	}
	for _, want := range []string{"JacobiP(n, 2*p-1, 2*q-1, 1-2*x)", "max_H_squared", "p > 0 and q > 0"} {
		if !strings.Contains(stieltjes, want) {
			t.Fatalf("expected %q in output:\n%s", want, stieltjes)
		}
	}
}

func TestSelbergNumericDomainRejection(t *testing.T) {
	if _, err := SelbergIntegralString("2", "0", "1", "0"); err == nil {
		t.Fatalf("expected alpha=0 to be rejected")
	}
	if _, err := MehtaDysonIntegralString("3", "-1"); err == nil {
		t.Fatalf("expected gamma below Mehta-Dyson convergence bound to be rejected")
	}
}
