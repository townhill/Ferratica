package polynomial

import (
	"strings"
	"testing"
)

func TestPGFCharacteristicStringPoisson(t *testing.T) {
	got, err := PGFCharacteristicString("poisson", "lambda", "0", "t")
	if err != nil {
		t.Fatalf("PGFCharacteristicString poisson error: %v", err)
	}
	for _, want := range []string{
		"model = poisson",
		"pde = Pi_t = -(lambda)*(1-s)*Pi",
		"characteristic_invariant = s",
		"particular_pgf = exp((-(lambda*(1 - s)*t)))",
		"source = M343 Book 4 lines 771-834",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestPGFCharacteristicStringSimpleBirth(t *testing.T) {
	got, err := PGFCharacteristicString("simple_birth", "beta", "2", "t")
	if err != nil {
		t.Fatalf("PGFCharacteristicString simple_birth error: %v", err)
	}
	for _, want := range []string{
		"pde = Pi_t = -(beta)*s*(1-s)*Pi_s",
		"characteristic_invariant = (s/(1-s))*exp(-(beta)*t)",
		"particular_pgf = (((s*exp((-(beta*t)))))/((1 - ((1 - exp((-(beta*t))))*s))))^2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestPGFCharacteristicStringPureDeath(t *testing.T) {
	got, err := PGFCharacteristicString("pure_death", "nu", "3", "t")
	if err != nil {
		t.Fatalf("PGFCharacteristicString pure_death error: %v", err)
	}
	for _, want := range []string{
		"pde = Pi_t = (nu)*(1-s)*Pi_s",
		"characteristic_invariant = (1-s)*exp(-(nu)*t)",
		"particular_pgf = ((1 - ((1 - s)*exp((-(nu*t))))))^3",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestPGFCharacteristicStringSimpleBirthDeath(t *testing.T) {
	got, err := PGFCharacteristicString("simple_birth_death", "3/2", "1", "4", "t")
	if err != nil {
		t.Fatalf("PGFCharacteristicString simple_birth_death error: %v", err)
	}
	for _, want := range []string{
		"model = simple_birth_death",
		"noncritical_case = beta != nu",
		"characteristic_invariant = (((1)-(3/2)*s)/(1-s))*exp(((1)-(3/2))*t)",
		"particular_pgf =",
		"source = M343 Book 4 lines 1902-1924",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestPGFCharacteristicStringImmigrationDeath(t *testing.T) {
	got, err := PGFCharacteristicString("immigration_death", "3", "2", "4", "t")
	if err != nil {
		t.Fatalf("PGFCharacteristicString immigration_death error: %v", err)
	}
	for _, want := range []string{
		"pde = (2)*(1-s)*Pi_s - Pi_t = (3)*(1-s)*Pi",
		"general_solution = Pi(s,t) = exp((3)*s/(2))*psi((1-s)*exp(-(2)*t))",
		"particular_pgf =",
		"source = M343 Book 4 lines 2170-2182",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestPGFCharacteristicStringImmigrationBirthDeath(t *testing.T) {
	got, err := PGFCharacteristicString("immigration_birth_death", "beta", "nu", "lambda", "n", "t")
	if err == nil {
		t.Fatalf("expected symbolic initial population rejection, got %s", got)
	}
	got, err = PGFCharacteristicString("immigration_birth_death", "beta", "nu", "lambda", "2", "t")
	if err != nil {
		t.Fatalf("PGFCharacteristicString immigration_birth_death error: %v", err)
	}
	for _, want := range []string{
		"model = immigration_birth_death",
		"pde = (1-s)*((nu)-(beta)*s)*Pi_s - Pi_t = (lambda)*(1-s)*Pi",
		"where_I = I = (((nu)-(beta)*s)/(1-s))*exp(((nu)-(beta))*t)",
		"general_solution = Pi(s,t) = ((nu)-(beta)*s)^(-lambda / beta)*psi(I)",
		"particular_solution_template =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}

	if _, err := PGFCharacteristicString("immigration_birth_death", "1", "1", "lambda", "2", "t"); err == nil {
		t.Fatalf("expected critical immigration-birth-death case to be rejected")
	}
}
