package polynomial

import (
	"strings"
	"testing"
)

func TestFiniteFieldCharacterGaussJacobiData(t *testing.T) {
	charData, err := FiniteFieldCharacterDataString("5")
	if err != nil {
		t.Fatalf("FiniteFieldCharacterDataString failed: %v", err)
	}
	for _, want := range []string{"field = F_5", "primitive_root = 2", "multiplicative_orthogonality = verified"} {
		if !strings.Contains(charData, want) {
			t.Fatalf("character data missing %q:\n%s", want, charData)
		}
	}

	gaussIdentity, err := GaussSumDataString("5", "0", "1")
	if err != nil {
		t.Fatalf("GaussSumDataString identity failed: %v", err)
	}
	for _, want := range []string{"exact_value = -1", "zeta_5", "source = Andrews-Askey-Roy"} {
		if !strings.Contains(gaussIdentity, want) {
			t.Fatalf("identity Gauss sum missing %q:\n%s", want, gaussIdentity)
		}
	}

	gaussNontrivial, err := GaussSumDataString("5", "1", "2")
	if err != nil {
		t.Fatalf("GaussSumDataString nontrivial failed: %v", err)
	}
	for _, want := range []string{"reduction = g_j(chi_i)", "scale = conjugate(chi_1(2))", "magnitude_certificate = |g_1(chi_1)| = sqrt(5)"} {
		if !strings.Contains(gaussNontrivial, want) {
			t.Fatalf("nontrivial Gauss sum missing %q:\n%s", want, gaussNontrivial)
		}
	}

	jacobiIdentity, err := JacobiSumDataString("5", "0", "0")
	if err != nil {
		t.Fatalf("JacobiSumDataString identity failed: %v", err)
	}
	if !strings.Contains(jacobiIdentity, "exact_value = 3") {
		t.Fatalf("J(e,e) value missing:\n%s", jacobiIdentity)
	}

	jacobiMixed, err := JacobiSumDataString("5", "0", "1")
	if err != nil {
		t.Fatalf("JacobiSumDataString mixed failed: %v", err)
	}
	for _, want := range []string{"exact_value = -1", "source_note = Andrews-Askey-Roy"} {
		if !strings.Contains(jacobiMixed, want) {
			t.Fatalf("mixed Jacobi sum missing %q:\n%s", want, jacobiMixed)
		}
	}

	jacobiInverse, err := JacobiSumDataString("5", "1", "3")
	if err != nil {
		t.Fatalf("JacobiSumDataString inverse failed: %v", err)
	}
	for _, want := range []string{"product_character = chi_0", "exact_value = -chi_1(-1)"} {
		if !strings.Contains(jacobiInverse, want) {
			t.Fatalf("inverse Jacobi sum missing %q:\n%s", want, jacobiInverse)
		}
	}
}

func TestConstantTermIdentities(t *testing.T) {
	dyson, err := ConstantTermIdentityString("dyson", "3", "2")
	if err != nil {
		t.Fatalf("Dyson identity failed: %v", err)
	}
	for _, want := range []string{"Dyson constant-term identity", "exact_value = 90", "(k*n)!/(k!)^n"} {
		if !strings.Contains(dyson, want) {
			t.Fatalf("Dyson output missing %q:\n%s", want, dyson)
		}
	}

	good, err := ConstantTermIdentityString("good", "[1,2,3]")
	if err != nil {
		t.Fatalf("Good identity failed: %v", err)
	}
	for _, want := range []string{"Good's proof", "exponents = [1, 2, 3]", "exact_value = 60"} {
		if !strings.Contains(good, want) {
			t.Fatalf("Good output missing %q:\n%s", want, good)
		}
	}

	morris, err := ConstantTermIdentityString("morris", "2", "1", "1", "1")
	if err != nil {
		t.Fatalf("Morris identity failed: %v", err)
	}
	for _, want := range []string{"Morris constant-term identity", "parameters = p=1, q=1, r=1", "exact_value = 6"} {
		if !strings.Contains(morris, want) {
			t.Fatalf("Morris output missing %q:\n%s", want, morris)
		}
	}
}

func TestHasseDavenportAndFiniteFieldSelbergData(t *testing.T) {
	hd, err := HasseDavenportDataString("9", "3", "rho")
	if err != nil {
		t.Fatalf("HasseDavenportDataString failed: %v", err)
	}
	for _, want := range []string{"Hasse-Davenport relation", "base_field = F_9", "rho'=rho o Norm", "relation = -g(rho') = (-g(rho))^3"} {
		if !strings.Contains(hd, want) {
			t.Fatalf("Hasse-Davenport output missing %q:\n%s", want, hd)
		}
	}

	selberg, err := FiniteFieldSelbergDataString("5", "2", "1", "2", "1")
	if err != nil {
		t.Fatalf("FiniteFieldSelbergDataString failed: %v", err)
	}
	for _, want := range []string{"finite-field Selberg analog", "gstar(1)*gstar(2)*gstar(1)", "hypotheses_verified"} {
		if !strings.Contains(selberg, want) {
			t.Fatalf("finite-field Selberg output missing %q:\n%s", want, selberg)
		}
	}

	if _, err := FiniteFieldSelbergDataString("5", "1", "4", "1", "1"); err == nil {
		t.Fatalf("expected hypothesis failure when alpha is divisible by q-1")
	}
}
