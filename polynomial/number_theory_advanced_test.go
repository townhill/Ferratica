package polynomial

import (
	"strings"
	"testing"
)

func TestAdvancedNumberTheoryContinuedFractions(t *testing.T) {
	got, err := ContinuedFractionString("355/113")
	if err != nil {
		t.Fatalf("ContinuedFractionString returned error: %v", err)
	}
	if got != "355/113 = [3; 7, 16]" {
		t.Fatalf("ContinuedFractionString returned %q", got)
	}

	sqrtCF, err := ContinuedFractionSqrtString("23")
	if err != nil {
		t.Fatalf("ContinuedFractionSqrtString returned error: %v", err)
	}
	want := "sqrt(23) = [4; overline(1, 3, 1, 8)]; period_length=4"
	if sqrtCF != want {
		t.Fatalf("ContinuedFractionSqrtString returned %q, want %q", sqrtCF, want)
	}
}

func TestAdvancedNumberTheoryPell(t *testing.T) {
	got, err := PellString("2", "3")
	if err != nil {
		t.Fatalf("PellString returned error: %v", err)
	}
	for _, want := range []string{
		"x^2 - 2*y^2 = 1",
		"fundamental_solution=(3, 2)",
		"solutions=[(3, 2), (17, 12), (99, 70)]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("PellString returned %q, missing %q", got, want)
		}
	}
}

func TestAdvancedNumberTheoryArithmeticFunctions(t *testing.T) {
	for name, tc := range map[string]struct {
		fn   func() (string, error)
		want string
	}{
		"prime_pi": {fn: func() (string, error) { return PrimePiString("30") }, want: "10"},
		"mu_squarefree": {fn: func() (string, error) {
			return MobiusMuString("30")
		}, want: "-1"},
		"mu_square_divisor": {fn: func() (string, error) {
			return MobiusMuString("12")
		}, want: "0"},
		"liouville": {fn: func() (string, error) {
			return LiouvilleLambdaString("12")
		}, want: "-1"},
		"arith_phi": {fn: func() (string, error) {
			return ArithmeticFunctionString("phi", "36")
		}, want: "12"},
		"arith_rad": {fn: func() (string, error) {
			return ArithmeticFunctionString("rad", "72")
		}, want: "6"},
		"mu_star_one_at_1": {fn: func() (string, error) {
			return DirichletConvolutionString("mu", "one", "1")
		}, want: "1"},
		"mu_star_one_at_12": {fn: func() (string, error) {
			return DirichletConvolutionString("mu", "one", "12")
		}, want: "0"},
		"phi_star_one": {fn: func() (string, error) {
			return DirichletConvolutionString("phi", "one", "12")
		}, want: "12"},
	} {
		got, err := tc.fn()
		if err != nil {
			t.Fatalf("%s returned error: %v", name, err)
		}
		if got != tc.want {
			t.Fatalf("%s returned %q, want %q", name, got, tc.want)
		}
	}

	mult, err := IsMultiplicativeArithmeticFunctionString("mu")
	if err != nil {
		t.Fatalf("IsMultiplicativeArithmeticFunctionString returned error: %v", err)
	}
	if !strings.Contains(mult, "true") || !strings.Contains(mult, "multiplicative") {
		t.Fatalf("IsMultiplicativeArithmeticFunctionString returned %q", mult)
	}
}

func TestAdvancedNumberTheoryDirichletCharacters(t *testing.T) {
	principalUnit, err := DirichletPrincipalCharacterString("5", "7")
	if err != nil {
		t.Fatalf("DirichletPrincipalCharacterString returned error: %v", err)
	}
	if principalUnit != "1" {
		t.Fatalf("principal character on unit returned %q, want 1", principalUnit)
	}

	principalNonUnit, err := DirichletPrincipalCharacterString("5", "10")
	if err != nil {
		t.Fatalf("DirichletPrincipalCharacterString returned error: %v", err)
	}
	if principalNonUnit != "0" {
		t.Fatalf("principal character on nonunit returned %q, want 0", principalNonUnit)
	}

	quadratic, err := DirichletCharacterString("quadratic", "5", "2")
	if err != nil {
		t.Fatalf("DirichletCharacterString returned error: %v", err)
	}
	if quadratic != "-1" {
		t.Fatalf("quadratic character returned %q, want -1", quadratic)
	}

	data, err := DirichletCharacterDataString("12")
	if err != nil {
		t.Fatalf("DirichletCharacterDataString returned error: %v", err)
	}
	for _, want := range []string{"modulus=12", "phi(q)=4", "principal"} {
		if !strings.Contains(data, want) {
			t.Fatalf("DirichletCharacterDataString returned %q, missing %q", data, want)
		}
	}

	lData, err := DirichletLDataString("principal", "12")
	if err != nil {
		t.Fatalf("DirichletLDataString returned error: %v", err)
	}
	for _, want := range []string{"zeta(s)", "(1-2^(-s))", "(1-3^(-s))"} {
		if !strings.Contains(lData, want) {
			t.Fatalf("DirichletLDataString returned %q, missing %q", lData, want)
		}
	}
}
