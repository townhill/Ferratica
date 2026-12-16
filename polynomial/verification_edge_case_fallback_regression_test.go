package polynomial

import "testing"

func TestVerifyByDifferentiation_NestedRadicalK52BFamily(t *testing.T) {
	integrand := "1/sqrt(x + sqrt(x))"
	integral := "2*sqrt(sqrt(x))*sqrt(1+sqrt(x))-2*arcsinh(sqrt(sqrt(x)))"
	ver := VerifyByDifferentiation(integrand, integral, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("expected nested-radical verification to succeed, got %+v", ver)
	}
}

func TestVerifyByDifferentiation_NestedRadicalMonomialK52BFamily(t *testing.T) {
	integrand := "x/sqrt(x + sqrt(x))"
	integral, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	ver := VerifyByDifferentiation(integrand, integral, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("expected nested-radical monomial verification to succeed, got integral=%q ver=%+v", integral, ver)
	}
}

func TestDifferentiateString_FallsBackForDependentArctanTower(t *testing.T) {
	integral := "((-1/3)*x)/(x^3 - 1) + (1/9)*log((16/3)*x^2 + (16/3)*x + 16/3) + (-4/9)/sqrt(3)*arctan(((-2)*x - 1)/sqrt(3)) + (2/9)/sqrt(3)*arctan((2*x + 1)/sqrt(3)) - (2/9)*log(x - 1)"
	got, err := DifferentiateString(integral, "x")
	if err != nil {
		t.Fatalf("DifferentiateString fallback failed: %v", err)
	}
	ver := VerifyByDifferentiation("1/(x^6 - 2*x^3 + 1)", integral, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("expected perfect-square denominator verification to succeed, got %+v", ver)
	}
	if got == "" {
		t.Fatal("expected non-empty differentiated output from fallback path")
	}
}

func TestVerifyByDifferentiation_ErfSquareFallback(t *testing.T) {
	integrand := "4/sqrt(pi)*exp(-x^2)*erf(x)"
	integral := "((4)/(sqrt(pi)))*((1/4)*sqrt(pi)*erf(x)^2)"
	ver := VerifyByDifferentiation(integrand, integral, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("expected erf-square verification to succeed, got %+v", ver)
	}
}
