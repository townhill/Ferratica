package polynomial

import "testing"

func TestVerifyByDifferentiation_ReportsSkippedState(t *testing.T) {
	ver := VerifyByDifferentiation("x", "Non-elementary integral", "x")
	if ver == nil {
		t.Fatalf("expected verification result")
	}
	if !ver.IsSkipped() {
		t.Fatalf("expected skipped verification state, got %+v", ver)
	}
	if !ver.Valid {
		t.Fatalf("compatibility invariant broken: skipped verification should remain Valid=true for existing callers")
	}
}

func TestVerifyByDifferentiation_SkipsExplicitCubicRootExpansion(t *testing.T) {
	integral := "(cbrt(1/62 + sqrt(27/119164)) + cbrt(1/62 - sqrt(27/119164)))*log((2*(cbrt(1/62 + sqrt(27/119164)) + cbrt(1/62 - sqrt(27/119164))) + 1)*x + 3*(cbrt(1/62 + sqrt(27/119164)) + cbrt(1/62 - sqrt(27/119164)))) + ((-1 + sqrt(-3))/2*cbrt(1/62 + sqrt(27/119164)) + (-1 - sqrt(-3))/2*cbrt(1/62 - sqrt(27/119164)))*log((2*((-1 + sqrt(-3))/2*cbrt(1/62 + sqrt(27/119164)) + (-1 - sqrt(-3))/2*cbrt(1/62 - sqrt(27/119164))) + 1)*x + 3*((-1 + sqrt(-3))/2*cbrt(1/62 + sqrt(27/119164)) + (-1 - sqrt(-3))/2*cbrt(1/62 - sqrt(27/119164))))"
	ver := VerifyByDifferentiation("1/(x^3+x+1)", integral, "x")
	if ver == nil {
		t.Fatalf("expected verification result")
	}
	if !ver.IsSkipped() {
		t.Fatalf("expected skipped verification state, got %+v", ver)
	}
	if ver.Details == "" {
		t.Fatalf("expected skip details")
	}
}

func TestContainsUnsupportedVerificationComplexity_LongArctanLogDisplay(t *testing.T) {
	expr := "(2*sqrt(x)*sqrt(1 + x) + log(2*sqrt(x) + 2*sqrt(1 + x)) + arctan((2*x + 1)/(sqrt(3))) + arctan((4*x + 1)/(sqrt(3))) + log(1 + x + x^2) + log(1 + 2*x + x^2) + log(1 + 3*x + 3*x^2 + x^3))"
	if !containsUnsupportedVerificationComplexity(expr, "x") {
		t.Fatalf("expected complexity guard for long arctan/log display")
	}
}

func TestContainsUnsupportedVerificationComplexity_HighDegreeRadicalLogDisplay(t *testing.T) {
	expr := "log(117649*x^6 + 100842*x^5 + 36015*x^4 + 6912*x^3 + 756*x^2 + 42*x + 1 + (343*x^3 + 147*x^2 + 21*x + 1)*sqrt(x^6+4*x^5+6*x^4-12*x^3+33*x^2-16*x)) + log(823543*x^7 + 235298*x^6 + 28812*x^5 + 18816*x^4 + 594*x^3 + 77*x^2 + 7*x + 1 + (2401*x^4 + 686*x^3 + 98*x^2 + 7*x + 1)*sqrt(x^6+4*x^5+6*x^4-12*x^3+33*x^2-16*x))"
	if !containsUnsupportedVerificationComplexity(expr, "x") {
		t.Fatalf("expected complexity guard for high-degree radical/log display")
	}
}

func TestVerifyByDifferentiation_SkipsSignAndDeltaSyntax(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		integral  string
	}{
		{"sgn(x^2-1)", "x - abs(x+1) + abs(x-1)"},
		{"delta(x)", "Heaviside(x)"},
	} {
		ver := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
		if ver == nil {
			t.Fatalf("expected verification result for %+v", tc)
		}
		if !ver.IsSkipped() {
			t.Fatalf("expected skipped verification for %+v, got %+v", tc, ver)
		}
	}
}
