package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_ChebyshevHypergeometricFallback(t *testing.T) {
	testCases := []struct {
		expr string
	}{
		{"x*(1+x^3)^(1/4)"},
		{"sqrt(1+x^3)"},
	}

	for _, tc := range testCases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want hypergeometric fallback", tc.expr, got)
			}
			if !strings.Contains(got, "Hypergeometric2F1(") {
				t.Fatalf("IntegrateString(%q) = %q, want Hypergeometric2F1(...)", tc.expr, got)
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", tc.expr, got, ver)
			}
		})
	}
}

func TestVerifyByDifferentiation_ChebyshevHypergeometricFallback(t *testing.T) {
	integral := "(x^2/2)*Hypergeometric2F1(2/3,-1/4,5/3,-x^3)"
	ver := VerifyByDifferentiation("x*(1+x^3)^(1/4)", integral, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("VerifyByDifferentiation failed for %q: %+v", integral, ver)
	}
}

func TestVerifyByDifferentiation_ChebyshevHypergeometricPositiveArgument(t *testing.T) {
	// Until Ferratica-5bsf this pinned the route's old output
	// (-1)^(-1/2)*x^(1/2)/(1/2)*Hypergeometric2F1(1/2, 1/6, 7/6, x^3), whose plain a^p prefactor
	// (a = -1) makes its derivative -1/sqrt(x^4-x) on part of the plane (e.g. x = 0.5+0.1i,
	// 1.3-0.1i); TestBinomialHypergeometric_QuarticNegativeBaseLegacyStringIsRefutedEmittedIsCertified
	// records the refutation. This is the branch-correct replacement.
	integral := "((-sqrt(x^4 - x))/(1/2)*Hypergeometric2F1(1/2, 1/6, 7/6, x^3))/sqrt(1 - x^3)"
	ver := VerifyByDifferentiation("1/sqrt(x^4-x)", integral, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("VerifyByDifferentiation failed for %q: %+v", integral, ver)
	}

	got, err := IntegrateString("1/sqrt(x^4-x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if !strings.Contains(got, "Hypergeometric2F1(") {
		t.Fatalf("expected Hypergeometric2F1 output, got %q", got)
	}
	ver = VerifyByDifferentiation("1/sqrt(x^4-x)", got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("verification failed for IntegrateString output %q: %+v", got, ver)
	}
}
