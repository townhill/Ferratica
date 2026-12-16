package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-wdpi: RUBI's linear-binomial family (A+B*x)/((a+b*x)*(d+e*x)^n) uses e
// as a PARAMETER. verifyByParameterInstantiation never instantiated e (the builder reads it
// as Euler's number), so every tuple kept a symbolic e and the check cost 24 s / 48 GB at
// n = 4. An identity holding for every value of e holds at Euler's number, so e is now
// instantiated as a pass-only step (a sampled, non-certifying record since Ferratica-ngb1i;
// a failure with e instantiated is no counterexample and reruns with e symbolic).
func TestVerifyByParameterInstantiationInstantiatesE(t *testing.T) {
	params := []string{"A", "B", "a", "b", "d", "e"}
	for _, in := range []string{
		"(A+B*x)/((a+b*x)*(d+e*x)^2)",
		"(A+B*x)/((a+b*x)*(d+e*x)^3)",
		"(A+B*x)/((a+b*x)*(d+e*x)^4)",
		"(A+B*x)/((a+b*x)*(d+e*x)^5)",
		"(A+B*x)*(d+e*x)^3/(a+b*x)",
		"x^2/(d+e*x)^4",
	} {
		t.Run(in, func(t *testing.T) {
			res, err := IntegrateStringWithParams(in, "x", params)
			if err != nil || res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("integrate %s: %q, %v", in, res, err)
			}
			ver, applicable := verifyByParameterInstantiation(in, res, "x")
			if !applicable || ver == nil || !ver.Valid {
				t.Fatalf("instantiation did not certify ∫%s = %s: %+v", in, res, ver)
			}
			if !strings.Contains(ver.Details, "e included") {
				t.Fatalf("certified without instantiating e (the 48 GB path): %s", ver.Details)
			}
		})
	}
}

// A wrong answer must still be rejected, and a failure with e instantiated must never be
// reported on its own: e may mean Euler's number, so the rerun with e symbolic decides.
func TestVerifyByParameterInstantiationEFailureIsNotACounterexample(t *testing.T) {
	cases := []struct {
		integrand, integral string
		wantValid           bool
	}{
		// Wrong: the (d+e*x)^-2 term's coefficient is off by a factor 2.
		{"(A+B*x)/(d+e*x)^3", "-(A*e - B*d)/(e^2*(d+e*x)^2) - B/(e^2*(d+e*x))", false},
		{"(A+B*x)/(d+e*x)^3", "(B*d - A*e)/(2*e^2*(d+e*x)^2) - B/(e^2*(d+e*x))", true},
		// Correct only because e = exp(1): D(a*e^x) = a*e^x needs log(e) = 1. With e
		// instantiated to a prime the first attempt fails; the symbolic rerun certifies it.
		{"a*e^x", "a*e^x", true},
		{"a*e^(2*x)", "a*e^(2*x)/2", true},
		// Wrong under every reading of e.
		{"a*e", "a*e*x^2", false},
	}
	for _, tc := range cases {
		ver, applicable := verifyByParameterInstantiation(tc.integrand, tc.integral, "x")
		if !applicable || ver == nil {
			t.Fatalf("∫%s = %s: instantiation inconclusive", tc.integrand, tc.integral)
		}
		if ver.Valid != tc.wantValid {
			t.Fatalf("∫%s = %s: Valid = %v, want %v (%s)", tc.integrand, tc.integral, ver.Valid, tc.wantValid, ver.Details)
		}
	}
}

// The verification builder canonicalizes exp(p/q) as B_q^p. B_1 = exp(1) is Euler's number,
// the same constant the builder reads for the symbol e (buildLog already sets log(e) = 1). As
// two symbols, e^4 (= exp(4) = B_1^4) and e*e*e*e were unrelated and a correct answer mixing
// the spellings failed the exact comparison (the other half of Ferratica-wdpi).
func TestVerifyByDifferentiationIdentifiesExpOneWithE(t *testing.T) {
	const exact = "✓ verified: D(integral) = integrand"
	for _, p := range [][2]string{
		{"exp(1)", "e*x"},
		{"e", "exp(1)*x"},
		{"e^4", "e*e*e*e*x"},
		{"e*e*e", "exp(3)*x"},
		{"1/e^2", "x*exp(-2)"},
		{"x/(e^2)", "x^2/(2*e*e)"},
		{"exp(x+1)", "e*exp(x)"},
	} {
		ver := VerifyByDifferentiation(p[0], p[1], "x")
		if ver == nil || !ver.Valid || ver.Details != exact {
			t.Fatalf("∫%s = %s not certified by the exact comparison: %+v", p[0], p[1], ver)
		}
	}
	for _, p := range [][2]string{
		{"e^2", "e*x"},
		{"exp(1)", "exp(2)*x"},
		{"e^3", "e*e*x"},
	} {
		if ver := VerifyByDifferentiation(p[0], p[1], "x"); ver == nil || ver.Valid {
			t.Fatalf("∫%s = %s wrongly accepted: %+v", p[0], p[1], ver)
		}
	}
}
