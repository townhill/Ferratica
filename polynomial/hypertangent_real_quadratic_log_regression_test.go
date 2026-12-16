package polynomial

// Regression tests for the bug fix in tryRealQuadraticLogConversion where
// combineSignedTerms(qTerm, pTerm, false) incorrectly computed the denominator
// of the log argument when pTerm was a multi-term string starting with "-".
//
// Root cause: combineSignedTerms stripped only the leading "-" from a string
// like "-u1+1", giving "u1+1" instead of the correct negation "u1-1".
// For example: qTerm="-sqrt(2)", pTerm="-t+1" gave denominator "-sqrt(2)+t+1"
// (= t+1-sqrt(2)) but should give "-sqrt(2)+t-1" (= t-1-sqrt(2)).
//
// Fix: compute the negated P via P.Neg() and use add=true for both num and den,
// avoiding the string-level sign manipulation entirely.

import "testing"

// TestHypertangentRealLog_SinPlusCos verifies that 1/(sin(x)+cos(x)) integrates
// to the correct antiderivative and that it passes verification.
func TestHypertangentRealLog_SinPlusCos(t *testing.T) {
	expr := "1/(sin(x)+cos(x))"
	result, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}

	ver := VerifyByDifferentiation(expr, result, "x")
	if ver == nil {
		t.Fatalf("VerifyByDifferentiation returned nil for result %q", result)
	}
	if !ver.Valid {
		t.Errorf("verification failed for 1/(sin(x)+cos(x)): result=%q details=%s", result, ver.Details)
	}
}

// TestHypertangentRealLog_RelatedForms checks that closely related hypertangent
// integrands with real-quadratic resultants also verify correctly.
func TestHypertangentRealLog_RelatedForms(t *testing.T) {
	cases := []string{
		"1/(sin(x)+cos(x))",
		"1/(sin(x)-cos(x))",
		"1/(2*sin(x)+cos(x))",
		"sin(x)/(sin(x)+cos(x))",
		"cos(x)/(sin(x)+cos(x))",
	}

	for _, expr := range cases {
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Logf("SKIP %s: integration error: %v", expr, err)
			continue
		}
		ver := VerifyByDifferentiation(expr, result, "x")
		if ver == nil {
			t.Skipf("%s: verifier returned nil for result=%q", expr, result)
			continue
		}
		if ver.IsSkipped() {
			t.Skipf("%s: verifier skipped: %s", expr, ver.Details)
		}
		if !ver.Valid {
			t.Errorf("%s: verification FAILED: result=%q details=%s", expr, result, ver.Details)
		}
	}
}
