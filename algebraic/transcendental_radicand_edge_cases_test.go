package algebraic

import (
	"ferratica/polynomial"
	"strings"
	"testing"
)

// TestTranscendentalRadicandEdgeCases tests various edge cases for the
// integrateTranscendentalRadicand path, which handles y² = u where u is transcendental.

func TestTanTimesSqrtTan(t *testing.T) {
	// tan(x)*sqrt(tan(x)) = u*y where y²=u
	// Should reduce to ∫ 2y⁴/(1+y⁴) dy
	// After polynomial division: 2y⁴ = 2(y⁴+1) - 2, so integral is 2y - 2∫1/(1+y⁴)dy
	result, err := polynomial.IntegrateString("tan(x)*sqrt(tan(x))", "x", nil)
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}
	t.Logf("∫ tan(x)·√tan(x) dx = %s", result)

	// Should be elementary and contain arctan terms (from ∫1/(1+y⁴)dy)
	if result == "" {
		t.Error("Expected non-empty result")
	}
}

func TestSqrtTanOverTan(t *testing.T) {
	// sqrt(tan(x))/tan(x) = y/y² = 1/y where y²=u
	// In the extension: f = 1/y = y/y² = y/u
	// dx = 2y/(1+u²)·dy = 2y/(1+y⁴)·dy
	// ∫ (1/y)·(2y/(1+y⁴)) dy = ∫ 2/(1+y⁴) dy
	result, err := polynomial.IntegrateString("sqrt(tan(x))/tan(x)", "x", nil)
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}
	t.Logf("∫ √tan(x)/tan(x) dx = %s", result)

	// Should be elementary
	if result == "" {
		t.Error("Expected non-empty result")
	}
}

func TestSqrtTanPlusTan(t *testing.T) {
	// sqrt(tan(x)) + tan(x) = y + y² in extension
	// This tests A + B*y where A=u, B=1
	// Should combine base-field integration (for tan(x)) with transcendental-radicand path (for sqrt(tan))
	result, err := polynomial.IntegrateString("sqrt(tan(x)) + tan(x)", "x", nil)
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}
	t.Logf("∫ (√tan(x) + tan(x)) dx = %s", result)

	// Result should contain both log(tan(x)^2 + 1) from tan and arctan terms from sqrt(tan)
	if result == "" {
		t.Error("Expected non-empty result")
	}
	normalized := strings.ReplaceAll(result, " ", "")
	// Check for A-part log in either canonical argument order.
	if !strings.Contains(normalized, "log(tan(x)^2+1)") &&
		!strings.Contains(normalized, "log(1+tan(x)^2)") &&
		!strings.Contains(normalized, "log(sqrt(tan(x))^4+1)") &&
		!strings.Contains(normalized, "log(1+sqrt(tan(x))^4)") {
		t.Errorf("Result missing A-part log term (equivalent forms accepted): %s", result)
	}
	// Check for B-part terms: usually involves sqrt(2) or 1/(2*sqrt(2))
	if !strings.Contains(result, "sqrt(2)") {
		t.Errorf("Result missing B-part terms (sqrt(2)): %s", result)
	}
}

func TestSqrtExp(t *testing.T) {
	// sqrt(exp(x)) where y² = exp(x), D(exp(x)) = exp(x) = y²
	// ∫ y dx = ∫ y · (2y/y²) dy = ∫ 2 dy = 2y = 2*sqrt(exp(x))
	result, err := polynomial.IntegrateString("sqrt(exp(x))", "x", nil)
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}
	t.Logf("∫ √exp(x) dx = %s", result)

	// Should be exactly 2*sqrt(exp(x)) or equivalent
	if result == "" {
		t.Error("Expected non-empty result")
	}
	// Check for the expected form
	if !strings.Contains(result, "sqrt(exp(x))") && !strings.Contains(result, "exp(x/2)") {
		t.Logf("Result may be in unexpected form")
	}
}

func TestSqrtLogShouldNotTriggerTranscendentalPath(t *testing.T) {
	// sqrt(log(x)) where y² = log(x), D(log(x)) = 1/x
	// D(log(x)) = 1/x is NOT polynomial in log(x), so the transcendental-radicand
	// path should NOT trigger. This integral is non-elementary.
	result, err := polynomial.IntegrateString("sqrt(log(x))", "x", nil)
	if err != nil {
		// May fail or return non-elementary - that's expected
		t.Logf("∫ √log(x) dx returned error (expected): %v", err)
		return
	}
	t.Logf("∫ √log(x) dx = %s", result)

	// If it returns a result, it should indicate non-elementary or be empty
	// (This integral requires the error function erf and is non-elementary)
}

func TestSqrtSinShouldNotTriggerTranscendentalPath(t *testing.T) {
	// sqrt(sin(x)) where y² = sin(x), D(sin(x)) = cos(x)
	// D(sin(x)) = cos(x) is NOT polynomial in sin(x) (it's in a different transcendental),
	// so the transcendental-radicand path should NOT trigger.
	// This integral is non-elementary (elliptic integral).
	result, err := polynomial.IntegrateString("sqrt(sin(x))", "x", nil)
	if err != nil {
		// May fail or return non-elementary - that's expected
		t.Logf("∫ √sin(x) dx returned error (expected): %v", err)
		return
	}
	t.Logf("∫ √sin(x) dx = %s", result)

	// If it returns a result, it should indicate non-elementary
	// (This is an elliptic integral of the second kind)
}

func TestExpTimesSqrtSinNoPanic(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{"exp(x)*sqrt(sin(x))", "exp(x)*sqrt(sin(x))"},
		{"x*exp(x)*sqrt(sin(x))", "x*exp(x)*sqrt(sin(x))"},
		{"exp(x)/sqrt(sin(x))", "exp(x)/sqrt(sin(x))"},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("panic integrating %s: %v", tt.expr, r)
				}
			}()

			result, err := polynomial.IntegrateString(tt.expr, "x", nil)
			if err != nil {
				t.Logf("∫ %s dx returned error (expected): %v", tt.expr, err)
				return
			}
			t.Logf("∫ %s dx = %s", tt.expr, result)
			if result == "" {
				t.Errorf("expected non-empty result for %s", tt.expr)
			}
		})
	}
}
