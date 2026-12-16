package polynomial

import (
	"strings"
	"testing"
	"time"
)

func requireMixedTowerElementaryAntiderivative(t *testing.T, antiderivative string) string {
	t.Helper()

	integrand, err := DifferentiateString(antiderivative, "x")
	if err != nil {
		t.Fatalf("DifferentiateString(%q) error: %v", antiderivative, err)
	}

	got := mustIntegrateWithTimeout(t, integrand, "x", 30*time.Second)
	if strings.Contains(got, "TIMEOUT") || strings.Contains(got, "ERROR") {
		t.Fatalf("IntegrateString(%q) failed: %q", integrand, got)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(%q) = %q, want elementary antiderivative for mixed hypertangent coefficient field case", integrand, got)
	}

	ver := VerifyByDifferentiation(integrand, got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("verification failed: integrand=%q result=%q details=%v err=%v", integrand, got, ver.Details, ver.Error)
	}

	return got
}

// Trager HyperTan p.183 states the hypertangent algorithm over a general
// coefficient differential field k, not only over Q(x). This regression fixes
// that expectation in code by using k = Q(x)(tan(x)) and top extension
// t = tan(x^2+1).
func TestMixedHypertangentCoefficientField_ExactDerivative(t *testing.T) {
	got := requireMixedTowerElementaryAntiderivative(t, "tan(x)/tan(x^2+1)^2")
	if strings.Contains(got, "u1") || strings.Contains(got, "u2") {
		t.Fatalf("expected formatted result without internal tower variable names, got %q", got)
	}
}

// Trager HyperTan pp.183-187 reduces rational functions in the top hypertangent
// monomial with coefficients in k. This case keeps the top denominator in the
// standard (1+t^2)-power family while the coefficient field already contains tan(x).
func TestMixedHypertangentCoefficientField_OnePlusTSquaredDenominator(t *testing.T) {
	got := requireMixedTowerElementaryAntiderivative(t, "(x*tan(x))/(tan(x^2+1)^2+1)")
	if strings.Contains(got, "u1") || strings.Contains(got, "u2") {
		t.Fatalf("expected formatted result without internal tower variable names, got %q", got)
	}
}

// Trager HyperTan pp.191-194 (§5.12 In-Field Integration) covers recognizing
// logarithmic derivatives inside k(t) even when k is already a nontrivial tower.
func TestMixedHypertangentInField_LogDerivative(t *testing.T) {
	got := requireMixedTowerElementaryAntiderivative(t, "log((1+tan(x^2+1)^2)/(1+tan(x)^2))")
	if !strings.Contains(got, "log(") {
		t.Fatalf("expected logarithmic antiderivative for mixed in-field log-derivative case, got %q", got)
	}
}

// Trager HyperTan pp.191-194 also distinguishes radical logarithmic derivatives.
// A half-log difference is a simple source-backed family that should remain
// elementary in the mixed-tower setting.
func TestMixedHypertangentInField_RadicalLogDerivative(t *testing.T) {
	got := requireMixedTowerElementaryAntiderivative(t, "(1/2)*log((1+tan(x^2+1)^2)/(1+tan(x)^2))")
	if !strings.Contains(got, "log(") {
		t.Fatalf("expected logarithmic antiderivative for mixed in-field radical-log-derivative case, got %q", got)
	}
}

// Nearby mixed-tower family guard: this expression is not one of the exact
// source-backed in-field derivatives above, so the system must not invent a
// trivial elementary answer. Accept either a verified elementary result or the
// current non-elementary classification, but reject bogus simplifications.
func TestMixedHypertangentCoefficientField_NearbyVariantDoesNotInventBogusAnswer(t *testing.T) {
	expr := "(tan(x)^5 + tan(x)^3 + x^2*tan(x) + 1)/(tan(x^2+1)^3)"
	got := mustIntegrateWithTimeout(t, expr, "x", 30*time.Second)
	if strings.Contains(got, "TIMEOUT") || strings.Contains(got, "ERROR") {
		t.Fatalf("IntegrateString(%q) failed: %q", expr, got)
	}

	normalized := strings.ReplaceAll(strings.TrimSpace(got), " ", "")
	if normalized == "x" || normalized == "(x)" {
		t.Fatalf("mixed hypertangent nearby variant collapsed to bogus trivial antiderivative: %q", got)
	}

	if IsNoElementaryAnswerOutput(got) {
		return
	}

	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("expected either non-elementary classification or verified antiderivative; got result=%q details=%v err=%v", got, ver.Details, ver.Error)
	}
}
