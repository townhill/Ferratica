package polynomial

import (
	"strings"
	"testing"
)

func TestDegree6BinomialSigmaExpansion_ExplicitForReportedCase(t *testing.T) {
	const expr = "x^19/(35*x^7+x)"

	got, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(%q, explicit) error: %v", expr, err)
	}
	if strings.Contains(got, "Σ_{") {
		t.Fatalf("expected explicit non-Σ output, got %q", got)
	}
	if !strings.Contains(got, "arctan(") || !strings.Contains(got, "log(") {
		t.Fatalf("expected arctan/log explicit output, got %q", got)
	}
}

func TestDegree6BinomialSigmaExpansion_ExplicitScaledXCoefficient(t *testing.T) {
	const expr = "x^19+45*x^7/(35*x^7+x)"

	got, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(%q, explicit) error: %v", expr, err)
	}
	if strings.Contains(got, "Σ_{") {
		t.Fatalf("expected explicit non-Σ output, got %q", got)
	}
	if strings.Contains(got, "omega(") {
		t.Fatalf("expected real explicit output without omega roots, got %q", got)
	}
	if !strings.Contains(got, "arctan(") || !strings.Contains(got, "log(") {
		t.Fatalf("expected arctan/log explicit output, got %q", got)
	}
}

func TestDegree6BinomialSigmaExpansion_ExplicitDerivativeCheckSimpleCase(t *testing.T) {
	const expr = "1/(x^6+1)"

	got, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(%q, explicit) error: %v", expr, err)
	}
	if strings.Contains(got, "Σ_{") {
		t.Fatalf("expected explicit non-Σ output, got %q", got)
	}
	verifyIntegralNoSkip(t, expr, got)
}

func TestDegree6BinomialSigmaExpansion_CanonicalStillAvailable(t *testing.T) {
	const expr = "x^19/(35*x^7+x)"

	got, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayCanonical)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(%q, canonical) error: %v", expr, err)
	}
	if !strings.Contains(got, "Σ_{") {
		t.Fatalf("expected canonical Σ output, got %q", got)
	}
}

func TestDegree6BinomialSigmaExpansion_UnsupportedFallsBack(t *testing.T) {
	const expr = "1/(x^105+1)"

	got, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(%q, explicit) error: %v", expr, err)
	}
	if !strings.Contains(got, "Σ_{") {
		t.Fatalf("expected unsupported case to stay canonical Σ, got %q", got)
	}
}

func TestSigmaRenderingCoverage_CubicExampleAndCanonicalGolden(t *testing.T) {
	const cubicExpr = "1/(x^3+x+2)"
	cubicCanonical, err := IntegrateStringWithDisplayMode(cubicExpr, "x", AlgebraicLogDisplayCanonical)
	if err != nil {
		t.Fatalf("canonical cubic integration error: %v", err)
	}
	if !strings.Contains(cubicCanonical, "Σ_{") {
		t.Fatalf("expected canonical cubic output to retain Σ-form, got %q", cubicCanonical)
	}

	cubicExplicit, err := IntegrateStringWithDisplayMode(cubicExpr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("explicit cubic integration error: %v", err)
	}
	if strings.Contains(cubicExplicit, "Σ_{") {
		t.Fatalf("expected exact-root explicit cubic rendering to avoid Σ-form, got %q", cubicExplicit)
	}
	if !strings.Contains(cubicExplicit, "log(") {
		t.Fatalf("expected cubic explicit rendering to contain logarithmic terms, got %q", cubicExplicit)
	}

	const x19Expr = "x^19/(35*x^7+x)"
	gotCanonical, err := IntegrateStringWithDisplayMode(x19Expr, "x", AlgebraicLogDisplayCanonical)
	if err != nil {
		t.Fatalf("canonical x19 integration error: %v", err)
	}
	// Canonical sigma rendering must preserve the original log-argument sign;
	// rewriting z*log(-x+257250*z) to z*log(x-257250*z) is branch-sensitive.
	if !strings.Contains(gotCanonical, "(1/455)*x^13") ||
		!strings.Contains(gotCanonical, "Σ_{z:") ||
		!strings.Contains(gotCanonical, "z*log(-x + 257250*z)") {
		t.Fatalf("canonical x19 rendering mismatch, got %q", gotCanonical)
	}
	if strings.Contains(gotCanonical, "z*log(x - 257250*z)") {
		t.Fatalf("canonical x19 rendering must preserve branch-safe sign, got %q", gotCanonical)
	}
}
