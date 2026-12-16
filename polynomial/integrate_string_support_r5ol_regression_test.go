package polynomial

import (
	"strings"
	"testing"
)

func TestSimplifyPowerDerivative_GeneralExponent(t *testing.T) {
	if got := simplifyPowerDerivative("12*x^(12-1)", "x"); got != "12*x^11" {
		t.Fatalf("expected 12*x^11, got %q", got)
	}
	if got := simplifyPowerDerivative("5*x^(2-1)", "x"); got != "5*x" {
		t.Fatalf("expected 5*x, got %q", got)
	}
	if got := simplifyPowerDerivative("x^(1-1)", "x"); got != "1" {
		t.Fatalf("expected x^(1-1) -> 1, got %q", got)
	}
}

func TestMatchDerivativeWithCoeff_MultiDigitLeadingFactor(t *testing.T) {
	if got := matchDerivativeWithCoeff("x^11", "12*x^11", "x"); got != "1/12" {
		t.Fatalf("expected 1/12, got %q", got)
	}
}

func TestSplitReciprocalScale_DepthAware(t *testing.T) {
	k, rest, ok := splitReciprocalScale("1/(2*(x+1))")
	if !ok {
		t.Fatalf("expected reciprocal-scale match")
	}
	if k != "2" {
		t.Fatalf("expected k=2, got %q", k)
	}
	if rest != "x + 1" && rest != "(x + 1)" && rest != "x+1" {
		t.Fatalf("unexpected rest %q", rest)
	}

	if _, _, ok := splitReciprocalScale("1/((2*x)*y)"); ok {
		t.Fatalf("expected no match for non-constant top-level multiplier")
	}
}

func TestSimplifyRedundantMultDiv_ASTSafe(t *testing.T) {
	got := simplifyRedundantMultDiv("exp(x)*x/x^2", "x")
	if got != "exp(x)*x/x^2" {
		t.Fatalf("expected expression to remain unchanged (no unsafe substring rewrite), got %q", got)
	}

	insideLog := simplifyRedundantMultDiv("log(x*x/x)", "x")
	if insideLog != "log(x*x/x)" {
		t.Fatalf("expected no rewrite inside log(), got %q", insideLog)
	}
}

func TestSubstituteTanHalfAngle_ASTSubstitution(t *testing.T) {
	// The Weierstrass generator is named explicitly (Ferratica-oxmgk): only that symbol is
	// replaced, and theta is untouched.
	got := substituteTanHalfGenerator("theta + t + t^2", "x", "", "t")
	if strings.Contains(got, "thetan") {
		t.Fatalf("symbol corruption detected: %q", got)
	}
	if !strings.Contains(got, "theta") {
		t.Fatalf("expected theta to remain untouched, got %q", got)
	}
	if !strings.Contains(got, "tan(x/2)") {
		t.Fatalf("expected t substitution to tan(x/2), got %q", got)
	}
}
