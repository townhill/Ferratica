package polynomial

import (
	"ferratica/parser"
	"math"
	"strings"
	"testing"
)

func TestExpQuadraticRadicalSubstitutionReportedTanh(t *testing.T) {
	const expr = "tanh(x)/sqrt(exp(x)+exp(2*x))"

	outcome, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(%q) error: %v", expr, err)
	}
	if outcome == nil || outcome.Formatted == "" || strings.Contains(outcome.Formatted, "Non-elementary") {
		t.Fatalf("IntegrateExpr(%q) returned non-elementary/empty outcome: %#v", expr, outcome)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "exp-quadratic-radical-substitution" {
		t.Fatalf("certificate method = %#v, want exp-quadratic-radical-substitution", outcome.Certificate)
	}
	if !strings.Contains(outcome.Formatted, "sqrt(exp(x)^2 + exp(x))") {
		t.Fatalf("expected back-substituted exponential quadratic radical, got %q", outcome.Formatted)
	}
}

func TestExpQuadraticRadicalSubstitutionDirectVariant(t *testing.T) {
	const expr = "1/sqrt(exp(x)+exp(2*x))"

	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q errors: %v", expr, errs)
	}
	got, ok := tryIntegrateExpQuadraticRadicalSubstitution(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateExpQuadraticRadicalSubstitution(%q) did not match", expr)
	}
	if got == "" || strings.Contains(got, "Non-elementary") {
		t.Fatalf("tryIntegrateExpQuadraticRadicalSubstitution(%q) = %q", expr, got)
	}
	// Ferratica-34h2: the old pin here (sqrt(1 + exp(x)) and sqrt(exp(x)) as two
	// SEPARATE factors) was the branch-WRONG split of the integrand's single radical
	// sqrt(exp(x)+exp(2*x)) = sqrt(exp(x))*sqrt(1+exp(x)) -- exact only where the Corless-Jeffrey
	// unwinding number vanishes (file header of radical_branch_transport.go), which fails at
	// exp(x) = -2 (a negative real exp(x), i.e. Im(x) an odd multiple of pi). The transport now
	// writes the answer back in the integrand's OWN merged radical instead, and
	// cancelSameRadicandFactors (radical_branch_transport.go) folds away the leftover generator
	// exponent so the answer prints with a single sqrt(exp(x) + exp(x)^2) rather than the
	// unreadable ^1 form.
	// Either term order is the integrand's own radical; which one prints depends on the route
	// that answers (c3q0 refutes a branch-wrong intermediate answer, so a different route answers).
	if !strings.Contains(got, "sqrt(exp(x) + exp(x)^2)") && !strings.Contains(got, "sqrt(exp(x)^2 + exp(x))") {
		t.Fatalf("expected the integrand's own merged radical sqrt(exp(x) + exp(x)^2), got %q", got)
	}
	// exp(x) has negative real part at these samples (Im(x) = 3.0, 3.3 straddle pi; -0.7+2.0i
	// gives exp(x) with Re < 0 too) -- exactly where the old branch-wrong split form was wrong.
	xs := []complex128{
		complex(0.3, 0.1), complex(0.3, -0.1),
		complex(math.Log(2), 3.0), complex(math.Log(2), 3.3),
		complex(-0.7, 2.0),
	}
	v, err := verifyByComplexADAt(got, expr, "x", nil, xs)
	if err != nil || v.checked < len(xs) || v.worst > 1e-7 {
		t.Fatalf("%s = %q is wrong somewhere (checked=%d worst=%v err=%v excluded=%v)", expr, got, v.checked, v.worst, err, v.excluded)
	}
}

func TestExpQuadraticRadicalSubstitutionPreservesInverseSineCanonicalForm(t *testing.T) {
	const expr = "exp(x)/sqrt(1-exp(2*x))"

	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q errors: %v", expr, errs)
	}
	direct, ok := tryIntegrateExpQuadraticRadicalSubstitution(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateExpQuadraticRadicalSubstitution(%q) did not match", expr)
	}
	if !strings.Contains(direct, "arcsin(exp(x))") {
		t.Fatalf("direct route for %q = %q, want canonical arcsin(exp(x)) form", expr, direct)
	}

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if !strings.Contains(got, "arcsin(exp(x))") {
		t.Fatalf("IntegrateString(%q) = %q, want canonical arcsin(exp(x)) form", expr, got)
	}
}

func TestCanonicalizeEulerInverseSinePrimitive(t *testing.T) {
	for _, expr := range []string{
		"(-1)*arctan(sqrt(1 + (-1)*u^2)/u^1)",
		"(-1)*arctan((1 + (-1)*u^2)^(1/2)/u^1)",
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q failed: %v", expr, errs)
		}
		got := formatExpr(canonicalizeEulerInverseSinePrimitive(parsed))
		if got != "arcsin(u)" {
			t.Fatalf("canonicalizeEulerInverseSinePrimitive(%q) = %q, want arcsin(u)", expr, got)
		}
	}
}
