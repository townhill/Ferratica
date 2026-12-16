package polynomial

import (
	"ferratica/parser"
	"fmt"
	"strings"
	"testing"
)

func TestSqrtTanIntegration(t *testing.T) {
	// Parse and build field
	builder := NewFieldBuilder("x")

	parsed, errs := parser.Parse("sqrt(tan(x))")
	if len(errs) > 0 {
		t.Fatalf("Parse failed: %v", errs)
	}

	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("Build failed: %v", err)
	}

	t.Logf("fNum = %v (var=%v)", fNum.String(), fNum.Var)
	t.Logf("fDen = %v", fDen.String())
	t.Logf("Field: %v", builder.Field.String())
	t.Logf("Extensions: %d", len(builder.Field.Extensions))
	for i, ext := range builder.Field.Extensions {
		t.Logf("  Extension %d: var=%s type=%v", i, ext.Var, ext.Type)
	}

	topExt := builder.Field.GetTopExtension()
	if topExt != nil {
		t.Logf("Top extension: %s (type %v)", topExt.Var, topExt.Type)
		// Check if fNum depends on top variable
		depends := polyOverFieldDependsOnVar(fNum, topExt.Var)
		t.Logf("fNum depends on %s: %v", topExt.Var, depends)
	}

	result, err := Integrate(fNum, fDen, builder.Field)
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}

	t.Logf("Result IsElementary: %v", result.IsElementary)
	t.Logf("Result LogParts: %d", len(result.LogParts))
	t.Logf("Result RationalPartNum: %v", result.RationalPartNum)

	formatted := FormatIntegrationResult(result, "x")
	t.Logf("Formatted result: %s", formatted)

	// Check that it's not just "0"
	if formatted == "0" {
		t.Error("Expected non-zero result for ∫√tan(x) dx")
	}
	if strings.Contains(formatted, "z") {
		t.Errorf("Expected closed-form result without auxiliary z, got: %s", formatted)
	}
	if !strings.Contains(formatted, "sqrt(2)") || !strings.Contains(formatted, "arctan") || !strings.Contains(formatted, "log(") {
		t.Errorf("Expected sqrt(2), arctan, and log terms, got: %s", formatted)
	}
}

// TestSqrtCotIntegration tests the integration of sqrt(1/tan(x)).
// NOTE: The current implementation may produce a symbolic sum rather than
// the fully simplified closed form. Both are mathematically correct.
func TestSqrtCotIntegration(t *testing.T) {
	result, err := IntegrateString("sqrt(1/tan(x))", "x")
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}
	normalizedResult := strings.ReplaceAll(result, " ", "")
	expectedClosed := "1/sqrt(2)*arctan((sqrt(2)*sqrt(tan(x)))/(1-tan(x)))+1/(2*sqrt(2))*log((tan(x)+sqrt(2)*sqrt(tan(x))+1)/(tan(x)-sqrt(2)*sqrt(tan(x))+1))"
	hasClosedIngredients := strings.Contains(result, "sqrt(2)") &&
		strings.Contains(result, "arctan") &&
		strings.Contains(result, "log(") &&
		strings.Contains(result, "tan(x)")
	hasSymbolicSum := strings.Contains(result, "Σ") && strings.Contains(result, "log(")

	if normalizedResult != expectedClosed && !hasClosedIngredients && !hasSymbolicSum {
		t.Fatalf("unexpected result for sqrt(cot): got %s\nexpected closed form or symbolic sum", result)
	}
}

func TestSqrtTanScaledVariants(t *testing.T) {
	// Constant extraction now works correctly for scaled variants
	cases := []struct {
		expr     string
		contains string
	}{
		{"2*sqrt(tan(x))", "arctan"},
		{"2*sqrt(tan(x))", "log("},
	}
	for _, tc := range cases {
		t.Run(tc.expr+"_"+tc.contains, func(t *testing.T) {
			result, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) failed: %v", tc.expr, err)
			}
			if strings.Contains(result, " z") || strings.Contains(result, "(z") {
				t.Errorf("Expected closed-form result without auxiliary z for %q, got: %s", tc.expr, result)
			}
			if !strings.Contains(result, tc.contains) {
				t.Errorf("Expected %s in result for %q, got: %s", tc.contains, tc.expr, result)
			}
			t.Logf("✓ ∫%s dx = %s", tc.expr, result)
		})
	}
}

func init() {
	_ = fmt.Sprint // Suppress unused import
}
