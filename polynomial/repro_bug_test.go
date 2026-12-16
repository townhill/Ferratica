package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestReproSqrt4xMinusX2(t *testing.T) {
	expr := "sqrt(4*x-x^2)"
	t.Logf("Testing expression: %s", expr)

	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("Parse error: %v", errs[0])
	}

	builder := NewFieldBuilder("x")
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("Build error: %v", err)
	}

	field := builder.Field
	t.Logf("Field: %s", field.String())
	t.Logf("fNum: %v", fNum)
	t.Logf("fDen: %v", fDen)

	// Integrate
	res, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate error: %v", err)
	}

	t.Logf("Result: %v", res)
	formatted := FormatIntegrationResult(res, "x")
	t.Logf("Formatted: %s", formatted)

	// Verify derivative
	// Note: We need algebraic verification helper or manual check
}
