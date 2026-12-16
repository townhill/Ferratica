package polynomial

import (
	"testing"

	"ferratica/parser"
)

func TestReorderFieldAndPolynomials_CloneKeepsOriginalFieldUnchanged(t *testing.T) {
	parsed, errs := parser.Parse("log(x)/sqrt(x)")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}

	builder := NewFieldBuilder("x")
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("BuildFraction failed: %v", err)
	}
	if len(builder.Field.Extensions) < 2 {
		t.Fatalf("expected mixed extension tower, got %d extensions", len(builder.Field.Extensions))
	}

	beforeVars := make([]string, len(builder.Field.Extensions))
	beforeTypes := make([]ExtensionType, len(builder.Field.Extensions))
	for i, ext := range builder.Field.Extensions {
		if ext == nil {
			t.Fatalf("unexpected nil extension at index %d", i)
		}
		beforeVars[i] = ext.Var
		beforeTypes[i] = ext.Type
	}

	workingField := cloneDifferentialField(builder.Field)
	_, _ = reorderFieldAndPolynomials(workingField, fNum, fDen)

	if len(builder.Field.Extensions) != len(beforeVars) {
		t.Fatalf("field extension length changed: before=%d after=%d", len(beforeVars), len(builder.Field.Extensions))
	}
	for i, ext := range builder.Field.Extensions {
		if ext == nil {
			t.Fatalf("unexpected nil extension at index %d after reorder", i)
		}
		if ext.Var != beforeVars[i] || ext.Type != beforeTypes[i] {
			t.Fatalf("field extension mutated at %d: before=(%s,%v) after=(%s,%v)", i, beforeVars[i], beforeTypes[i], ext.Var, ext.Type)
		}
	}

	// Working copy should reflect the reorder for integration use.
	if len(workingField.Extensions) >= 2 && workingField.Extensions[0].Type != ExtensionAlgebraic {
		t.Fatalf("expected reordered working field to start with algebraic extension, got %v", workingField.Extensions[0].Type)
	}
}
