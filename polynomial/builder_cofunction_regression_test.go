package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"testing"
)

func mustParseExprForBuilder(t *testing.T, s string) ast.Expr {
	t.Helper()
	expr, errs := parser.Parse(s)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) failed: %+v", s, errs)
	}
	return expr
}

func TestCofunctionOf_AllPairs(t *testing.T) {
	pairs := [][2]string{
		{"arccos", "arcsin"},
		{"arcsin", "arccos"},
		{"arccot", "arctan"},
		{"arctan", "arccot"},
		{"arccsc", "arcsec"},
		{"arcsec", "arccsc"},
	}
	for _, p := range pairs {
		got, ok := cofunctionOf(p[0])
		if !ok {
			t.Errorf("cofunctionOf(%q) returned false", p[0])
		}
		if got != p[1] {
			t.Errorf("cofunctionOf(%q) = %q, want %q", p[0], got, p[1])
		}
	}

	// Non-trig names should return ("", false)
	for _, name := range []string{"sin", "cos", "log", "exp", "", "unknown"} {
		if got, ok := cofunctionOf(name); ok {
			t.Errorf("cofunctionOf(%q) = (%q, true), want (\"\", false)", name, got)
		}
	}
}

func TestCofunctionResolution_ReusesOnlyMatchingArgument(t *testing.T) {
	t.Run("matching_argument_reuses_cofunction_identity", func(t *testing.T) {
		fb := NewFieldBuilder("x")

		arcsinExpr := mustParseExprForBuilder(t, "arcsin(x)")
		arcsinRF, err := fb.Build(arcsinExpr)
		if err != nil {
			t.Fatalf("build arcsin(x): %v", err)
		}

		before := len(fb.Field.Extensions)
		arccosExpr := mustParseExprForBuilder(t, "arccos(x)")
		arccosRF, err := fb.Build(arccosExpr)
		if err != nil {
			t.Fatalf("build arccos(x): %v", err)
		}
		after := len(fb.Field.Extensions)
		if after != before {
			t.Fatalf("expected no new extension for cofunction rewrite, before=%d after=%d", before, after)
		}

		piHalf := fb.ensurePiHalfConstant()
		want := piHalf.Sub(arcsinRF)
		if !IsZeroInField(arccosRF.Sub(want), fb.Field) {
			t.Fatalf("expected arccos(x) = π/2 - arcsin(x), got %s want %s", arccosRF, want)
		}
	})

	t.Run("different_argument_does_not_reuse_unrelated_cofunction", func(t *testing.T) {
		fb := NewFieldBuilder("x")

		arcsinExpr := mustParseExprForBuilder(t, "arcsin(2*x)")
		arcsin2xRF, err := fb.Build(arcsinExpr)
		if err != nil {
			t.Fatalf("build arcsin(2*x): %v", err)
		}
		before := len(fb.Field.Extensions)

		arccosExpr := mustParseExprForBuilder(t, "arccos(x)")
		arccosRF, err := fb.Build(arccosExpr)
		if err != nil {
			t.Fatalf("build arccos(x): %v", err)
		}
		after := len(fb.Field.Extensions)
		if after <= before {
			t.Fatalf("expected additional extension(s) for mismatched argument, before=%d after=%d", before, after)
		}

		piHalf := fb.ensurePiHalfConstant()
		// Ensure we did not incorrectly rewrite arccos(x) to π/2 - arcsin(2*x).
		wrongRewrite := piHalf.Sub(arcsin2xRF)
		if IsZeroInField(arccosRF.Sub(wrongRewrite), fb.Field) {
			t.Fatalf("incorrectly reused cofunction with mismatched argument")
		}
	})
}
