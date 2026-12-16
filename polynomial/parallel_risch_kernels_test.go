package polynomial

import (
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func kernelKeySet(kernels []Kernel) map[string]bool {
	out := make(map[string]bool, len(kernels))
	for _, k := range kernels {
		out[k.Key] = true
	}
	return out
}

func TestHarvestKernels_ExpPolynomial(t *testing.T) {
	parsed, errs := parser.Parse("x*exp(x) + exp(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := kernelKeySet(HarvestKernels(parsed, "x"))

	want := []string{
		"x",
		"(exp x)",
	}
	for _, w := range want {
		if !got[w] {
			t.Fatalf("missing kernel %q in %v", w, got)
		}
	}
}

func TestHarvestKernels_NestedTrig(t *testing.T) {
	expr := "cos(sin(sin(x)))*cos(sin(x))*cos(x)"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := kernelKeySet(HarvestKernels(parsed, "x"))

	want := []string{
		"x",
		"(sin x)",
		"(sin (sin x))",
		"(cos x)",
		"(cos (sin x))",
		"(cos (sin (sin x)))",
	}
	for _, w := range want {
		if !got[w] {
			t.Fatalf("missing kernel %q for %q", w, expr)
		}
	}
}

func TestHarvestKernels_NonIntegerPower(t *testing.T) {
	tests := []string{
		"x^(1/2)",
		"x^x",
	}
	for _, expr := range tests {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %s", expr, errs[0].Message)
		}
		kernels := HarvestKernels(parsed, "x")
		got := kernelKeySet(kernels)
		if !got["x"] {
			t.Fatalf("missing base var kernel for %q", expr)
		}
		// Ensure we detect at least one non-integer power kernel.
		hasPow := false
		for _, k := range kernels {
			if k.Kind == KernelNonIntegerPower && k.Expr != nil {
				if b, ok := k.Expr.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
					hasPow = true
				}
			}
		}
		if !hasPow {
			t.Fatalf("expected non-integer power kernel for %q; got %+v", expr, kernels)
		}
	}
}
