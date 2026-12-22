package parser_test

import (
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Derivative(n1, ..., nk)(f)(u1, ..., uk) is one call; a group of another length is an error, and
// Derivative alone stays an ordinary function name.
func TestParseDerivative(t *testing.T) {
	tree, errs := parser.Parse("Derivative(1, 2)(f)(x, y+1)")
	call, ok := tree.(*ast.CallExpr)
	if len(errs) > 0 || !ok || !ast.IsDerivativeCall(call) {
		t.Fatalf("%v, %v", tree, errs)
	}
	orders, f, at := ast.DerivativeParts(call)
	if len(orders) != 2 || len(at) != 2 || ast.Format(f) != "f" || ast.Format(orders[1]) != "2" || ast.Format(at[1]) != "y+1" {
		t.Errorf("parts %s, %s, %s", ast.Format(orders[1]), ast.Format(f), ast.Format(at[1]))
	}
	for _, in := range []string{"Derivative(1, 0)(f)(x)", "Derivative(1)(f)(x, y)", "Derivative(1, 0)(f, g)(x, y)", "Derivative(1, 0)(f)("} {
		if tree, errs := parser.Parse(in); len(errs) == 0 {
			t.Errorf("%s is read as %s", in, ast.Format(tree))
		}
	}
	if tree, errs := parser.Parse("Derivative(a, b)"); len(errs) > 0 || ast.Format(tree) != "Derivative(a, b)" {
		t.Errorf("Derivative(a, b): %v, %v", tree, errs)
	}
}
