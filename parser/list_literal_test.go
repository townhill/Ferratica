package parser

import (
	"testing"

	"ferratica/ast"
)

func TestListLiteralParsesToListCall(t *testing.T) {
	cases := map[string]string{
		"HypergeometricPFQ([1,1/2],[3/2,2],-b^2*x^2)": "HypergeometricPFQ([1, 1/2], [3/2, 2], -((b^2))*x^2)",
		"f([], [a+1], x)": "f([], [a+1], x)",
		"2*[x]":           "2*[x]",
	}
	for input, want := range cases {
		parsed, errs := Parse(input)
		if len(errs) > 0 {
			t.Fatalf("%q: %v", input, errs)
		}
		if got := ast.Format(parsed); got != want {
			t.Errorf("%q formats as %q, want %q", input, got, want)
		}
		again, errs := Parse(ast.Format(parsed))
		if len(errs) > 0 || ast.Format(again) != ast.Format(parsed) {
			t.Errorf("%q does not round-trip", input)
		}
	}
	parsed, _ := Parse("[a, b]")
	call, ok := parsed.(*ast.CallExpr)
	if !ok || !ast.IsListCall(call) || len(call.Args) != 2 {
		t.Fatalf("[a, b] parsed as %T", parsed)
	}
	for _, bad := range []string{"[1,2", "[1,]", "1]", "[,]"} {
		if _, errs := Parse(bad); len(errs) == 0 {
			t.Errorf("%q parsed without an error", bad)
		}
	}
}

// list[n] follows a bracket at once, and binds like a call. A name with square brackets is no expression.
func TestListEntry(t *testing.T) {
	for src, want := range map[string]string{
		"[10,20][2]":          "[10, 20][2]",
		"[[1,2],[3,4]][2][1]": "[[1, 2], [3, 4]][2][1]",
		"2*f(x)[1]^2":         "2*f(x)[1]^2",
		"x*(a+b)[n+1]":        "x*(a+b)[n+1]",
	} {
		expr, errs := Parse(src)
		if len(errs) > 0 || ast.Format(expr) != want {
			t.Errorf("%s: %v, %v", src, expr, errs)
			continue
		}
		again, errs := Parse(ast.Format(expr))
		if len(errs) > 0 || ast.FormatS(again) != ast.FormatS(expr) {
			t.Errorf("%s is not read back: %v", src, errs)
		}
	}
	for _, src := range []string{"sin[x]", "[1][]", "[1][2", "2[1]", "[1][1,2]"} {
		if expr, errs := Parse(src); len(errs) == 0 {
			t.Errorf("%s was read as %s", src, ast.FormatS(expr))
		}
	}
}
