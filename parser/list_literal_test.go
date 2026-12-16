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
