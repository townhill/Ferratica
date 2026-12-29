package parser

import (
	"testing"

	"ferratica/ast"
)

func TestParseProgramExpr(t *testing.T) {
	for src, want := range map[string]string{
		"v[2]": "v[2]", "%^2": "%^2", "solve(x^2 = 4, x)": "solve(x^2 = 4, x)", "x < 3": "x < 3", "2*x+1": "2*x+1",
		"if(isprime(n), 1, 0)": "piecewise(1, isprime(n), 0)",
	} {
		e, errs := ParseProgramExpr(src)
		if len(errs) > 0 {
			t.Errorf("%s: %v", src, errs)
		} else if got := ast.Format(e); got != want {
			t.Errorf("%s: %s, want %s", src, got, want)
		}
	}
	for _, src := range []string{"%x", "%2", "a := 1", "a;b", "1 +* 2", ""} {
		if _, errs := ParseProgramExpr(src); len(errs) == 0 {
			t.Errorf("%q was read", src)
		}
	}
	// Outside the language none of these signs has a meaning.
	for _, src := range []string{"v[2]", "%", "a := 1", "a;b", "x = 3"} {
		if _, errs := Parse(src); len(errs) == 0 {
			t.Errorf("Parse reads %q", src)
		}
	}
}
