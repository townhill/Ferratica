package parser

import (
	"testing"

	"ferratica/ast"
)

// TestFactorialSign: n! binds like a call, and "!=" stays the comparison.
func TestFactorialSign(t *testing.T) {
	for in, want := range map[string]string{
		"100!":           "factorial(100)",
		"n!":             "factorial(n)",
		"-3!":            "-factorial(3)",
		"2^3!":           "2^factorial(3)",
		"3!^2":           "factorial(3)^2",
		"2x!":            "2*factorial(x)",
		"3! x":           "factorial(3)*x",
		"5!/(2!*3!)":     "factorial(5)/(factorial(2)*factorial(3))",
		"(n+1)!":         "factorial(n+1)",
		"sin(x)!":        "factorial(sin(x))",
		"(3!)!":          "factorial(factorial(3))",
		"[3!, 4!]":       "[factorial(3), factorial(4)]",
		"0.5!":           "factorial(1/2)",
		"5 !":            "factorial(5)",
		"binomial(4!,2)": "binomial(factorial(4), 2)",
	} {
		got, errs := Parse(in)
		reference, refErrs := Parse(want)
		if len(errs) > 0 || len(refErrs) > 0 {
			t.Errorf("%s: %v, %v", in, errs, refErrs)
			continue
		}
		if g, w := ast.Format(got), ast.Format(reference); g != w {
			t.Errorf("%s: read as %s, want %s", in, g, w)
		}
	}
	for _, bad := range []string{"!", "!3", "5!!", "5!!!", "3+!", "(!)"} {
		if e, errs := Parse(bad); len(errs) == 0 {
			t.Errorf("%s was read as %s", bad, ast.Format(e))
		}
	}
	for in, want := range map[string]string{
		"piecewise(1, n!=5, 2)":    "piecewise(1, n != 5, 2)",
		"piecewise(1, n! != 5, 2)": "piecewise(1, factorial(n) != 5, 2)",
		"piecewise(1, n! = 5, 2)":  "piecewise(1, factorial(n) = 5, 2)",
	} {
		got, errs := Parse(in)
		reference, refErrs := Parse(want)
		if len(errs) > 0 || len(refErrs) > 0 {
			t.Errorf("%s: %v, %v", in, errs, refErrs)
		} else if g, w := ast.Format(got), ast.Format(reference); g != w {
			t.Errorf("%s: read as %s, want %s", in, g, w)
		}
	}
}
