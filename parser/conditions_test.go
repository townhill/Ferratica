package parser

import (
	"strings"
	"testing"

	"ferratica/ast"
)

// Every text is read, and printed as the second one, which reads back as the same tree.
func TestPiecewiseRoundTrip(t *testing.T) {
	for _, c := range []struct{ in, out, tree string }{
		{"piecewise(x,x>0,0)", "piecewise(x, x > 0, 0)", "(piecewise x (> x 0) 0)"},
		{"piecewise(x^2,x<0)", "piecewise(x^2, x < 0)", "(piecewise (^ x 2) (< x 0))"},
		{"piecewise(1,x<=0,2,x>=3,3,x=1,4,x!=2,5)", "piecewise(1, x <= 0, 2, x >= 3, 3, x = 1, 4, x != 2, 5)",
			"(piecewise 1 (<= x 0) 2 (>= x 3) 3 (= x 1) 4 (!= x 2) 5)"},
		{"piecewise(1, 0 < x <= 3)", "piecewise(1, 0 < x <= 3)", "(piecewise 1 (&& (< 0 x) (<= x 3)))"},
		{"piecewise(1, 3 >= x > 0)", "piecewise(1, 3 >= x > 0)", "(piecewise 1 (&& (>= 3 x) (> x 0)))"},
		{"piecewise(1, 0 < x and x <= 3)", "piecewise(1, 0 < x <= 3)", "(piecewise 1 (&& (< 0 x) (<= x 3)))"},
		{"piecewise(1, a = b = c)", "piecewise(1, a = b and b = c)", "(piecewise 1 (&& (= a b) (= b c)))"},
		{"piecewise(1, a < b = c < d)", "piecewise(1, a < b and b = c and c < d)", "(piecewise 1 (&& (< a b) (= b c) (< c d)))"},
		{"piecewise(1, x < 0 or x > 3 and y > 0)", "piecewise(1, x < 0 or x > 3 and y > 0)",
			"(piecewise 1 (|| (< x 0) (&& (> x 3) (> y 0))))"},
		{"piecewise(1, (x < 0 or x > 3) and y > 0)", "piecewise(1, (x < 0 or x > 3) and y > 0)",
			"(piecewise 1 (&& (|| (< x 0) (> x 3)) (> y 0)))"},
		{"piecewise(1, x > 0 and (y > 0 and z > 0))", "piecewise(1, x > 0 and y > 0 and z > 0)",
			"(piecewise 1 (&& (> x 0) (> y 0) (> z 0)))"},
		{"piecewise(1, ((x < 0)))", "piecewise(1, x < 0)", "(piecewise 1 (< x 0))"},
		{"piecewise(1, (x+1)*2 > (y))", "piecewise(1, (x+1)*2 > y)", "(piecewise 1 (> (* (+ x 1) 2) y))"},
		{"piecewise(1, 2x > a)", "piecewise(1, 2*x > a)", "(piecewise 1 (> (* 2 x) a))"},
		{"piecewise(1, x == 1, 2)", "piecewise(1, x = 1, 2)", "(piecewise 1 (= x 1) 2)"},
		{"piecewise(1, x ≤ 1, 2, x ≥ 2, 3, x ≠ 3)", "piecewise(1, x <= 1, 2, x >= 2, 3, x != 3)",
			"(piecewise 1 (<= x 1) 2 (>= x 2) 3 (!= x 3))"},
		{"PIECEWISE(1, x > 0 OR x < -1)", "piecewise(1, x > 0 or x < -1)", "(piecewise 1 (|| (> x 0) (< x (- 1))))"},
		{"if(x>0,x)", "piecewise(x, x > 0)", "(piecewise x (> x 0))"},
		{"if(x>0,x,-x)", "piecewise(x, x > 0, -x)", "(piecewise x (> x 0) (- x))"},
		{"2*piecewise(x,x>0,0)^2+1", "2*piecewise(x, x > 0, 0)^2+1", "(+ (* 2 (^ (piecewise x (> x 0) 0) 2)) 1)"},
		{"piecewise(piecewise(1,y>0,2), x>0, sin(x))", "piecewise(piecewise(1, y > 0, 2), x > 0, sin(x))",
			"(piecewise (piecewise 1 (> y 0) 2) (> x 0) (sin x))"},
		{"piecewise(1, piecewise(x, x>0, 0) > 1 and x < 5)", "piecewise(1, piecewise(x, x > 0, 0) > 1 and x < 5)",
			"(piecewise 1 (&& (> (piecewise x (> x 0) 0) 1) (< x 5)))"},
		{"[piecewise(1,x>0), 2]", "[piecewise(1, x > 0), 2]", "(List (piecewise 1 (> x 0)) 2)"},
	} {
		tree, errs := Parse(c.in)
		if len(errs) > 0 {
			t.Errorf("Parse(%q): %v", c.in, errs)
			continue
		}
		if got := ast.FormatS(tree); got != c.tree {
			t.Errorf("Parse(%q) = %s, want %s", c.in, got, c.tree)
		}
		if got := ast.Format(tree); got != c.out {
			t.Errorf("Format(%q) = %s, want %s", c.in, got, c.out)
		}
		again, errs := Parse(ast.Format(tree))
		if len(errs) > 0 || ast.FormatS(again) != ast.FormatS(tree) {
			t.Errorf("%q printed and read again: %v %v", c.in, errs, again)
		}
	}
}

// What is no function by cases stays what it was: and, or and if are ordinary names.
func TestConditionWordsElsewhere(t *testing.T) {
	for in, want := range map[string]string{
		"and+or":              "(+ and or)",
		"2 and":               "(* 2 and)",
		"if(a,b,c)":           "(if a b c)",
		"piecewise(and,x>0)":  "(piecewise and (> x 0))",
		"f(and)":              "(f and)",
		"if(f(a,b), 1)":       "(if (f a b) 1)",
		"piecewise+piecewise": "(+ piecewise piecewise)",
	} {
		tree, errs := Parse(in)
		if len(errs) > 0 || ast.FormatS(tree) != want {
			t.Errorf("Parse(%q) = %v %v, want %s", in, tree, errs, want)
		}
	}
}

func TestPiecewiseErrors(t *testing.T) {
	for in, want := range map[string]string{
		"x>0":                         "read only as a condition",
		"f(x>0)":                      "read only as a condition",
		"(x=1)":                       "read only as a condition",
		"piecewise(x)":                "needs a condition",
		"piecewise()":                 "unexpected token",
		"piecewise(x,y,z)":            "expected a comparison",
		"piecewise(x,x>0,y,z,1)":      "expected a comparison",
		"piecewise(x,x>0,)":           "unexpected token",
		"piecewise(x,x>)":             "unexpected token",
		"piecewise(x,>0)":             "unexpected token",
		"piecewise(x,x!=y!=z)":        "may not hold !=",
		"piecewise(x,x<y!=z)":         "may not hold !=",
		"piecewise(x,x>0 and)":        "unexpected token",
		"piecewise(x,x>0 and y)":      "expected a comparison",
		"piecewise(x,and>0)":          "got the word and",
		"piecewise(x,(x>0)*2)":        "read only as a condition",
		"piecewise(x,x>0":             "expected RPAREN",
		"piecewise(x>0,x)":            "read only as a condition",
		"if(x>0)":                     "if needs a value",
		"if(x>0,1,2,3)":               "expected RPAREN",
		"piecewise(1, x > (a and b))": "expected RPAREN",
		"piecewise(1, x ! 0)":         "expected a comparison",
	} {
		tree, errs := Parse(in)
		if len(errs) == 0 || tree != nil || !strings.Contains(errs[0].Message, want) {
			t.Errorf("Parse(%q) = %v %v, want an error with %q", in, tree, errs, want)
		}
	}
}

// Nested parentheses in a condition are looked ahead once each, not once for each reading.
func TestConditionDeepParentheses(t *testing.T) {
	deep := strings.Repeat("(", 2000)
	if _, errs := Parse("piecewise(1, " + deep + "x > 0" + strings.Repeat(")", 2000) + ")"); len(errs) > 0 {
		t.Error(errs[0])
	}
}
