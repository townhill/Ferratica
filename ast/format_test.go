package ast_test

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func TestFormat_RoundTrip(t *testing.T) {
	cases := []string{
		"x+y*z",
		"(x+y)*z",
		"x/(y*z)",
		"(x/y)*z",
		"x^(y+1)",
		"(x^y)^z",
		"(-x)^2",
		"-(x+1)",
		"--x",
		"-(-x)",
		"-3/2",
		"sin((1/2)*x)+cos(x/2)",
		"exp(x)^2+log(x)^3",
		"(0+1i)",
		"(3-2i)",
		"x+(3-2i)",
	}

	for _, expr := range cases {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse(%q) error: %v", expr, errs[0])
		}

		formatted := ast.Format(parsed)
		round, errs := parser.Parse(formatted)
		if len(errs) > 0 {
			t.Fatalf("round-trip parse(%q => %q) error: %v", expr, formatted, errs[0])
		}
		if ast.FormatS(parsed) != ast.FormatS(round) {
			t.Fatalf("round-trip mismatch for %q: got %q", expr, formatted)
		}
	}
}

func TestFormat_ComplexLiteralSignAndRoundTrip(t *testing.T) {
	real := new(big.Float).SetPrec(128).SetInt64(3)
	imag := new(big.Float).SetPrec(128).SetInt64(-2)
	c := ast.NewComplex(real, imag)

	formatted := ast.Format(c)
	if strings.Contains(formatted, "+-") {
		t.Fatalf("complex format contains malformed sign: %q", formatted)
	}
	if formatted != "(3-2i)" {
		t.Fatalf("unexpected complex format: got %q, want %q", formatted, "(3-2i)")
	}

	round, errs := parser.Parse(formatted)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) error: %v", formatted, errs[0])
	}
	if ast.FormatS(c) != ast.FormatS(round) {
		t.Fatalf("complex round-trip mismatch: formatted %q", formatted)
	}
}

func TestFormatS_Output(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{in: "x+y*z", want: "(+ x (* y z))"},
		{in: "--x", want: "(- (- x))"},
		{in: "-(-x)", want: "(- (- x))"},
		{in: "(3-2i)", want: "(complex 3 -2)"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse(%q) error: %v", tc.in, errs[0])
		}
		got := ast.FormatS(parsed)
		if got != tc.want {
			t.Fatalf("FormatS(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

// A negative or fractional NumberLiteral prints as "-p" or "p/q", which binds
// looser than ^ and /. Format must parenthesise it where it is a base or a
// divisor, so the text reads back as the same function: the unparenthesised
// -1^n is -(1^n) = -1, not (-1)^n (bead packq: limit((-1)^n, n, inf) = -1).
func TestFormat_CompoundNumberLiteralOperands(t *testing.T) {
	n := ast.NewVariable("n")
	x := ast.NewVariable("x")
	lit := func(p, q int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(p, q)) }

	cases := []struct {
		name string
		expr ast.Expr
		want string
		// wantS is the S-expression the formatted text must parse back to.
		wantS string
	}{
		{"(-1)^n", ast.NewPower(lit(-1, 1), n), "(-1)^n", "(^ (- 1) n)"},
		{"(-2)^n", ast.NewPower(lit(-2, 1), n), "(-2)^n", "(^ (- 2) n)"},
		{"(-2)^3", ast.NewPower(lit(-2, 1), lit(3, 1)), "(-2)^3", "(^ (- 2) 3)"},
		{"(1/2)^n", ast.NewPower(lit(1, 2), n), "(1/2)^n", "(^ (/ 1 2) n)"},
		{"(-1/2)^n", ast.NewPower(lit(-1, 2), n), "(-1/2)^n", "(^ (/ (- 1) 2) n)"},
		{"x^(1/2)", ast.NewPower(x, lit(1, 2)), "x^(1/2)", "(^ x (/ 1 2))"},
		{"x/(1/2)", ast.NewDiv(x, lit(1, 2)), "x/(1/2)", "(/ x (/ 1 2))"},
		// Unchanged forms.
		{"2^n", ast.NewPower(lit(2, 1), n), "2^n", "(^ 2 n)"},
		{"x^2", ast.NewPower(x, lit(2, 1)), "x^2", "(^ x 2)"},
		{"x/2", ast.NewDiv(x, lit(2, 1)), "x/2", "(/ x 2)"},
	}
	for _, tc := range cases {
		got := ast.Format(tc.expr)
		if got != tc.want {
			t.Errorf("Format(%s) = %q, want %q", tc.name, got, tc.want)
			continue
		}
		round, errs := parser.Parse(got)
		if len(errs) > 0 {
			t.Errorf("parse(%q) error: %v", got, errs[0])
			continue
		}
		if gotS := ast.FormatS(round); gotS != tc.wantS {
			t.Errorf("parse(Format(%s)) = %s, want %s", tc.name, gotS, tc.wantS)
		}
	}
}
