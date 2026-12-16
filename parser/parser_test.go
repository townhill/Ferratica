package parser_test

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func mustParse(t *testing.T, src string) ast.Expr {
	t.Helper()
	expr, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) error: %v", src, errs[0])
	}
	return expr
}

func parseS(t *testing.T, src string) string {
	t.Helper()
	return ast.FormatS(mustParse(t, src))
}

func mustRat(t *testing.T, s string) *big.Rat {
	t.Helper()
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		t.Fatalf("bad rational %q", s)
	}
	return r
}

// isImaginaryUnit reports whether e is the ComplexLiteral 0 + 1i.
func isImaginaryUnit(e ast.Expr) bool {
	c, ok := e.(*ast.ComplexLiteral)
	return ok && c.Real.Sign() == 0 && c.Imag.Cmp(big.NewFloat(1)) == 0
}

// requireExactImagProduct checks that e is exactly Mul(NumberLiteral(want), i):
// the coefficient is the exact rational and the right factor is the imaginary unit.
func requireExactImagProduct(t *testing.T, src string, e ast.Expr, want *big.Rat) {
	t.Helper()
	bin, ok := e.(*ast.BinaryExpr)
	if !ok || bin.Op != ast.BinaryMul {
		t.Fatalf("parse(%q) = %s, want an exact rational times i", src, ast.FormatS(e))
	}
	num, ok := bin.Left.(*ast.NumberLiteral)
	if !ok || num.Value == nil || num.Value.Cmp(want) != 0 {
		t.Fatalf("parse(%q) coefficient = %s, want exactly %s", src, ast.FormatS(bin.Left), want.RatString())
	}
	if !isImaginaryUnit(bin.Right) {
		t.Fatalf("parse(%q) right factor = %s, want the imaginary unit", src, ast.FormatS(bin.Right))
	}
}

// TestParse_ImaginaryLiteralIsExact pins Ferratica-qxe4a: a decimal mantissa
// before the imaginary unit is an exact rational, never a binary float. "0.1i" used
// to become the nearest 128-bit float to 1/10, which the field builder read back as
// 272225893536750770770699685945414569165/5444517870735015415413993718908291383296.
func TestParse_ImaginaryLiteralIsExact(t *testing.T) {
	cases := []struct {
		src  string
		want string // the exact coefficient of i
	}{
		{"0.1i", "1/10"},
		{".1i", "1/10"},
		{"0.1I", "1/10"},
		{"0.3i", "3/10"},
		{"0.7i", "7/10"},
		{"1.1i", "11/10"},
		{"2.1i", "21/10"},
		{"0.01i", "1/100"},
		{"0.123456789i", "123456789/1000000000"},
		{"3.14159i", "314159/100000"},
		// 2^130+1 does not fit a 128-bit float, so even an integer mantissa has to
		// stay exact: it is the NumberLiteral times i, not a rounded ComplexLiteral.
		{"1361129467683753853853498429727072845825i", "1361129467683753853853498429727072845825"},
	}
	for _, tc := range cases {
		want := mustRat(t, tc.want)
		requireExactImagProduct(t, tc.src, mustParse(t, tc.src), want)

		// Same tree as the user writing the product out: "0.1i" is "0.1*i".
		product := strings.TrimSuffix(strings.TrimSuffix(tc.src, "i"), "I") + "*i"
		if got, wantS := parseS(t, tc.src), parseS(t, product); got != wantS {
			t.Errorf("parse(%q) = %s, want the tree of %q = %s", tc.src, got, product, wantS)
		}
	}
}

// TestParse_ImaginaryLiteralExactlyRepresentableStaysComplexLiteral keeps the
// pre-existing representation whenever the 128-bit float is exact: 3i is still
// ComplexLiteral{0, 3}, as are 2.5i, 0.5i, 0.25i.
func TestParse_ImaginaryLiteralExactlyRepresentableStaysComplexLiteral(t *testing.T) {
	for _, tc := range []struct{ src, wantS string }{
		{"3i", "(complex 0 3)"},
		{"3I", "(complex 0 3)"},
		{"100i", "(complex 0 100)"},
		{"0i", "(complex 0 0)"},
		{"1.5i", "(complex 0 1.5)"},
		{"2.5i", "(complex 0 2.5)"},
		{"0.5i", "(complex 0 0.5)"},
		{".5i", "(complex 0 0.5)"},
		{"0.25i", "(complex 0 0.25)"},
		{"2.i", "(complex 0 2)"},
		{"-2.25i", "(- (complex 0 2.25))"},
		{"-3i", "(- (complex 0 3))"},
		{"i", "(complex 0 1)"},
		{"I", "(complex 0 1)"},
		{"2i*x", "(* (complex 0 2) x)"},
		{"(2i)", "(complex 0 2)"},
		{"2i+1", "(complex 1 2)"},
		{"2i-1", "(complex -1 2)"},
		{"3+2i", "(complex 3 2)"},
		{"0.5+2i", "(complex 0.5 2)"},
		{"1.5i^2", "(^ (complex 0 1.5) 2)"},
	} {
		if got := parseS(t, tc.src); got != tc.wantS {
			t.Errorf("parse(%q) = %s, want %s", tc.src, got, tc.wantS)
		}
	}
}

// TestParse_ImaginaryLiteralExactInContext covers inexact mantissas combined with
// signs, powers, sums and products.
func TestParse_ImaginaryLiteralExactInContext(t *testing.T) {
	tenth := mustRat(t, "1/10")

	neg, ok := mustParse(t, "-0.1i").(*ast.UnaryExpr)
	if !ok || neg.Op != ast.UnaryMinus {
		t.Fatalf("-0.1i did not parse to a negation: %s", parseS(t, "-0.1i"))
	}
	requireExactImagProduct(t, "-0.1i", neg.Expr, tenth)

	// x*0.1i is x times the exact imaginary constant.
	prod, ok := mustParse(t, "x*0.1i").(*ast.BinaryExpr)
	if !ok || prod.Op != ast.BinaryMul {
		t.Fatalf("x*0.1i did not parse to a product: %s", parseS(t, "x*0.1i"))
	}
	requireExactImagProduct(t, "x*0.1i", prod.Right, tenth)

	// The literal is one atom: 0.1i^2 = (0.1i)^2, 2^0.1i = 2^(0.1i), as 3i^2 = (3i)^2.
	pow, ok := mustParse(t, "0.1i^2").(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		t.Fatalf("0.1i^2 did not parse to a power: %s", parseS(t, "0.1i^2"))
	}
	requireExactImagProduct(t, "0.1i^2", pow.Left, tenth)
	pow, ok = mustParse(t, "2^0.1i").(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		t.Fatalf("2^0.1i did not parse to a power: %s", parseS(t, "2^0.1i"))
	}
	requireExactImagProduct(t, "2^0.1i", pow.Right, tenth)

	// A sum with an inexact imaginary part is left as a sum over exact leaves.
	sum, ok := mustParse(t, "1+0.1i").(*ast.BinaryExpr)
	if !ok || sum.Op != ast.BinaryAdd {
		t.Fatalf("1+0.1i did not parse to a sum: %s", parseS(t, "1+0.1i"))
	}
	requireExactImagProduct(t, "1+0.1i", sum.Right, tenth)
	if got, want := parseS(t, "1+0.1i"), parseS(t, "1+0.1*i"); got != want {
		t.Errorf("parse(1+0.1i) = %s, want %s", got, want)
	}
}

// TestParse_ComplexSumKeepsExactRealPart pins the companion bug in the complex
// combiner: "0.1+2i" folded the real part 1/10 into a 128-bit float, so the field
// builder later saw 272225893536750770770699685945414569165/
// 5444517870735015415413993718908291383296 as the real part. A real part that is
// not exactly a float must stay an exact NumberLiteral in a sum.
func TestParse_ComplexSumKeepsExactRealPart(t *testing.T) {
	for _, tc := range []struct{ src, wantReal string }{
		{"0.1+2i", "1/10"},
		{"0.3-2i", "3/10"},
		{"2i+0.1", "1/10"},
		{"0.7+0.5i", "7/10"},
	} {
		sum, ok := mustParse(t, tc.src).(*ast.BinaryExpr)
		if !ok {
			t.Fatalf("parse(%q) = %s, want an uncombined sum", tc.src, parseS(t, tc.src))
		}
		var found bool
		for _, side := range []ast.Expr{sum.Left, sum.Right} {
			if n, ok := side.(*ast.NumberLiteral); ok && n.Value.Cmp(mustRat(t, tc.wantReal)) == 0 {
				found = true
			}
		}
		if !found {
			t.Errorf("parse(%q) = %s, want an exact NumberLiteral %s operand", tc.src, parseS(t, tc.src), tc.wantReal)
		}
	}

	// Both parts inexact: no float anywhere.
	if got, want := parseS(t, "0.1+0.2i"), parseS(t, "0.1+0.2*i"); got != want {
		t.Errorf("parse(0.1+0.2i) = %s, want %s", got, want)
	}
	// Dyadic real parts are still folded, as before.
	for _, tc := range []struct{ src, wantS string }{
		{"3+2i", "(complex 3 2)"},
		{"0.5+2i", "(complex 0.5 2)"},
		{"2.25-1.5i", "(complex 2.25 -1.5)"},
	} {
		if got := parseS(t, tc.src); got != tc.wantS {
			t.Errorf("parse(%q) = %s, want %s", tc.src, got, tc.wantS)
		}
	}
}

// TestParse_NumberFollowedByIdentifierStartingWithI pins the lexer boundary rule at
// parser level: "2in" and "2inf" are 2 times the identifier, exactly as "2x" is 2
// times x, and never 2*n*i or 2*nf*i.
func TestParse_NumberFollowedByIdentifierStartingWithI(t *testing.T) {
	for _, tc := range []struct{ src, wantS string }{
		{"2in", "(* 2 in)"},
		{"2inf", "(* 2 inf)"},
		{"2 in", "(* 2 in)"},
		{"2 inf", "(* 2 inf)"},
		{"2Inf", "(* 2 Inf)"},
		{"2ix", "(* 2 ix)"},
		{"2x", "(* 2 x)"},
		{"0.1in", "(* 1/10 in)"},
		{"0.1inf", "(* 1/10 inf)"},
		{"2in+1", "(+ (* 2 in) 1)"},
		{"simplify(2inf)", "(simplify (* 2 inf))"},
		// Still imaginary when the i is a token of its own.
		{"2 i", "(* 2 (complex 0 1))"},
		{"2i*in", "(* (complex 0 2) in)"},
		{"2i inf", "(* (complex 0 2) inf)"},
	} {
		got := parseS(t, tc.src)
		if got != tc.wantS {
			t.Errorf("parse(%q) = %s, want %s", tc.src, got, tc.wantS)
		}
	}
	if strings.Contains(parseS(t, "2inf"), "complex") {
		t.Errorf("2inf must not contain the imaginary unit")
	}
}
