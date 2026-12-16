package polynomial

// Two wrong-output bugs of the finite-point limit engine.
//
//   - Ferratica-4mlmc: the output printer formatExprP ignored the precedence context of a
//     ComplexLiteral operand. limit(-1/x, x, -1+i) printed (-1)/-1 + i, which reads
//     ((-1)/(-1)) + i = 1 + i; the true value is (1+i)/2.
//   - Ferratica-rzjxy: direct substitution returned sqrt(i^2) = i for sqrt((x+i)^2) at the
//     REAL point 0. For real x near 0 the radicand x^2 - 1 + 2*i*x sits next to the cut
//     (-inf, 0] with Im = 2x: just above it on the right (sqrt -> +i) and just below it on the left
//     (sqrt -> -i). The one-sided limits differ, so the two-sided limit does not exist.
//
// Semantics (decided by the project): variables and parameters are REAL unless the limit point is
// non-real; functions take their principal values, sqrt's cut is (-inf, 0] closed on the TOP
// (sqrt of a negative real is +i*sqrt|R|; Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin
// 30(2) (1996), p.28 and p.32).

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// cutGaussianOfText parses a printed answer EXACTLY as a user would read it back (parser.Parse, no
// repo-side normalization) and evaluates it as an exact Gaussian rational.
func cutGaussianOfText(t *testing.T, text string) (re, im *big.Rat) {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("printed output %q does not parse: %v", text, errs)
	}
	re, im, ok := limitGaussianConst(parsed)
	if !ok {
		t.Fatalf("printed output %q (parsed as %s) is not an exact Gaussian constant", text, ast.Format(parsed))
	}
	return re, im
}

func cutRatText(r *big.Rat) string { return r.RatString() }

// cutComplexOfText reads a printed closed form (sqrt(-1), i*sqrt(2), ...) as its principal complex
// value with the independent oracle of the skroc tests (skrocEval), for the rzjxy rows whose
// answers are not Gaussian rationals as printed.
func cutComplexOfText(t *testing.T, text string) complex128 {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("printed output %q does not parse: %v", text, errs)
	}
	v, ok := skrocEval(parsed, nil)
	if !ok {
		t.Fatalf("printed output %q is not a numeric constant", text)
	}
	return v
}

// cutAssertComplex asserts that the printed answer has the principal value of want.
func cutAssertComplex(t *testing.T, label, got, want string) {
	t.Helper()
	g, w := cutComplexOfText(t, got), cutComplexOfText(t, want)
	if cmplx.Abs(g-w) > 1e-12*(1+cmplx.Abs(w)) {
		t.Errorf("%s = %q has value %v, want %v (%q)", label, got, g, w, want)
	}
}

// cutAssertValue asserts that the printed answer re-parses to the exact value of want.
func cutAssertValue(t *testing.T, label, got, want string) {
	t.Helper()
	gr, gi := cutGaussianOfText(t, got)
	wr, wi := cutGaussianOfText(t, want)
	if gr.Cmp(wr) != 0 || gi.Cmp(wi) != 0 {
		t.Errorf("%s = %q reads back as %s + %s*i, want %s + %s*i (%q)",
			label, got, cutRatText(gr), cutRatText(gi), cutRatText(wr), cutRatText(wi), want)
	}
}

// --- Ferratica-4mlmc ------------------------------------------------------------------

// The reported row and its family: a limit at a complex point whose value has nonzero real and
// imaginary parts, printed as an operand of /, *, ^ or unary minus, must re-parse to the exact
// value.
func Test4mlmc_ComplexPointLimitOutputReparsesToTheExactValue(t *testing.T) {
	cases := []struct{ expr, point, want string }{
		{"-1/x", "-1+i", "(1+i)/2"}, // the reported row: printed (-1)/-1 + i
		{"1/x", "2-3*i", "(2+3*i)/13"},
		{"x/(x+1)", "i", "(1+i)/2"},
		{"1/x^2", "1+i", "-i/2"},
		{"-x", "2+i", "-2-i"},
		{"(x+1)^(-1)", "-1+2*i", "-i/2"},
		{"x^3", "1+i", "-2+2*i"},
		{"x^2", "-1+i", "-2*i"},
		{"1/x", "-1+i", "(-1-i)/2"},
		{"2/x", "-1+i", "-1-i"},
		{"x/(x-1)", "2+i", "(1-i)*(2+i)/2"},
		{"1/(x-1)", "2+i", "(1-i)/2"},
		{"x*(x+1)", "-1+i", "-1-i"},
		{"-1/x^2", "-1+i", "1/(2*i)"},
		{"3/x", "1+i", "3*(1-i)/2"},
		{"x/2", "-1+i", "(-1+i)/2"},
		{"1/(x*x)", "1+i", "-i/2"},
		{"(x+1)/(x-i)", "2+i", "(3+i)/2"},
		{"1/x", "-1-i", "(-1+i)/2"},
		{"-x^2", "-1+i", "2*i"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %q): %v", c.expr, c.point, err)
			}
			cutAssertValue(t, fmt.Sprintf("limit(%s, x, %s)", c.expr, c.point), got, c.want)
		})
	}
}

// formatExpr is the printer behind the limit output (FinalizeOutput -> applyOutputASTPipelineMode),
// and behind the integration and simplify output as well. A ComplexLiteral operand is a sum, a
// product or a negation, and must be parenthesised wherever the surrounding operator binds tighter.
func Test4mlmc_FormatExprParenthesisesComplexLiteralOperands(t *testing.T) {
	cl := func(re, im int64) ast.Expr {
		return ast.NewComplex(new(big.Float).SetInt64(re), new(big.Float).SetInt64(im))
	}
	num := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	operands := []ast.Expr{cl(-1, 1), cl(2, -3), cl(1, 1), cl(0, 2), cl(0, -2), cl(0, 1), cl(0, -1), cl(-3, 0), cl(2, 0)}
	var cases []ast.Expr
	for _, c := range operands {
		for _, k := range []int64{3, -2} {
			cases = append(cases,
				ast.NewAdd(c, num(k)), ast.NewAdd(num(k), c),
				ast.NewSub(c, num(k)), ast.NewSub(num(k), c),
				ast.NewMul(c, num(k)), ast.NewMul(num(k), c),
				ast.NewDiv(c, num(k)), ast.NewDiv(num(k), c),
			)
		}
		cases = append(cases,
			ast.NewPower(c, num(2)), ast.NewPower(c, num(3)),
			&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: c},
			ast.NewMul(c, cl(1, 1)), ast.NewDiv(c, cl(1, 1)), ast.NewDiv(cl(-1, 1), c),
			ast.NewSub(cl(2, 1), c), ast.NewSub(c, cl(2, 1)),
			&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(c, num(2))},
			ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: c}, num(2)),
		)
	}
	for _, e := range cases {
		wr, wi, ok := limitGaussianConst(e)
		if !ok {
			// The oracle cannot evaluate this shape (a zero denominator): not a printing case.
			continue
		}
		text := formatExpr(e)
		gr, gi := cutGaussianOfText(t, text)
		if gr.Cmp(wr) != 0 || gi.Cmp(wi) != 0 {
			t.Errorf("formatExpr(%s) = %q reads back as %s + %s*i, want %s + %s*i",
				ast.Format(e), text, cutRatText(gr), cutRatText(gi), cutRatText(wr), cutRatText(wi))
		}
	}
}

// The simplify and integrate outputs run the same printer: a complex-literal operand that the
// output pipeline folds out of a quotient must not print unparenthesised there either.
func Test4mlmc_SharedPrinterIntegrateAndSimplifyOutput(t *testing.T) {
	e := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(-1, 1)), ast.NewComplex(big.NewFloat(-1), big.NewFloat(1)))
	if got := formatExpr(e); !strings.Contains(got, "(-1 + i)") {
		t.Errorf("formatExpr(-1/(-1+i)) = %q, want the denominator parenthesised", got)
	}
	for _, src := range []string{"1/(2+3*i)", "x/(1+2*i)", "(1+i)^2*x", "-(1+i)*x"} {
		out, err := SimplifyString(src, "x")
		if err != nil {
			t.Errorf("SimplifyString(%q): %v", src, err)
			continue
		}
		back, errs := parser.Parse(out)
		if len(errs) > 0 || back == nil {
			t.Errorf("SimplifyString(%q) = %q does not parse: %v", src, out, errs)
			continue
		}
		orig, origErrs := parser.Parse(src)
		if len(origErrs) > 0 || orig == nil {
			t.Fatalf("parse %q: %v", src, origErrs)
		}
		// Compare the two readings at a numeric point: both are Gaussian in x = 1.
		a := substituteSymbolAST(cloneExprAST(orig), "x", ast.NewNumberLiteral(big.NewRat(1, 1)))
		b := substituteSymbolAST(cloneExprAST(back), "x", ast.NewNumberLiteral(big.NewRat(1, 1)))
		ar, ai, okA := limitGaussianConst(a)
		br, bi, okB := limitGaussianConst(b)
		if !okA || !okB {
			continue
		}
		if ar.Cmp(br) != 0 || ai.Cmp(bi) != 0 {
			t.Errorf("SimplifyString(%q) = %q reads back as %s+%s*i at x=1, want %s+%s*i",
				src, out, cutRatText(br), cutRatText(bi), cutRatText(ar), cutRatText(ai))
		}
	}
}

// --- Ferratica-rzjxy ------------------------------------------------------------------

func Test4mlmc_rzjxy_PrincipalRootOnTheCutAtARealPoint(t *testing.T) {
	cases := []struct {
		expr, point string
		right, left string // one-sided limits; "" = same as want
		want        string // two-sided; limitDoesNotExist when the sides differ
	}{
		// The reported row and its mirror: Im R = 2x and -2x.
		{"sqrt((x+i)^2)", "0", "i", "-i", limitDoesNotExist},
		{"sqrt((x-i)^2)", "0", "-i", "i", limitDoesNotExist},
		{"sqrt(x^2-1+2*i*x)", "0", "i", "-i", limitDoesNotExist},
		{"((x+i)^2)^(1/2)", "0", "i", "-i", limitDoesNotExist},
		// R(p) on the cut and Im R of one sign on both sides: the root is read from that side.
		{"sqrt(-1+i*x^2)", "0", "i", "i", "i"},
		{"sqrt(-1-i*x^2)", "0", "-i", "-i", "-i"},
		{"(-1-i*x^2)^(1/2)", "0", "-i", "-i", "-i"},
		// Im R = x^3: odd, the sides differ.
		{"sqrt(-1+i*x^3)", "0", "i", "-i", limitDoesNotExist},
		{"sqrt(-4+i*x)", "0", "2*i", "-2*i", limitDoesNotExist},
		{"(-1+i*x^3)^(1/2)", "0", "i", "-i", limitDoesNotExist},
		// R real-valued for real x: closed cut or off it on one side. Unchanged.
		{"sqrt(-1-x^2)", "0", "i", "i", "i"},
		{"sqrt((i*x)^2)", "0", "0", "0", "0"},
		{"sqrt(-(1+i*x)*(1-i*x))", "0", "i", "i", "i"},
		// R(p) = 0: both sides tend to 0.
		{"sqrt(i*x)", "0", "0", "0", "0"},
		{"sqrt(i*(x-1))", "1", "0", "0", "0"},
		// Not on the cut at p: continuous.
		{"sqrt((x+i)^2)", "1", "1+i", "1+i", "1+i"},
		{"sqrt(x+i)", "0", "", "", "sqrt(i)"},
		// A shifted real point, a fractional one.
		{"sqrt((x-3+i)^2)", "3", "i", "-i", limitDoesNotExist},
		{"sqrt(-1+i*(x-1/2))", "1/2", "i", "-i", limitDoesNotExist},
		// A symbolic real point: the shift x = k + t cancels exactly.
		{"sqrt((x-k+i)^2)", "k", "i", "-i", limitDoesNotExist},
		// The root inside a larger expression: each side is read separately, then combined.
		{"sqrt((x+i)^2)^2", "0", "-1", "-1", "-1"},
		{"2*sqrt(-1+i*x^2)", "0", "2*i", "2*i", "2*i"},
		{"1+sqrt((x+i)^2)", "0", "1+i", "1-i", limitDoesNotExist},
		{"sqrt((x+i)^2)*sqrt((x+i)^2)", "0", "-1", "-1", "-1"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				t.Fatalf("two-sided LimitString(%q, x, %q): %v", c.expr, c.point, err)
			}
			if c.want == limitDoesNotExist {
				if got != limitDoesNotExist {
					t.Errorf("two-sided limit of %s at %s = %q, want %q", c.expr, c.point, got, limitDoesNotExist)
				}
			} else {
				cutAssertComplex(t, "two-sided limit of "+c.expr+" at "+c.point, got, c.want)
			}
			for _, side := range []struct{ dir, want string }{{"+", c.right}, {"-", c.left}} {
				if side.want == "" {
					continue
				}
				one, err := w8caqLimit(t, c.expr, "x", c.point, side.dir)
				if err != nil {
					t.Fatalf("one-sided (%s) LimitString(%q, x, %q): %v", side.dir, c.expr, c.point, err)
				}
				cutAssertComplex(t, fmt.Sprintf("limit of %s at %s from %s", c.expr, c.point, side.dir), one, side.want)
			}
		})
	}
}

// A radicand whose imaginary part cannot be decided exactly must decline rather than read the
// value from one side of the cut.
func Test4mlmc_rzjxy_UndecidableCutRadicandDeclines(t *testing.T) {
	cases := []struct{ expr, point string }{
		// Im R = a*x with a free real parameter: its sign is unknown, so the sides are too.
		{"sqrt(-1+i*a*x)", "0"},
		{"sqrt(-1+i*a*x^2)", "0"},
		// Other principal powers on the cut are not rewritten per side. Substitution reads the
		// value from above the cut, so it stands only where Im R > 0 on both sides.
		{"(-1+i*x^3)^(1/3)", "0"},
		{"((x+i)^2)^(3/2)", "0"},
		{"(-1+i*a*x^2)^(1/3)", "0"},
		// Radicands the rational model does not cover, on the cut at the point.
		{"sqrt((x-sqrt(2)+i)^2)", "sqrt(2)"},
		{"sqrt(-cos(x)+i*sin(x))", "0"},
		{"sqrt(-exp(i*x))", "0"},
		{"sqrt(-1+i*sin(a*x))", "0"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s", c.expr, c.point), func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err == nil && got != limitDoesNotExist {
				t.Errorf("limit of %s at %s = %q, want a decline (the sign of Im R is undecided)", c.expr, c.point, got)
			}
		})
	}
}

// combineOneSidedLimits now compares complex one-sided values. Two different exact values give
// "Does not exist"; two spellings of the same value, or anything it cannot compare, never do.
func Test4mlmc_rzjxy_CombineOneSidedComplexLimits(t *testing.T) {
	cases := []struct {
		right, left, want string
		ok                bool
	}{
		{"i", "-i", limitDoesNotExist, true},
		{"1 + i", "1 - i", limitDoesNotExist, true},
		{"(sqrt(2))*i", "(-sqrt(2))*i", limitDoesNotExist, true},
		{"i", "i", "i", true},
		{"2*i", "i + i", "2*i", true},
		// Same value spelled two ways (sqrt(-1) is +i): exactly equal, never "Does not exist".
		{"sqrt(-1)", "i", "sqrt(-1)", true},
		{"sqrt(2)*i", "sqrt(8)/2*i", "", false},
		// Not constants: undecided.
		{"a*i", "-a*i", "", false},
	}
	for _, c := range cases {
		got, ok := combineOneSidedLimits(c.right, c.left)
		if ok != c.ok || (ok && got != c.want) {
			t.Errorf("combineOneSidedLimits(%q, %q) = (%q, %v), want (%q, %v)", c.right, c.left, got, ok, c.want, c.ok)
		}
	}
}

// A principal power with a non-integer exponent other than 1/2 whose base is on the cut from above
// on both sides keeps the substituted value: the principal value at the cut IS the value from above.
// The answer is the same text the engine gave before (exp((1/3)*log(-1)), the principal
// (-1)^(1/3)), not a decline and not "Does not exist".
func Test4mlmc_rzjxy_OtherPrincipalPowerFromAboveKeepsTheValue(t *testing.T) {
	got, err := w8caqLimit(t, "(-1+i*x^2)^(1/3)", "x", "0")
	if err != nil {
		t.Fatalf("limit of (-1+i*x^2)^(1/3) at 0: %v", err)
	}
	if got != "exp((1/3)*log(-1))" {
		t.Errorf("limit of (-1+i*x^2)^(1/3) at 0 = %q, want the principal (-1)^(1/3) as before, exp((1/3)*log(-1))", got)
	}
}
