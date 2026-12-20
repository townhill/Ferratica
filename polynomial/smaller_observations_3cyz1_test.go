package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-3cyz1.

func TestTrigPoleAtPiMultiple(t *testing.T) {
	poles := []string{"tan(pi/2)", "tan(3*pi/2)", "tan(-pi/2)", "sec(pi/2)", "sec(-5*pi/2)", "cot(0)", "cot(pi)", "csc(-2*pi)", "csc(0)", "tan(pi - pi/2)"}
	for _, expr := range poles {
		if err := CheckExpressionDefinedString(expr); !errors.Is(err, ErrUndefinedInput) {
			t.Errorf("%s: error %v, want ErrUndefinedInput", expr, err)
		}
	}
	regular := []string{"tan(pi/4)", "tan(pi)", "tan(0)", "sec(pi)", "cot(pi/2)", "csc(pi/2)", "tan(pi/2 + x)", "cot(x)", "tan(x)", "sin(pi)", "tan(1/2)", "sec(pi/3)"}
	for _, expr := range regular {
		if err := CheckExpressionDefinedString(expr); err != nil {
			t.Errorf("%s: unexpected error %v", expr, err)
		}
	}
	// 0/0 through the exact zeros of sin and cos.
	for _, expr := range []string{"sin(pi)/(1+cos(pi))", "x/(1 - sin(pi/2))", "1/cos(pi/2)"} {
		if err := CheckExpressionDefinedString(expr); !errors.Is(err, ErrUndefinedInput) {
			t.Errorf("%s: error %v, want ErrUndefinedInput", expr, err)
		}
	}
}

func TestFoldRationalTrigValues(t *testing.T) {
	for expr, want := range map[string]string{
		"tan(pi/4)": "1", "tan(3*pi/4)": "-1", "tan(5*pi/4)": "1", "tan(-pi/4)": "-1", "tan(2*pi)": "0",
		"cot(pi/4)": "1", "cot(pi/2)": "0", "cot(-pi/4)": "-1", "cot(3*pi/2)": "0",
		"sin(pi/6)": "1/2", "sin(7*pi/6)": "-1/2", "cos(pi/3)": "1/2", "cos(2*pi/3)": "-1/2", "cos(pi)": "-1",
		"sec(pi/3)": "2", "sec(pi)": "-1", "csc(pi/6)": "2", "csc(-pi/2)": "-1", "csc(5*pi/6)": "2",
		// left as written: poles, irrational values, non-constant arguments
		"tan(pi/2)": "tan(pi/2)", "cot(0)": "cot(0)", "sec(pi/2)": "sec(pi/2)", "csc(pi)": "csc(pi)",
		"tan(pi/3)": "tan(pi/3)", "sin(pi/4)": "sin(pi/4)", "tan(pi/2 + x)": "tan(pi/2 + x)", "tan(pi/5)": "tan(pi/5)",
	} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		wantAST, _ := parseStandaloneExpr(want)
		if got := foldRationalTrigValues(parsed); !sameExprAST(got, wantAST) {
			if g, ok := evalNumericRationalConstant(got); !ok || ast.Format(ast.NewNumberLiteral(g)) != ast.Format(ast.NewNumberLiteral(mustRat3cyz1(t, want))) {
				t.Errorf("%s folded to %s, want %s", expr, ast.Format(got), want)
			}
		}
	}
}

func mustRat3cyz1(t *testing.T, s string) *big.Rat {
	t.Helper()
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		return big.NewRat(987654321, 1) // not a number: the caller's comparison fails
	}
	return r
}

// The certificate knows exp(i*pi/c), and a 0/0 form certifies nothing.
func TestSimplifyCertifiedUnitRoots(t *testing.T) {
	certified := [][2]string{
		{"tan(pi/4)", "1"}, {"1+cos(pi)", "0"}, {"sin(pi/2)+cos(3*pi)", "0"}, {"cot(pi/2)", "0"}, {"sec(pi)", "-1"},
		{"tan(5*pi/4)", "1"}, {"cos(pi/4)^2", "1/2"}, {"sin(pi/4)*cos(pi/4)", "1/2"}, {"exp(i*pi)", "-1"}, {"exp(i*pi/2)", "i"},
		{"sin(x + pi)", "-sin(x)"}, {"cos(x + pi/2)", "-sin(x)"}, {"tan(pi/8)", "sin(pi/4)/(1+cos(pi/4))"},
	}
	for _, c := range certified {
		a, _ := parseStandaloneExpr(c[0])
		b, _ := parseStandaloneExpr(c[1])
		if !simplifyCertified(a, b) {
			t.Errorf("%s = %s is not certified", c[0], c[1])
		}
	}
	refused := [][2]string{
		{"tan(pi/2)", "sin(pi)/(1+cos(pi))"}, {"tan(pi/2)", "0"}, {"sin(pi)/(1+cos(pi))", "5"}, {"tan(pi/4)", "-1"},
		{"1+cos(pi)", "2"}, {"cos(pi/3)", "1/3"}, {"sin(pi/6)", "1/3"}, {"tan(pi/3)", "1"}, {"exp(i*pi/3)", "1"},
		{"sin(x + pi)", "sin(x)"}, {"1/(1+cos(pi))", "1/(1+cos(pi))"},
	}
	for _, c := range refused {
		a, _ := parseStandaloneExpr(c[0])
		b, _ := parseStandaloneExpr(c[1])
		if simplifyCertified(a, b) {
			t.Errorf("%s = %s was certified", c[0], c[1])
		}
	}
}

func TestHalfAngleTanTextKeepsPole(t *testing.T) {
	for _, s := range []string{"tan(pi/2)", "x + tan(3*pi/2)", "tan(-pi/2)"} {
		if got := replaceHalfAngleTanCallsText(s, "x"); got != s {
			t.Errorf("%q rewritten to %q at a pole", s, got)
		}
	}
	if got := replaceHalfAngleTanCallsText("tan(y/2)", "x"); !strings.Contains(got, "1+cos(y)") {
		t.Errorf("tan(y/2) not rewritten: %q", got)
	}
}

func TestFoldGaussianConstants(t *testing.T) {
	// value = re + im*i, as exact rationals
	for expr, want := range map[string][2]string{
		"(1+i)^2": {"0", "2"}, "(1+i)^6": {"0", "-8"}, "i^2": {"-1", "0"}, "i^4": {"1", "0"}, "(1+i)*(1-i)": {"2", "0"},
		"1/i": {"0", "-1"}, "(3+4*i)/(1-2*i)": {"-1", "2"}, "abs(i)": {"1", "0"}, "abs(3-4*i)": {"5", "0"},
		"(1+i)^(-2)": {"0", "-1/2"}, "(1+i)^0": {"1", "0"}, "(1/2+i/3)^2": {"5/36", "1/3"}, "-(2-i)^3": {"-2", "11"},
	} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		folded := foldGaussianConstants(parsed)
		if _, isPow := folded.(*ast.BinaryExpr); isPow && folded.(*ast.BinaryExpr).Op == ast.BinaryPow {
			t.Errorf("%s: the power was not evaluated: %s", expr, ast.Format(folded))
		}
		z, _, ok := evalGaussianConstant(folded)
		if !ok || z.re.RatString() != want[0] || z.im.RatString() != want[1] {
			t.Errorf("%s folded to %s, want %s + %s*i", expr, ast.Format(folded), want[0], want[1])
		}
	}
	for expr, want := range map[string]string{"abs(1+i)": "sqrt(2)", "abs(1/2+i/2)": "sqrt(1/2)", "x*abs(2*i)": "x*2"} {
		parsed, _ := parseStandaloneExpr(expr)
		wantAST, _ := parseStandaloneExpr(want)
		if got := foldGaussianConstants(parsed); ast.Format(got) != ast.Format(wantAST) {
			t.Errorf("%s folded to %s, want %s", expr, ast.Format(got), want)
		}
	}
	// Not evaluated: a symbolic or fractional exponent, an exponent out of range (the power stays; its
	// base may be respelled a + b*i), and anything without the imaginary unit (unchanged).
	for _, expr := range []string{"(1+i)^x", "(1+i)^(1/2)", "(1+i)^5000"} {
		parsed, _ := parseStandaloneExpr(expr)
		got, isBinary := foldGaussianConstants(parsed).(*ast.BinaryExpr)
		if !isBinary || got.Op != ast.BinaryPow {
			t.Errorf("%s: the power was evaluated", expr)
		}
	}
	for _, expr := range []string{"(1+2)^2", "x^2 + 3", "abs(x - 2)", "1/0"} {
		parsed, _ := parseStandaloneExpr(expr)
		if got := foldGaussianConstants(parsed); !sameExprAST(got, parsed) {
			t.Errorf("%s was changed to %s", expr, ast.Format(got))
		}
	}
}

func TestComplexLiteralPublicNotation(t *testing.T) {
	for in, want := range map[string]string{
		"(1+1i)": "1 + i", "(1+1i)^2": "(1 + i)^2", "abs((0+1i))": "abs(i)", "(0+1i)": "i", "2*(0+1i)": "2*i",
		"(0-1i)": "-i", "x*(0-1i)": "x*(-i)", "(3-2i)*x": "(3 - 2*i)*x", "(0+0.5i)": "0.5*i", "x^(0+2i)": "x^(2*i)",
		"abs((1+1i))": "abs(1 + i)", "(-1.5+2.25i)/x": "(-1.5 + 2.25*i)/x", "sin(x) + phi(2)": "sin(x) + phi(2)", "f(i)": "f(i)",
	} {
		got := complexLiteralPublicNotation(in)
		if got != want {
			t.Errorf("%q -> %q, want %q", in, got, want)
		}
		// The new text is read back as the same expression value.
		a, errA := parseStandaloneExpr(in)
		b, errB := parseStandaloneExpr(got)
		if errA != nil || errB != nil {
			continue // phi(2), f(i): not the parser's concern here
		}
		za, _, okA := evalGaussianConstant(substituteSymbolAST(a, "x", ast.NewNumberLiteral(big.NewRat(3, 1))))
		zb, _, okB := evalGaussianConstant(substituteSymbolAST(b, "x", ast.NewNumberLiteral(big.NewRat(3, 1))))
		if okA != okB || (okA && (za.re.Cmp(zb.re) != 0 || za.im.Cmp(zb.im) != 0)) {
			t.Errorf("%q and %q read back differently", in, got)
		}
	}
}

func TestLCMAndGCDStringsNormalised(t *testing.T) {
	for _, c := range []struct{ p, q, v, lcm, gcd string }{
		{"x^2-1", "x^2+2*x+1", "x", "x^3 + x^2 - x - 1", "x + 1"},
		{"4", "6", "x", "12", "1"},
		{"2*x", "3*x^2", "x", "x^2", "x"},
		{"x*y", "y^2", "x", "x", "1"},
		{"x*y", "y^2", "y", "y^2", "y"},
		{"x/2+1", "x^2-4", "x", "x^2 - 4", "x + 2"},
		{"1/2", "1/3", "x", "1", "1"},
		{"3/4", "5/6", "x", "15/2", "1"},
		{"a*x+1", "x", "x", "a*x^2 + x", "1"},
		{"x^3-1", "x^2-1", "x", "x^4 + x^3 - x - 1", "x - 1"},
		{"x", "0", "x", "0", "x"},
	} {
		l, err := LCMString(c.p, c.q, c.v)
		if err != nil || l != c.lcm {
			t.Errorf("lcm(%s, %s) = %q (%v), want %q", c.p, c.q, l, err, c.lcm)
		}
		g, err := GCDString(c.p, c.q, c.v)
		if err != nil || g != c.gcd {
			t.Errorf("gcd(%s, %s) = %q (%v), want %q", c.p, c.q, g, err, c.gcd)
		}
		// lcm*gcd = p*q up to a nonzero constant: the quotient has no symbol.
		if l == "0" || c.lcm == "12" || strings.Contains(c.p, "/") {
			continue
		}
		ratio, err := SimplifyString("(("+c.p+")*("+c.q+"))/(("+l+")*("+g+"))", c.v)
		if err != nil {
			t.Errorf("lcm*gcd check for %s, %s: %v", c.p, c.q, err)
			continue
		}
		if c.v == "x" && !strings.Contains(c.p+c.q, "y") && strings.ContainsAny(ratio, "x") {
			t.Errorf("lcm(%s, %s)*gcd = %s times p*q, not a constant", c.p, c.q, ratio)
		}
	}
}

func TestGosperPolynomialTerms(t *testing.T) {
	for term, want := range map[string]string{
		"1": "k", "3": "3*k", "a": "", "2*k+1": "k^2", "k": "", "(2*k+1)^2": "", "5*k-3": "", "1/((2*k+1)*(2*k+3))": "",
		"3*k^2 - k/2 + 7": "", "1/((3*k+1)*(3*k+4))": "", "a*k+b": "",
	} {
		anti, ok, err := GosperSummationString(term, "k")
		if err != nil || !ok {
			t.Errorf("gosper %q: ok %v, error %v", term, ok, err)
			continue
		}
		if want != "" && anti != want {
			t.Errorf("gosper %q = %q, want %q", term, anti, want)
		}
		// S(k+1) - S(k) = term, exactly.
		shifted, err := SubsExprString(anti, map[string]string{"k": "(k + 1)"})
		if err != nil {
			t.Fatalf("gosper %q: %v", term, err)
		}
		diff, err := SimplifyString("("+shifted+") - ("+anti+") - ("+term+")", "k")
		if err != nil || strings.TrimSpace(diff) != "0" {
			t.Errorf("gosper %q = %q: S(k+1) - S(k) - term = %q (%v)", term, anti, diff, err)
		}
	}
	if _, ok, err := GosperSummationString("1/k", "k"); ok || err != nil {
		t.Errorf("gosper 1/k: ok %v, error %v; want a clean decline", ok, err)
	}
}

func TestDsolveIntegrateRefusesVerdicts(t *testing.T) {
	for _, integrand := range []string{"t^t", "exp(log(t)*t)", "1/abs(t)", "1/t^t"} {
		if text, err := dsolveIntegrate(integrand, "t"); err == nil {
			t.Errorf("dsolveIntegrate(%q) = %q, want an error", integrand, text)
		}
	}
	for _, integrand := range []string{"t", "cos(t)", "1/t", "exp(t^2)"} {
		text, err := dsolveIntegrate(integrand, "t")
		if err != nil || strings.Contains(text, "Non") || strings.TrimSpace(text) == "" {
			t.Errorf("dsolveIntegrate(%q) = %q, %v", integrand, text, err)
		}
	}
	for _, ode := range []string{"y'=abs(y)", "y'=t^t", "y'=t^t*y", "y'=y^y", "y'+y/t=t^t"} {
		out, err := DSolveString(ode, "y", "t")
		if strings.Contains(out, "Non") || strings.Contains(out, "elementary") {
			t.Errorf("DSolveString(%q) = %q (%v): a verdict text inside the output", ode, out, err)
		}
	}
}
