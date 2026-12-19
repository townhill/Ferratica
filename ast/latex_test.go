package ast_test

import (
	"ferratica/ast"
	"ferratica/parser"
	"regexp"
	"strings"
	"testing"
)

func mustParseExpr(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) failed: %v", s, errs[0])
	}
	return e
}

func TestFormatLaTeX_BasicRational(t *testing.T) {
	e := mustParseExpr(t, "1/(x^2+1)")
	got := ast.FormatLaTeX(e)
	if !strings.Contains(got, `\frac{1}{`) {
		t.Fatalf("expected fraction latex, got %q", got)
	}
	if !strings.Contains(got, `x^{2}`) {
		t.Fatalf("expected power latex, got %q", got)
	}
}

func TestFormatLaTeX_Functions(t *testing.T) {
	e := mustParseExpr(t, "exp(x)*sin(x)")
	got := ast.FormatLaTeX(e)
	if !strings.Contains(got, `e^{x}`) {
		t.Fatalf("expected exp latex, got %q", got)
	}
	if !strings.Contains(got, `\sin\left(x\right)`) {
		t.Fatalf("expected sin latex, got %q", got)
	}
}

// TestFormatLaTeX_NamedConstants: pi (and π) is typeset as \pi, never as the italic letters p i;
// e stays a letter, and ordinary symbols, Greek or multi-letter, print as written.
func TestFormatLaTeX_NamedConstants(t *testing.T) {
	cases := []struct{ in, want string }{
		{"pi", `\pi`},
		{"π", `\pi`},
		{"2/pi", `\frac{2}{\pi}`},
		{"1/sqrt(2/pi)", `\frac{1}{\sqrt{\frac{2}{\pi}}}`},
		{"pi*x", `\pi \cdot x`},
		{"x*pi", `x \cdot \pi`},
		{"pi x", `\pi \cdot x`},
		{"pi^x", `\pi^{x}`},
		{"x^pi", `x^{\pi}`},
		{"sin(pi*x)", `\sin\left(\pi \cdot x\right)`},
		// e stays a letter. (The parser reads a bare i or I as the complex literal 0 + 1i, so i never
		// reaches FormatLaTeX as a symbol.)
		{"e^x + e", `e^{x} + e`},
		{"E + Pi + EulerGamma", `E + Pi + EulerGamma`},
		{"alpha + theta + spin + pi2", `alpha + theta + spin + pi2`},
	}
	for _, tc := range cases {
		if got := ast.FormatLaTeX(mustParseExpr(t, tc.in)); got != tc.want {
			t.Errorf("FormatLaTeX(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

// TestFormatLaTeX_ConstantNeverRunsIntoALetter: a control word ends at the first non-letter, so \pi
// followed by a letter would read as an undefined command (\pix). FormatLaTeX must keep a separator
// after it in every context.
func TestFormatLaTeX_ConstantNeverRunsIntoALetter(t *testing.T) {
	gluedCommand := regexp.MustCompile(`\\pi[A-Za-z]`)
	for _, in := range []string{
		"pi*x", "pi x", "2*pi*x*y", "pi*exp(x)", "pi*sin(x)", "pi*erf(x)", "pi*log(x)", "pi*FresnelS(x)",
		"pi^2*x", "x/pi*y", "pi*(x + 1)", "-pi*x", "pi*pi", "sqrt(pi)*x", "pi*e", "pi*i",
	} {
		if got := ast.FormatLaTeX(mustParseExpr(t, in)); gluedCommand.MatchString(got) {
			t.Errorf("FormatLaTeX(%q) = %q: \\pi runs into a letter", in, got)
		}
	}
}

func TestLaTeXSymbolName(t *testing.T) {
	for name, want := range map[string]string{"pi": `\pi`, "π": `\pi`, "e": "e", "i": "i", "I": "I", "Pi": "Pi", "x": "x", "alpha": "alpha"} {
		if got := ast.LaTeXSymbolName(name); got != want {
			t.Errorf("LaTeXSymbolName(%q) = %q, want %q", name, got, want)
		}
	}
}
