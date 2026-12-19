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

// TestFormatLaTeX_SpecialFunctionNamesAreDefined: LaTeX and KaTeX have no \erf, \erfc, \Si, \Ci, \Ei
// or \li, so a command of that name does not compile. Every function without a LaTeX command of its
// own is an \operatorname, in its usual spelling.
func TestFormatLaTeX_SpecialFunctionNamesAreDefined(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"erf(x)", `\operatorname{erf}\left(x\right)`},
		{"erfc(x)", `\operatorname{erfc}\left(x\right)`},
		{"Si(x)", `\operatorname{Si}\left(x\right)`},
		{"Ci(x)", `\operatorname{Ci}\left(x\right)`},
		{"Ei(x)", `\operatorname{Ei}\left(x\right)`},
		{"li(x)", `\operatorname{li}\left(x\right)`},
		// Variations: the neighbours that were already operator names, and a compound answer.
		{"erfi(x)", `\operatorname{erfi}\left(x\right)`},
		{"Shi(x)", `\operatorname{Shi}\left(x\right)`},
		{"Chi(x)", `\operatorname{Chi}\left(x\right)`},
		{"exp(x)*log(x) - Ei(x)", `e^{x} \cdot \log\left(x\right) - \operatorname{Ei}\left(x\right)`},
	} {
		got := ast.FormatLaTeX(mustParseExpr(t, tc.in))
		if got != tc.want {
			t.Errorf("FormatLaTeX(%s) = %s, want %s", tc.in, got, tc.want)
		}
	}
	// No function name is written as a command LaTeX does not define.
	undefined := regexp.MustCompile(`\\(erf|erfc|erfi|si|ci|ei|li|Si|Ci|Ei|Shi|Chi|shi|chi)\b`)
	for _, in := range []string{"erf(x)+erfc(x)+erfi(x)", "Si(x)*Ci(x)", "Ei(x)/li(x)", "Shi(x)-Chi(x)", "x*erf(Si(Ei(x)))"} {
		if got := ast.FormatLaTeX(mustParseExpr(t, in)); undefined.MatchString(got) {
			t.Errorf("FormatLaTeX(%s) = %s has an undefined command", in, got)
		}
	}
}
