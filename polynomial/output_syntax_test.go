package polynomial

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func requireMathPNGRenderer(t *testing.T) {
	t.Helper()
	if _, err := exec.LookPath("pdflatex"); err != nil {
		t.Skip("pdflatex not available in PATH")
	}
	if _, err := exec.LookPath("magick"); err == nil {
		return
	}
	if _, err := exec.LookPath("convert"); err == nil {
		return
	}
	t.Skip("ImageMagick (magick/convert) not available in PATH")
}

func TestParseOutputSyntax(t *testing.T) {
	cases := []struct {
		in      string
		want    OutputSyntax
		wantErr bool
	}{
		{"", OutputSyntaxText, false},
		{"text", OutputSyntaxText, false},
		{"latex", OutputSyntaxLaTeX, false},
		{"LaTeX", OutputSyntaxLaTeX, false},
		{"png", OutputSyntaxPNG, false},
		{"bad", "", true},
	}

	for _, tc := range cases {
		got, err := ParseOutputSyntax(tc.in)
		if tc.wantErr {
			if err == nil {
				t.Fatalf("ParseOutputSyntax(%q): expected error", tc.in)
			}
			continue
		}
		if err != nil {
			t.Fatalf("ParseOutputSyntax(%q): unexpected error: %v", tc.in, err)
		}
		if got != tc.want {
			t.Fatalf("ParseOutputSyntax(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestRenderIntegrationOutput_LaTeXBasic(t *testing.T) {
	in := "(1/2)*log(x)"
	got := RenderIntegrationOutput(in, OutputSyntaxLaTeX)
	if !strings.Contains(got, `\frac{1}{2}`) {
		t.Fatalf("expected rational coefficient in latex, got %q", got)
	}
	if !strings.Contains(got, `\log\left(x\right)`) {
		t.Fatalf("expected log in latex, got %q", got)
	}
}

func TestRenderIntegrationOutput_LaTeXSigma(t *testing.T) {
	in := `A + Σ_{z: z^2 + 1 = 0} z*log(x-z)`
	got := RenderIntegrationOutput(in, OutputSyntaxLaTeX)
	if strings.Contains(got, "Σ_{") {
		t.Fatalf("expected sigma converted to latex sum, got %q", got)
	}
	if !strings.Contains(got, `\sum_{\text{z: z\textasciicircum{}2 + 1 = 0}}`) {
		t.Fatalf("expected sum subscript in latex, got %q", got)
	}
	if !strings.Contains(got, `\log`) {
		t.Fatalf("expected log term in latex, got %q", got)
	}
	if !strings.Contains(got, `\textasciicircum{}`) {
		t.Fatalf("expected escaped caret in sigma subscript text, got %q", got)
	}
}

func TestRenderIntegrationOutputWithContext_PNG(t *testing.T) {
	requireMathPNGRenderer(t)

	tempDir := t.TempDir()
	t.Setenv("BL_OUTPUT_IMAGE_DIR", tempDir)

	path, err := RenderIntegrationOutputWithContext("1/(x^2+1)", "x", "arctan(x)", OutputSyntaxPNG)
	if err != nil {
		t.Fatalf("RenderIntegrationOutputWithContext png error: %v", err)
	}
	if filepath.Ext(path) != ".png" {
		t.Fatalf("expected .png path, got %q", path)
	}
	info, statErr := os.Stat(path)
	if statErr != nil {
		t.Fatalf("expected png file at %q: %v", path, statErr)
	}
	if info.Size() == 0 {
		t.Fatalf("png file is empty at %q", path)
	}
}

func TestRenderIntegrationOutputWithContext_PNGSigmaSubscriptPowers(t *testing.T) {
	requireMathPNGRenderer(t)

	tempDir := t.TempDir()
	t.Setenv("BL_OUTPUT_IMAGE_DIR", tempDir)

	rendered := `A + Σ_{z: -473344*z^6 + 8803984001793765120*z^4 + 1 = 0} z*log(x-z)`
	path, err := RenderIntegrationOutputWithContext("(x^21-39*x^7-101)/(x^3-x^2+x-9)*sqrt(x)", "x", rendered, OutputSyntaxPNG)
	if err != nil {
		t.Fatalf("RenderIntegrationOutputWithContext png sigma error: %v", err)
	}
	if filepath.Ext(path) != ".png" {
		t.Fatalf("expected .png path, got %q", path)
	}
	info, statErr := os.Stat(path)
	if statErr != nil {
		t.Fatalf("expected png file at %q: %v", path, statErr)
	}
	if info.Size() == 0 {
		t.Fatalf("png file is empty at %q", path)
	}
}

func TestRenderIntegrationOutputWithContext_IncompleteBetaShowsHypergeometricEquivalent(t *testing.T) {
	got, err := RenderIntegrationOutputWithContext(
		"x^(1/15)*(1-x)^(1/20)",
		"x",
		"IncompleteBeta(16/15, 21/20, x)",
		OutputSyntaxText,
	)
	if err != nil {
		t.Fatalf("RenderIntegrationOutputWithContext text error: %v", err)
	}
	if !strings.Contains(got, "IncompleteBeta(16/15, 21/20, x)") {
		t.Fatalf("expected IncompleteBeta form in output, got %q", got)
	}
	if !strings.Contains(got, "Hypergeometric2F1(") {
		t.Fatalf("expected Hypergeometric2F1 equivalent in output, got %q", got)
	}
	if !strings.Contains(got, "15/16") {
		t.Fatalf("expected rational prefactor in output, got %q", got)
	}
}

func TestFormatExpressionInlineLaTeX_Equality(t *testing.T) {
	in := "IncompleteBeta(16/15, 21/20, x) = (15/16)*x^(16/15)*Hypergeometric2F1(-1/20,16/15,31/15,x)"
	got := FormatExpressionInlineLaTeX(in)
	if !strings.Contains(got, "=") {
		t.Fatalf("expected equality in latex output, got %q", got)
	}
	if !strings.Contains(got, `\frac{15}{16}`) {
		t.Fatalf("expected rational coefficient in latex, got %q", got)
	}
	if !strings.Contains(got, `\mathrm{IncompleteBeta}`) && !strings.Contains(got, `IncompleteBeta`) {
		t.Fatalf("expected IncompleteBeta in latex, got %q", got)
	}
	if !strings.Contains(got, `\mathrm{Hypergeometric2F1}`) && !strings.Contains(got, `Hypergeometric2F1`) {
		t.Fatalf("expected Hypergeometric2F1 in latex, got %q", got)
	}
}

func TestBuildDisplayEquationLaTeX_WrapsLongResult(t *testing.T) {
	expr := "(x^21-39*x^7-101)/(x^3-x^2+x-9)*sqrt(x)"
	variable := "x"
	rendered := "(2/39)*x^19 + (2/37)*x^18 + (16/33)*x^16 + (34/31)*x^15 + (18/29)*x^14 + (128/27)*x^13 + (416/25)*x^12 + 5520530*sqrt(x)"
	got := buildDisplayEquationLaTeX(expr, variable, rendered)
	if !strings.Contains(got, `\begin{aligned}`) {
		t.Fatalf("expected aligned env for long equation, got %q", got)
	}
	if !strings.Contains(got, `\\`) {
		t.Fatalf("expected line breaks in wrapped equation, got %q", got)
	}
	if !strings.Contains(got, `&\quad`) {
		t.Fatalf("expected continuation indentation, got %q", got)
	}
	if !strings.Contains(got, `&= \\`) {
		t.Fatalf("expected first aligned line to end at equals sign, got %q", got)
	}
	if strings.Contains(got, `&= \frac`) {
		t.Fatalf("expected first RHS term on continuation line, got %q", got)
	}
}

func TestSplitTopLevelSignedTerms_DoesNotSplitSigmaSubscript(t *testing.T) {
	in := `A + Σ_{z: z^2 + 1 = 0} z*log(x-z) + B`
	terms := splitTopLevelSignedTerms(in)
	if len(terms) != 3 {
		t.Fatalf("expected 3 top-level terms, got %d (%v)", len(terms), terms)
	}
	if terms[1].term != `Σ_{z: z^2 + 1 = 0} z*log(x-z)` {
		t.Fatalf("unexpected sigma term split: %#v", terms[1])
	}
}

func TestSplitSignedTermsAtMaxParenDepth_SplitsCompactForm(t *testing.T) {
	in := `a+b-c+d`
	terms := splitSignedTermsAtMaxParenDepth(in, 0)
	if len(terms) != 4 {
		t.Fatalf("expected 4 compact terms, got %d (%v)", len(terms), terms)
	}
	if terms[1].sign != "+" || terms[1].term != "b" {
		t.Fatalf("unexpected term[1]: %#v", terms[1])
	}
	if terms[2].sign != "-" || terms[2].term != "c" {
		t.Fatalf("unexpected term[2]: %#v", terms[2])
	}
}

func TestSplitSignedTermsAtMaxParenDepth_SplitsParenthesizedSumAtDepth1(t *testing.T) {
	in := `((2/39)*x^19+(2/37)*x^18+(16/33)*x^16)*sqrt(x)+B`
	terms := splitSignedTermsAtMaxParenDepth(in, 1)
	if len(terms) < 4 {
		t.Fatalf("expected multiple depth-1 splits, got %d (%v)", len(terms), terms)
	}
}

// TestRenderIntegrationOutput_LaTeXNamedConstants: pi is typeset as \pi in the parsed path, in a
// sum over roots, and in the fallback for text the parser rejects, where only whole identifier
// tokens are replaced (spin and pi2 are not pi).
func TestRenderIntegrationOutput_LaTeXNamedConstants(t *testing.T) {
	cases := []struct{ in, want string }{
		{"1/sqrt(2/pi)*FresnelS(sqrt(2/pi)*x)", `\frac{1}{\sqrt{\frac{2}{\pi}}} \cdot \operatorname{FresnelS}\left(\sqrt{\frac{2}{\pi}} \cdot x\right)`},
		{"(sqrt(π)/2)*erf(x)", `\frac{\sqrt{\pi}}{2} \cdot \operatorname{erf}\left(x\right)`},
		// The parser rejects ';' and '?', so these take the fallback.
		{"pi*x + spin*pi2 + π ;", `\pi \cdot x + spin \cdot pi2 + \pi ;`},
		{"2pi ? x", `2\pi ? x`},
		{"Undecided: no elementary antiderivative found", "Undecided: no elementary antiderivative found"},
	}
	for _, tc := range cases {
		if got := RenderIntegrationOutput(tc.in, OutputSyntaxLaTeX); got != tc.want {
			t.Errorf("RenderIntegrationOutput(%q, latex) = %q, want %q", tc.in, got, tc.want)
		}
	}
	sum := RenderIntegrationOutput(`Σ_{z: z^2 + 1 = 0} pi*z*log(x-z)`, OutputSyntaxLaTeX)
	if !strings.Contains(sum, `\pi \cdot z`) {
		t.Errorf("sum over roots: %q does not typeset pi in its term", sum)
	}
}
