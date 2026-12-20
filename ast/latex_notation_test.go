package ast_test

import (
	"ferratica/ast"
	"testing"
)

// TestFormatLaTeXNotation: the notation forms, each against the form FormatLaTeX keeps.
func TestFormatLaTeXNotation(t *testing.T) {
	cases := []struct{ in, plain, notation string }{
		// Constants of integration and other indexed names get a subscript.
		{"C1*exp(-x)+C2", `C1 \cdot e^{-x} + C2`, `C_{1} \cdot e^{-x} + C_{2}`},
		{"x12^2", `x12^{2}`, `x_{12}^{2}`},
		// A spelled-out Greek letter is its command, with or without an index.
		{"lambda^2-alpha1*Omega", `lambda^{2} - alpha1 \cdot Omega`, `\lambda^{2} - \alpha_{1} \cdot \Omega`},
		// Other names print as written, and so does a name that only starts like a Greek one.
		{"rate*lambdax", `rate \cdot lambdax`, `rate \cdot lambdax`},
		// x_1 and x1 are different symbols and stay different.
		{"x_1+x1", `x_1 + x1`, `x\_1 + x_{1}`},
		{"abs(x)/abs(x-1)", `\frac{\operatorname{abs}\left(x\right)}{\operatorname{abs}\left(x - 1\right)}`, `\frac{\left|x\right|}{\left|x - 1\right|}`},
		{"cbrt(2)*cbrt(x+1)", `\operatorname{cbrt}\left(2\right) \cdot \operatorname{cbrt}\left(x + 1\right)`, `\sqrt[3]{2} \cdot \sqrt[3]{x + 1}`},
		// One argument: the gamma function in every spelling. Two: GAMMA and Gamma are the upper
		// incomplete function and gamma the lower one, and they do not print alike.
		{"GAMMA(s, z) - gamma(s, z)", `\operatorname{GAMMA}\left(s, z\right) - \operatorname{gamma}\left(s, z\right)`, `\Gamma\left(s, z\right) - \gamma\left(s, z\right)`},
		{"Gamma(s, z) + gamma(x)", `\operatorname{Gamma}\left(s, z\right) + \operatorname{gamma}\left(x\right)`, `\Gamma\left(s, z\right) + \Gamma\left(x\right)`},
		// Neither LaTeX nor KaTeX has \sech or \csch.
		{"sech(x)*csch(x)*coth(x)", `\operatorname{sech}\left(x\right) \cdot \operatorname{csch}\left(x\right) \cdot \coth\left(x\right)`, `\operatorname{sech}\left(x\right) \cdot \operatorname{csch}\left(x\right) \cdot \coth\left(x\right)`},
		{"Gamma(x)*digamma(x)", `\operatorname{Gamma}\left(x\right) \cdot \psi\left(x\right)`, `\Gamma\left(x\right) \cdot \psi\left(x\right)`},
		{"binomial(n, k)", `\operatorname{binomial}\left(n, k\right)`, `\binom{n}{k}`},
		{"factorial(n)", `\operatorname{factorial}\left(n\right)`, `n!`},
		{"factorial(5)", `\operatorname{factorial}\left(5\right)`, `5!`},
		{"factorial(n+1) - 1", `\operatorname{factorial}\left(n + 1\right) - 1`, `\left(n + 1\right)! - 1`},
		{"factorial(n)^2", `\operatorname{factorial}\left(n\right)^{2}`, `(n!)^{2}`},
		// A function named by one letter is that letter; the unit step of ilaplace is u.
		{"f(x)*u(t - 2)", `\operatorname{f}\left(x\right) \cdot \operatorname{u}\left(t - 2\right)`, `f\left(x\right) \cdot u\left(t - 2\right)`},
		// The imaginary unit, which the parser reads as the complex literal 0 + 1i.
		{"x+i", `x + (0 + 1i)`, `x + i`},
		{"(x+i)*(x-i)", `(x + (0 + 1i)) \cdot (x - (0 + 1i))`, `(x + i) \cdot (x - i)`},
		{"2*i*x", `2 \cdot (0 + 1i) \cdot x`, `2 \cdot i \cdot x`},
		// A list of the input syntax.
		{"[a, b/2]", `\operatorname{List}\left(a, \frac{b}{2}\right)`, `\left[a, \frac{b}{2}\right]`},
		{"[]", `\operatorname{List}\left(\right)`, `\left[\,\right]`},
		// One pair of parentheses after a sign, not two.
		{"exp(-x^2)", `e^{-((x^{2}))}`, `e^{-(x^{2})}`},
		{"-(a+b)", `-((a + b))`, `-(a + b)`},
		{"-(1/2)*a", `-((\frac{1}{2})) \cdot a`, `-(\frac{1}{2}) \cdot a`},
	}
	for _, tc := range cases {
		tree := mustParseExpr(t, tc.in)
		if got := ast.FormatLaTeX(tree); got != tc.plain {
			t.Errorf("FormatLaTeX(%s) = %q, want %q", tc.in, got, tc.plain)
		}
		if got := ast.FormatLaTeXNotation(tree); got != tc.notation {
			t.Errorf("FormatLaTeXNotation(%s) = %q, want %q", tc.in, got, tc.notation)
		}
	}
}

// TestFormatLaTeX_PowerOfExponential: exp(x)^2 printed e^{x}^{2}, a double superscript that neither
// LaTeX nor KaTeX accepts. The base is parenthesized, in both forms.
func TestFormatLaTeX_PowerOfExponential(t *testing.T) {
	for in, want := range map[string]string{
		"exp(x)^2":         `(e^{x})^{2}`,
		"exp(x)^exp(x)":    `(e^{x})^{e^{x}}`,
		"exp(exp(x))":      `e^{e^{x}}`,
		"x^2*exp(-x)^n":    `x^{2} \cdot (e^{-x})^{n}`,
		"sin(x)^2":         `\sin\left(x\right)^{2}`,
		"(1/2)^n+(-1)^n":   `(\frac{1}{2})^{n} + (-1)^{n}`,
		"(x^2)^3+2^(3^x)":  `(x^{2})^{3} + 2^{3^{x}}`,
		"1/(x^2+1)^(3/2)":  `\frac{1}{(x^{2} + 1)^{\frac{3}{2}}}`,
		"a-(b-c)-(d+e)*f":  `a - (b - c) - (d + e) \cdot f`,
		"a/(b/c)/(d*e)^-1": `\frac{\frac{a}{\frac{b}{c}}}{(d \cdot e)^{-1}}`,
	} {
		tree := mustParseExpr(t, in)
		if got := ast.FormatLaTeX(tree); got != want {
			t.Errorf("FormatLaTeX(%s) = %q, want %q", in, got, want)
		}
		if got := ast.FormatLaTeXNotation(tree); got != want {
			t.Errorf("FormatLaTeXNotation(%s) = %q, want %q", in, got, want)
		}
	}
}
