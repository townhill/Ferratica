package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// TestResultLaTeX: results in the input syntax, each with the LaTeX of its tree.
func TestResultLaTeX(t *testing.T) {
	for in, want := range map[string]string{
		"sin(x) + x*cos(x)":                   `\sin\left(x\right) + x \cdot \cos\left(x\right)`,
		"1 - 1/2*x^2 + 1/24*x^4 - 1/720*x^6":  `1 - \frac{1}{2} \cdot x^{2} + \frac{1}{24} \cdot x^{4} - \frac{1}{720} \cdot x^{6}`,
		"(3*k + 1)*(4*k + 1)*(k - 1)":         `(3 \cdot k + 1) \cdot (4 \cdot k + 1) \cdot (k - 1)`,
		"-2*x*(x - 1)^2":                      `-2 \cdot x \cdot (x - 1)^{2}`,
		"(x - 1)/(x + 1)^3":                   `\frac{x - 1}{(x + 1)^{3}}`,
		"(-b + sqrt(-4*a*c + b^2))/(2*a)":     `\frac{-b + \sqrt{-4 \cdot a \cdot c + b^{2}}}{2 \cdot a}`,
		"2*n*pi - 1/3*pi":                     `2 \cdot n \cdot \pi - \frac{1}{3} \cdot \pi`,
		"C1*(exp(-1/4*t)*cos(3*t))":           `C_{1} \cdot e^{\frac{-1}{4} \cdot t} \cdot \cos\left(3 \cdot t\right)`,
		"1/-((t+C1))":                         `\frac{1}{-(t + C_{1})}`,
		"exp(1)":                              `e^{1}`,
		"((-1 + sqrt(-3))/2)*(cbrt(2))":       `\frac{-1 + \sqrt{-3}}{2} \cdot \sqrt[3]{2}`,
		"abs(x)/x":                            `\frac{\left|x\right|}{x}`,
		"exp(s^2/(4))*erfc(s/(2))/s":          `\frac{e^{\frac{s^{2}}{4}} \cdot \operatorname{erfc}\left(\frac{s}{2}\right)}{s}`,
		"x*Hypergeometric1F1(1/2, 3/2, x^2)":  `x \cdot \operatorname{Hypergeometric1F1}\left(\frac{1}{2}, \frac{3}{2}, x^{2}\right)`,
		"exp(x)*log(x) - Ei(x)":               `e^{x} \cdot \log\left(x\right) - \operatorname{Ei}\left(x\right)`,
		"RootOf(x^5 - x + 1, 0)":              `\operatorname{RootOf}\left(x^{5} - x + 1, 0\right)`,
		"a*d - a*lambda - b*c + lambda^2":     `a \cdot d - a \cdot \lambda - b \cdot c + \lambda^{2}`,
		"(x + i)*(x - i)":                     `(x + i) \cdot (x - i)`,
		"  x  ":                               `x`,
		"oo":                                  `\infty`,
		"-oo":                                 `-\infty`,
		"-kroneckerdelta(n) + 2^n":            `-\operatorname{kroneckerdelta}\left(n\right) + 2^{n}`,
		"((1+sqrt(5))/2)^n":                   `(\frac{1 + \sqrt{5}}{2})^{n}`,
		"1/(a*(1 + (x/a)^2))":                 `\frac{1}{a \cdot (1 + (\frac{x}{a})^{2})}`,
		"factorial(n+1) - 1":                  `\left(n + 1\right)! - 1`,
		"x^(-1/2)":                            `x^{\frac{-1}{2}}`,
		"(a^b)^c + a^(b^c) + a^b^c":           `(a^{b})^{c} + a^{b^{c}} + a^{b^{c}}`,
		"-x^2 + (-x)^2 - (x - 1) - -y":        `-(x^{2}) + (-x)^{2} - (x - 1) - -y`,
		"1/2/x + 1/(2/x) + 1/(2*x) + (1/2)*x": `\frac{\frac{1}{2}}{x} + \frac{1}{\frac{2}{x}} + \frac{1}{2 \cdot x} + \frac{1}{2} \cdot x`,
		"log(1+tan(3*t)^2)":                   `\log\left(1 + \tan\left(3 \cdot t\right)^{2}\right)`,
	} {
		got, ok := ResultLaTeX(in)
		if !ok || got != want {
			t.Errorf("ResultLaTeX(%q) = %q, %v; want %q", in, got, ok, want)
		}
	}
}

// TestResultLaTeXDeclines: what is not one exactly read expression has no LaTeX at all, rather than
// LaTeX for something close to it.
func TestResultLaTeXDeclines(t *testing.T) {
	for _, in := range []string{
		"",
		"undefined",          // a limit that does not exist: a status, not a symbol
		"Does not exist",     // prose
		"no solution",        //
		"true",               // a truth value
		"oo + 1",             // an infinity inside an expression
		"x + undefined",      //
		"0.5*x",              // a decimal: the tree holds 1/2, the text does not
		"1.4142135623730951", //
		"x +",                // does not parse
		"2*n*pi (n != 0)",    // a solution with its condition is not an expression
		"x = 1",              // an equation
		"y(t) = C1",          //
		"x, y",               // two expressions
		"é + 1",              // a letter KaTeX's strict mode refuses in math
		"a + b]",             // unbalanced
		"2x",                 // a product without its sign: results write 2*x
		"(a)(b)",             //
		"2(x + 1)",           //
		"x y",                //
	} {
		if got, ok := ResultLaTeX(in); ok {
			t.Errorf("ResultLaTeX(%q) = %q, want it declined", in, got)
		}
	}
}

// TestResultLaTeXRootSum: a sum over the roots of a polynomial, as iztrans prints it. The condition
// is typeset, and a form in which the reach of the sum is not determined is declined.
func TestResultLaTeXRootSum(t *testing.T) {
	for in, want := range map[string]string{
		"Σ_{r: r^3-r-1 = 0} (-6/23*r^2+9/23*r+4/23)*r^n": `\sum_{r \,:\, r^{3} - r - 1 = 0} (\frac{-6}{23} \cdot r^{2} + \frac{9}{23} \cdot r + \frac{4}{23}) \cdot r^{n}`,
		"2^n + Σ_{z: z^2 + z + 3 = 0} z*log(x - z)":      `2^{n} + \sum_{z \,:\, z^{2} + z + 3 = 0} z \cdot \log\left(x - z\right)`,
		"Σ_{z:z^5-1=0} ((z-1)/(5*z^4))*log(x - z)":       `\sum_{z \,:\, z^{5} - 1 = 0} \frac{z - 1}{5 \cdot z^{4}} \cdot \log\left(x - z\right)`,
	} {
		got, ok := ResultLaTeX(in)
		if !ok || got != want {
			t.Errorf("ResultLaTeX(%q) = %q, %v; want %q", in, got, ok, want)
		}
	}
	for _, in := range []string{
		"Σ_{r: r^3-r-1 = 0} r^n - kroneckerdelta(n)", // does the sum reach over the second term?
		"Σ_{r: r^3-r-1 = 0} -r^n",                    //
		"Σ_{r: r^3-r-1 = 1} r^n",                     // not a root condition
		"Σ_{r: r^3-r-1 = 0}",                         // no summand
		"Σ_{r r^3 = 0} r^n",                          // no variable
		"2*Σ_{r: r^2-2 = 0} r^n",                     // a sum that is not at the start of its term
		"Σ_{r: r^2-2 = 0} Σ_{s: s^2-3 = 0} r*s",      // nested
	} {
		if got, ok := ResultLaTeX(in); ok {
			t.Errorf("ResultLaTeX(%q) = %q, want it declined", in, got)
		}
	}
}

func TestConditionLaTeX(t *testing.T) {
	for in, want := range map[string]string{
		"n != 0":          `n \neq 0`,
		"abs(r) < 1":      `\left|r\right| < 1`,
		"t > 0":           `t > 0`,
		"a*d - b*c != 0":  `a \cdot d - b \cdot c \neq 0`,
		"x <= pi/2":       `x \le \frac{\pi}{2}`,
		"x >= -oo":        `x \ge -\infty`,
		"f(a, b) = g(c)":  `f\left(a, b\right) = g\left(c\right)`,
		"(a + b)*c != C1": `(a + b) \cdot c \neq C_{1}`,
	} {
		got, ok := ConditionLaTeX(in)
		if !ok || got != want {
			t.Errorf("ConditionLaTeX(%q) = %q, %v; want %q", in, got, ok, want)
		}
	}
	for _, in := range []string{"", "n", "0 < x < 1", "x != ", "!= 0", "x < y)", "x and y > 0"} {
		if got, ok := ConditionLaTeX(in); ok {
			t.Errorf("ConditionLaTeX(%q) = %q, want it declined", in, got)
		}
	}
}

func TestLaTeXListAndMatrix(t *testing.T) {
	if got := LaTeXList([]string{"1", `\frac{1}{2}`}); got != `\left[1, \frac{1}{2}\right]` {
		t.Errorf("LaTeXList = %q", got)
	}
	if got := LaTeXList(nil); got != `\left[\,\right]` {
		t.Errorf("LaTeXList of nothing = %q", got)
	}
	got, ok := LaTeXMatrix([][]string{{"-2", "1"}, {`\frac{3}{2}`, `\frac{-1}{2}`}})
	if want := `\begin{bmatrix}-2 & 1 \\ \frac{3}{2} & \frac{-1}{2}\end{bmatrix}`; !ok || got != want {
		t.Errorf("LaTeXMatrix = %q, %v; want %q", got, ok, want)
	}
	for _, rows := range [][][]string{nil, {{}}, {{"1", "2"}, {"3"}}} {
		if got, ok := LaTeXMatrix(rows); ok {
			t.Errorf("LaTeXMatrix(%v) = %q, want it declined", rows, got)
		}
	}
}

// TestResultLaTeXReadsBackToTheSameValue: the LaTeX of a result, read by the engine's LaTeX reader
// (ParseLaTeXString), has the value of the result at sample points. This checks the printing of
// signs, fractions, powers and groupings against a reader that shares no code with the printer.
// The reader does not know C_{1}, |x| or a cube root, and it reads a number of several digits in
// braces as a product of its digits (\frac{1}{10} as 1/(1*0)), so the expressions here avoid them.
func TestResultLaTeXReadsBackToTheSameValue(t *testing.T) {
	point := map[string]complex128{"x": 0.37 + 0.11i, "a": 1.3, "b": -0.7 + 0.2i, "c": 2.1, "t": 0.6, "n": 3, "s": 1.9 - 0.3i}
	value := func(expr string) complex128 {
		t.Helper()
		ev, err := NewAnswerEvaluator(expr, "")
		if err != nil {
			t.Fatalf("cannot read %q: %v", expr, err)
		}
		v := ev.Eval(point)
		if v.Err != "" {
			t.Fatalf("%q has no value: %s", expr, v.Err)
		}
		re, _ := v.Re.Float64()
		im, _ := v.Im.Float64()
		return complex(re, im)
	}
	for _, in := range []string{
		"sin(x) + x*cos(x)",
		"(-b + sqrt(-4*a*c + b^2))/(2*a)",
		"-2*x*exp(-x^2)*log(x) + exp(-x^2)/x",
		"(x*x/sqrt(1 + x^2) - sqrt(1 + x^2))/x^2",
		"1/(a*(1 + (x/a)^2))",
		"1/2*(((1+sqrt(5))/2)^n+((1-sqrt(5))/2)^n)-1/5*sqrt(5)*(((1+sqrt(5))/2)^n-((1-sqrt(5))/2)^n)",
		"1/(3*(x + 1)) + (-x + 2)/(3*(x^2 - x + 1))",
		"-9*a^2*x^2 + 8*a*b*c*x - 4*a*c^3 - 4*b^3*x + b^2*c^2",
		"1 - 1/2*x^2 + 1/4*x^4 - 1/7*x^6",
		"(x - 1) - 1/2*(x - 1)^2 + 1/3*(x - 1)^3 - 1/4*(x - 1)^4",
		"-(1/2)*a^2 + (1/2)*b^2",
		"1/-((t+a))",
		"(a*x^(n+1) - a)/(x - 1)",
		"a - (b - c) - (x + t)*s/(a/b/c) + (-x)^2 - -x^2 + 2^-n",
		"exp(x)^2/exp(-(x/2))^3 + (x^2)^(1/3) + x^(2^(1/3))",
		"3/(s^2 + 4*s + 7) - s/(s-2)^2*(1/s)",
	} {
		latex, ok := ResultLaTeX(in)
		if !ok {
			t.Errorf("ResultLaTeX(%q) declined", in)
			continue
		}
		back, err := ParseLaTeXString(latex)
		if err != nil {
			t.Errorf("%q: the LaTeX %q does not read back: %v", in, latex, err)
			continue
		}
		// The reader writes Euler's number as the symbol e.
		back = strings.ReplaceAll(back, "e^(", "exp(1)^(")
		if want, got := value(in), value(back); cmplx.Abs(want-got) > 1e-9*(1+cmplx.Abs(want)) {
			t.Errorf("%q = %v, but its LaTeX %q reads back as %q = %v", in, want, latex, back, got)
		}
	}
}

// TestResultLaTeXLengthLimit: a result up to MaxResultLaTeXLength bytes is typeset, a longer one is
// declined whole.
func TestResultLaTeXLengthLimit(t *testing.T) {
	sum := func(terms int) string {
		parts := make([]string, terms)
		for i := range parts {
			parts[i] = "x^7"
		}
		return strings.Join(parts, " + ")
	}
	short, long := sum(MaxResultLaTeXLength/6), sum(MaxResultLaTeXLength/6+1)
	if len(short) > MaxResultLaTeXLength || len(long) <= MaxResultLaTeXLength {
		t.Fatalf("the test texts have %d and %d bytes", len(short), len(long))
	}
	if latex, ok := ResultLaTeX(short); !ok || strings.Count(latex, "x^{7}") != MaxResultLaTeXLength/6 {
		t.Errorf("a result of %d bytes was not typeset", len(short))
	}
	if _, ok := ResultLaTeX(long); ok {
		t.Errorf("a result of %d bytes was typeset", len(long))
	}
}

// TestAnswerLaTeX: an antiderivative is typeset in the notation of ResultLaTeX, and where that
// declines it is typeset as before, so no answer is left without LaTeX.
func TestAnswerLaTeX(t *testing.T) {
	for _, tc := range []struct{ text, want string }{
		{"(1/2)*x*abs(x)", `\frac{1}{2} \cdot x \cdot \left|x\right|`},
		{"(3/4)*x*cbrt(x)", `\frac{3}{4} \cdot x \cdot \sqrt[3]{x}`},
		{"C1*exp(alpha*x)", `C_{1} \cdot e^{\alpha \cdot x}`},
		{"sqrt(pi)*erf(x)/2", `\frac{\sqrt{\pi} \cdot \operatorname{erf}\left(x\right)}{2}`},
		{"Ei(x) + li(x) + polylog(2, x)", `\operatorname{Ei}\left(x\right) + \operatorname{li}\left(x\right) + \operatorname{polylog}\left(2, x\right)`},
		{"EllipticF(x, m) - sech(x)", `\operatorname{EllipticF}\left(x, m\right) - \operatorname{sech}\left(x\right)`},
		// The upper and the lower incomplete gamma function are different functions.
		{"GAMMA(1/2, x) - gamma(1/2, x)", `\Gamma\left(\frac{1}{2}, x\right) - \gamma\left(\frac{1}{2}, x\right)`},
		{"Σ_{z: z^5 - z + 1 = 0} z*log(x - z)", `\sum_{z \,:\, z^{5} - z + 1 = 0} z \cdot \log\left(x - z\right)`},
	} {
		if got := AnswerLaTeX(tc.text); got != tc.want {
			t.Errorf("AnswerLaTeX(%q)\n got %s\nwant %s", tc.text, got, tc.want)
		}
	}
	long := strings.Repeat("x^7 + ", MaxResultLaTeXLength/6) + "abs(x)"
	for _, text := range []string{
		"0.5*x*abs(x)", // a decimal number
		"2*(x + Σ_{z: z^2 + 1 = 0} z*log(x - z))", // a sum over roots inside parentheses
		"(1/2)*x*abs(x", // not an expression
		long,            // over MaxResultLaTeXLength
	} {
		if _, ok := ResultLaTeX(text); ok {
			t.Errorf("ResultLaTeX(%.40q) did not decline", text)
		}
		if got, old := AnswerLaTeX(text), FormatExpressionInlineLaTeX(text); got != old || got == "" {
			t.Errorf("AnswerLaTeX(%.40q) is %.60q, want the earlier form %.60q", text, got, old)
		}
	}
}
