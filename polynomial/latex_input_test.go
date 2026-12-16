package polynomial

import (
	"strings"
	"testing"
)

func TestLaTeXString_ExpressionAndMatrix(t *testing.T) {
	got, err := LaTeXString("(x^2+1)/(sqrt(x)+1)")
	if err != nil {
		t.Fatalf("LaTeXString expression failed: %v", err)
	}
	for _, want := range []string{`\frac`, `x^{2}`, `\sqrt{x}`} {
		if !strings.Contains(got, want) {
			t.Fatalf("LaTeXString expression = %q, missing %q", got, want)
		}
	}

	matrix, err := LaTeXString("[[a,b],[c,d]]")
	if err != nil {
		t.Fatalf("LaTeXString matrix failed: %v", err)
	}
	for _, want := range []string{`\begin{bmatrix}`, `a & b`, `c & d`, `\end{bmatrix}`} {
		if !strings.Contains(matrix, want) {
			t.Fatalf("LaTeXString matrix = %q, missing %q", matrix, want)
		}
	}
}

func TestParseLaTeXString_CommonInlineForms(t *testing.T) {
	cases := []struct {
		in       string
		contains []string
	}{
		{`\frac{x^2+1}{x-1}`, []string{"x^2", "/", "x - 1"}},
		{`\sqrt{x^2+1}+\sin{\pi x}`, []string{"sqrt(", "sin(pi*x)"}},
		{`$\operatorname{PolyGamma}\left(1,x\right)$`, []string{"PolyGamma(1, x)"}},
		{`\alpha_1+\beta^2`, []string{"alpha1", "beta^2"}},
	}
	for _, tc := range cases {
		got, err := ParseLaTeXString(tc.in)
		if err != nil {
			t.Fatalf("ParseLaTeXString(%q) failed: %v", tc.in, err)
		}
		compact := strings.ReplaceAll(got, " ", "")
		for _, want := range tc.contains {
			if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("ParseLaTeXString(%q) = %q, missing %q", tc.in, got, want)
			}
		}
	}
}
