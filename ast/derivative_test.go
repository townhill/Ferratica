package ast_test

import (
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Derivatives of undefined functions: the text reads back as itself, and the LaTeX is that of
// f^(n) and f^(n1,n2).
func TestDerivativeNotation(t *testing.T) {
	for _, tc := range []struct{ in, text, latex string }{
		{"Derivative(1)(f)(x)", "", `f'\left(x\right)`},
		{"Derivative(2)(f)(x)", "", `f''\left(x\right)`},
		{"Derivative(3)(f)(x^2)", "", `f'''\left(x^{2}\right)`},
		{"Derivative(4)(f)(x)", "", `f^{(4)}\left(x\right)`},
		{"Derivative(1, 0)(f)(x, y)", "", `f^{(1,0)}\left(x, y\right)`},
		{"Derivative(1,0,2)(f)(x,y(x),z)", "Derivative(1, 0, 2)(f)(x, y(x), z)", `f^{(1,0,2)}\left(x, y\left(x\right), z\right)`},
		{"Derivative(1)(f)(x)^2", "", `(f'\left(x\right))^{2}`},
		{"Derivative(1, 1)(f)(x, y)^2*x", "", `(f^{(1,1)}\left(x, y\right))^{2} \cdot x`},
	} {
		if tc.text == "" {
			tc.text = tc.in
		}
		tree, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Errorf("%s: %v", tc.in, errs)
			continue
		}
		text := ast.Format(tree)
		if text != tc.text {
			t.Errorf("%s: Format %s, want %s", tc.in, text, tc.text)
		}
		again, errs := parser.Parse(text)
		if len(errs) > 0 || ast.Format(again) != text {
			t.Errorf("%s: read back as %v, %v", text, again, errs)
		}
		if got := ast.FormatLaTeXNotation(tree); got != tc.latex {
			t.Errorf("%s: LaTeX %s, want %s", tc.in, got, tc.latex)
		}
	}
}
