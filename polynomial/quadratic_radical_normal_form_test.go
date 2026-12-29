package polynomial

import (
	"math/cmplx"
	"testing"
)

// The normal form A + B*sqrt(Q) of an answer pushed forward by Euler's substitution is the same function, with
// the principal square root on both sides, and it is printed only where it is shorter.
func TestQuadraticRadicalNormalForm(t *testing.T) {
	for _, c := range []struct {
		radicand, in, want string // want "" checks the value only
	}{
		// u = x + sqrt(x^2+3), x = (u^2-3)/(2u), sqrt(x^2+3) = (u^2+3)/(2u).
		{"x^2+3", "((1/2)*(x + sqrt(x^2+3))^2 + 3/2)*X/(x + sqrt(x^2+3))", "X*sqrt(x^2 + 3)"},
		{"x^2+3", "1/(x + sqrt(x^2+3))", ""},
		{"x^2+3", "(x + sqrt(x^2+3))^3 - (x - sqrt(x^2+3))^3", ""},
		{"x^2+3", "log(1/(x + sqrt(x^2+3)) + x/3)", ""},
		{"x^2+3", "(x^2+3)^(-3/2)*(x^2+3)^2", "sqrt(x^2 + 3)"},
		{"2*x^2+1", "((sqrt(2*x^2+1) - 1)/x)^2*x^2 + 2*sqrt(2*x^2+1)", ""},
		{"x^2+2*x+5", "x*X/(x + sqrt(x^2+2*x+5))", ""},
	} {
		t.Run(c.radicand+"/"+c.in, func(t *testing.T) {
			change, ok := quadraticBaseChange(mustParse(t, c.radicand), "x", []int64{2}, map[string]bool{"sqrt": true})
			if !ok {
				t.Fatal("no base change")
			}
			in := mustParse(t, c.in)
			out := change.normalForm(in, "x")
			got := formatExpr(out)
			if c.want != "" && got != c.want {
				t.Errorf("normal form %s, want %s", got, c.want)
			}
			if len(got) > len(formatExpr(in)) {
				t.Errorf("normal form %s is longer than %s", got, formatExpr(in))
			}
			for _, x := range []complex128{0.7 + 0.2i, -1.3 + 0.4i, 2.1 - 0.9i, -0.4 - 1.7i} {
				env := map[string]complex128{"x": x, "X": 1.3 - 0.2i}
				want, ok1 := evalComplexAST(in, env)
				have, ok2 := evalComplexAST(out, env)
				if !ok1 || !ok2 {
					t.Fatalf("not evaluated at %v (%v, %v)", x, ok1, ok2)
				}
				if cmplx.Abs(want-have) > 1e-9*(1+cmplx.Abs(want)) {
					t.Errorf("at x = %v: %v, normal form %s gives %v", x, want, got, have)
				}
			}
		})
	}
}
