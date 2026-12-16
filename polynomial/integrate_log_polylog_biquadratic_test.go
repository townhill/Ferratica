package polynomial

import (
	"testing"

	"ferratica/ast"
)

// A biquadratic denominator f4*x^4 + f2*x^2 + f0 has the explicit roots +-sqrt(y_+), +-sqrt(y_-) with y the
// roots of f4*y^2 + f2*y + f0 (Ferratica-b20d7; the image of RUBI Bondarenko line 29,
// log(x+sqrt(1+x))/(1+x^2), under t = sqrt(1+x) has the denominator t^4 - 2*t^2 + 2).
func TestLogPolylogBiquadraticPolesB20(t *testing.T) {
	for _, in := range []string{
		"log(1+x)/(x^4-2*x^2+2)",
		"2*x*log(x^2+x-1)/(1+(x^2-1)^2)",
		"log(x)/(x^4+3*x^2+1)",
		"x*log(2+x)/(2*x^4-x^2+5)",
	} {
		answer, ok := integrateLogPolylogAnswer(mustParseForTest(t, in), "x", nil, false)
		if !ok {
			t.Fatalf("%s: engine declined", in)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, answer, "x"); !ver.Certifies() {
			t.Fatalf("%s: answer not certified (%v): %s", in, ver.Error, answer)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+answer+")", "x"); !ver.Refuted() {
			t.Fatalf("%s: tampered answer must be refuted", in)
		}
	}
}

// The four roots are roots: f(root) = 0 numerically, and they are pairwise distinct.
func TestLogPolylogBiquadraticRootsB20(t *testing.T) {
	eng := &lpEngine{variable: "x", memo: map[string]ast.Expr{}, failed: map[string]bool{}}
	eng.s = &sfbpEngine{variable: "x", inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	fs := []ast.Expr{lpInt(2), lpInt(0), lpInt(-2), lpInt(0), lpInt(1)}
	roots, ok := eng.lpRootsOfFactor(fs)
	if !ok || len(roots) != 4 {
		t.Fatalf("expected four roots, got %d (ok=%v)", len(roots), ok)
	}
	seen := map[string]bool{}
	for _, r := range roots {
		text := "(" + formatExpr(r) + ")"
		if seen[text] {
			t.Fatalf("repeated root %s", text)
		}
		seen[text] = true
		if verifyRenderedAnswerNumeric("0", "x*("+text+"^4 - 2*"+text+"^2 + 2)", "x") == renderedMismatch {
			t.Fatalf("%s is not a root of x^4-2*x^2+2", text)
		}
	}
	// A zero constant term or a perfect-square biquadratic is not this case.
	if _, ok := eng.lpBiquadraticRoots([]ast.Expr{lpInt(0), lpInt(0), lpInt(1), lpInt(0), lpInt(1)}); ok {
		t.Fatal("f0 = 0 must decline")
	}
	if _, ok := eng.lpBiquadraticRoots([]ast.Expr{lpInt(1), lpInt(0), lpInt(2), lpInt(0), lpInt(1)}); ok {
		t.Fatal("a zero discriminant must decline")
	}
}
