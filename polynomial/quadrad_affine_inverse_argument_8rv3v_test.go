package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Ferratica-8rv3v: the affine shift s = c + d*x of CLASS A does not pose an integrand again when x
// stays inside the argument of a logarithm or an inverse function.
func TestQuadradAffineImageLeavesInverseArgument8rv3v(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"acsc(x)/(x*(1+x)^(3/2))", false},
		{"asec(x)/(x*(1+x)^(5/2))", false},
		{"asin(x)/(x*(1+x)^(3/2))", false},
		{"(a+b*acsch(c*x))/(x*(d+e*x)^(3/2))", false},
		{"atanh(1/x)*sqrt(2+x)", false},
		{"log(x)/(x*(1+x)^(3/2))", false},
		{"ln(x)/(x*(1+x)^(3/2))", false},
		{"arcsech(x)/(x*(1+x)^(3/2))", false},
		{"arccsch(x)/(x*(1+x)^(3/2))", false},
		{"exp(atan(x))*(1+x)^(3/2)", false},
		{"log(a+b/x^2)*sqrt(c+d*x)", false},
		{"x*log(e*(a+b*x)/(c+d*x))/(c+d*x)^(3/2)", false},
		// The whole argument is the shifted base: the image is simpler.
		{"log(c+d*x)*(c+d*x)^(3/2)", true},
		{"x*acsc(1+x)/(1+x)^(3/2)", true},
		// Addition formulas take the shift out of the argument.
		{"exp(x)*(1+x)^(3/2)", true},
		{"sin(x)/(1+x)^(3/2)", true},
		{"cosh(b*x)*sqrt(c+d*x)", true},
		// A constant logarithm is a coefficient.
		{"log(a)*x/sqrt(a+b*(c+d*x)^4)", true},
		{"x^2*(a+b*(c+d*x)^3)^(1/3)", true},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", tc.expr, errs)
		}
		if _, got := quadradAffineImage(parsed, "x", extractSymbolicParams(parsed, "x")); got != tc.want {
			t.Errorf("%s: quadradAffineImage ok = %v, want %v", tc.expr, got, tc.want)
		}
	}
}

// The claim behind the decline: the builder of CLASS A never takes a piece that holds such a function.
func TestQuadradBinomialNeverTakesInverseFunctions8rv3v(t *testing.T) {
	for _, text := range []string{"log(s-1)*s^(3/2)", "acsc((s-c)/d)/(s^(3/2)*(s-c))", "s*asinh(s)/sqrt(a+b*s^4)", "log(1+s^2)"} {
		piece, errs := parser.Parse(text)
		if len(errs) > 0 || piece == nil {
			t.Fatalf("%s: parse failed: %v", text, errs)
		}
		if answer, _, ok := symbolicBinomial2F1Candidate(piece, "s"); ok {
			t.Errorf("%s: answered with %s", text, answer)
		}
	}
}
