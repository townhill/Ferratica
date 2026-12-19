package polynomial

import (
	"strings"
	"testing"
)

// TestAffineSinCosQuotient: (A+B*cos(u)+C*sin(u))/(a+b*cos(u)+c*sin(u)) = lambda + mu*D_u/D + nu/D
// (integrate_affine_sin_cos_quotient.go). Bench H rubi_4_1_6_r18 samples RUBI's rule 18, whose condition
// A*(b^2+c^2) = a*(b*B+c*C) makes nu = 0; the Weierstrass answer had a sum over a double root there, which
// cannot be evaluated. The family: the bench values (integrand identically 1), generic values on both sides of
// Delta = b^2+c^2-a^2 = 0, a numeric slope, a denominator without cos, and a negated cos term.
func TestAffineSinCosQuotient(t *testing.T) {
	r18 := "(((A+(B*cos((d+(par_e*x)))))+(C*sin((d+(par_e*x)))))*(((a+(b*cos((d+(par_e*x)))))+(c*sin((d+(par_e*x))))))^((-1)))"
	onRule18 := map[string]float64{"a": 2, "b": 3, "c": 5, "d": 7, "par_e": 1, "A": 2, "B": 3, "C": 5}
	answer := benchStyleVerified(t, r18, onRule18, benchStyleParams("a b c d e A B C", nil),
		benchStyleParams("a b c d e A B C", map[string]float64{"a": 5, "b": 1, "c": 1}))
	if strings.Contains(answer, rootSumMarker) {
		t.Errorf("answer is still a sum over roots: %s", answer)
	}
	for _, integrand := range []string{
		"(A+B*cos(2*x+1)+C*sin(2*x+1))/(a+b*cos(2*x+1)+c*sin(2*x+1))",
		"(A+C*sin(x))/(a+c*sin(x))",
		"(B*cos(x)+C*sin(x)+A)/(a-b*cos(x))",
	} {
		benchStyleVerified(t, integrand, benchStyleParams("a b c A B C", nil),
			benchStyleParams("a b c A B C", map[string]float64{"a": 0.6, "b": 1.7}))
	}
}

// TestAffineSinCosQuotientDeclines: the route leaves a numerator without a trig term (the reciprocal routes'),
// numeric coefficients (the Weierstrass route, branch-corrected), and a - b identically 0 with nu != 0 (rational
// in tan(u/2), another closed form).
func TestAffineSinCosQuotientDeclines(t *testing.T) {
	for _, integrand := range []string{
		"A/(a+b*cos(x)+c*sin(x))",
		"(2+cos(x)+3*sin(x))/(5+cos(x)+sin(x))",
		"(1+sin(x))/(a+a*cos(x)+c*sin(x))",
		"(1+sin(x))/(a+b*cos(x)+c*sin(2*x))",
	} {
		parsed := mustParseExpr(t, integrand)
		if answer, ok := tryIntegrateAffineSinCosQuotient(parsed, "x"); ok {
			t.Errorf("%s: answered %q, want a decline", integrand, answer)
		}
	}
}
