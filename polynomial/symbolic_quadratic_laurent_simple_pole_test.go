package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-c48q. Hermite reduction of an odd origin pole on y^2 = A*x^2 + C leaves a
// multiple of 1/(x*y). The route wrote its primitive as -atanh(y/sqrt(C))/sqrt(C); for A > 0 and
// C > 0, y^2 > C at every real x != 0, so that argument exceeds 1 and the answer carried a
// constant imaginary offset (sqrt(a)*pi/2 for sqrt(a+b*x^2)/x). It now writes
// -atanh(sqrt(C)/y)/sqrt(C) for A > 0, which has the same derivative using only sqrt(C)^2 = C.
//
// As in TestSymbolicQuadraticLaurentTailForm, the derivative is checked at parameter sets of both
// signs (the answer must hold for every value), realness only at positive ones, and each case
// asserts the Laurent route is the one answering.
func TestSymbolicQuadraticLaurentSimplePoleBranch(t *testing.T) {
	type poleCase struct {
		integrand string
		want      string // simple-pole argument shape that must appear
		realX     []float64
	}
	positive := map[string]float64{"a": 2, "b": 3}
	signs := []map[string]float64{positive, {"a": -3, "b": -2}, {"a": -2, "b": 3}, {"a": 3, "b": -2}}
	cases := []poleCase{
		// A > 0, C > 0: the argument is sqrt(C)/y, below 1 on the real line.
		{"sqrt(a+b*x^2)/x", "atanh(sqrt(a)/", []float64{0.5, 1, 3}},
		{"(a+b*x^2)^(3/2)/x^3", "atanh(sqrt(a)/", []float64{0.5, 1, 3}},
		{"(a+b*x^2)^(5/2)/x^5", "atanh(sqrt(a)/", []float64{0.5, 1, 3}},
		// Ferratica-34h2: sqrt(a^2) is a perfect square in F = Q(a,x), so the transport
		// now writes it as the plain factor "a" rather than re-printing sqrt(a^2); the argument
		// shape (sqrt(C)/y, not y/sqrt(C)) is unchanged.
		{"sqrt(a^2+x^2)/x", "atanh(a/", []float64{0.5, 2}},
		{"sqrt(a+b^2*x^2)/x^3", "atanh(sqrt(a)/", []float64{0.5, 2}},

		// A < 0 controls: y^2 < C on the real domain, so y/sqrt(C) stays.
		{"sqrt(a-b*x^2)/x", "/sqrt(a))", []float64{0.3, 0.7}},
		{"(a-b*x^2)^(3/2)/x^3", "/sqrt(a))", []float64{0.3, 0.7}},
		{"(a-b*x^2)^(5/2)/x^5", "/sqrt(a))", []float64{0.3, 0.7}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions())
			if err != nil || out == nil {
				t.Fatalf("integration failed: %v", err)
			}
			if out.Certificate == nil || out.Certificate.Method != "symbolic-quadratic-laurent-hermite-reduction" {
				method := "(nil certificate)"
				if out.Certificate != nil {
					method = out.Certificate.Method
				}
				t.Fatalf("answered by %s, not the Laurent route: %s", method, out.Formatted)
			}
			answer := out.Formatted
			if !strings.Contains(answer, "atanh(") || !strings.Contains(answer, tc.want) {
				t.Errorf("simple-pole term is not of the form %q: %s", tc.want, answer)
			}
			for _, params := range signs {
				assertRadicalPullbackDerivative(t, tc.integrand, answer, params)
			}
			for _, x := range tc.realX {
				assertRealOnRealBranch(t, answer, x, positive)
			}
		})
	}
}
