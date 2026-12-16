package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

// Ferratica-ttnva. The reported RUBI 1.2.1.2 row and its family through the string API the
// harness uses: each must answer (the core's polynomial-numerator reduction now accepts parametric
// radicands) and verify by complex differentiation at two parameter sets.
func TestParametricPolynomialTimesSqrtQuadraticTerminates(t *testing.T) {
	var inputs []string
	for k := 1; k <= 3; k++ {
		for _, m := range []int{3, 5, 7} {
			inputs = append(inputs, fmt.Sprintf("(d+e*x)^%d*(d^2-e^2*x^2)^(%d/2)", k, m))
		}
	}
	inputs = append(inputs, "(d+e*x)^9*sqrt(d^2-e^2*x^2)", "(d+x)^9*sqrt(d^2-x^2)", "(a+b*x)^4*sqrt(c+d*x^2)")
	for _, input := range inputs {
		t.Run(input, func(t *testing.T) {
			s, err := IntegrateStringWithParams(input, "x", []string{"a", "b", "c", "d", "e"})
			if err != nil || strings.TrimSpace(s) == "" || IsNoElementaryAnswerOutput(s) || strings.Contains(s, "Undecided") {
				t.Fatalf("%q, %v", s, err)
			}
			// Small magnitudes: the root-sum term of these answers carries d^22, and the helper's
			// numeric root finder cannot resolve coefficients of 10^15 (conditioning, not a defect).
			for _, p := range []map[string]float64{{"a": 1.5, "b": 2, "c": 3, "d": 1.5, "e": 2}, {"a": -0.75, "b": 1.25, "c": 2, "d": -1.25, "e": 0.75}} {
				assertRadicalPullbackDerivative(t, input, s, p)
			}
		})
	}
}
