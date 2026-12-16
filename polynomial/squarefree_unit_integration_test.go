package polynomial

import (
	"testing"
)

// Ferratica-ol8n, end to end. normalizeQuadraticSquarefree extracts the square part S of a
// quadratic radicand p = S^2 K from polynomial.Squarefree's layers. While Squarefree's element 0
// was only the gcd content (not the exact unit of p = c * prod A_i^i), the pair (S, K) satisfied
// S^2 K = u p for the leftover unit u, so a NON-MONIC square factor shipped a WRONG antiderivative
// (a different constant inside every logarithm argument) and sometimes a false "Non-elementary
// integral" verdict. Measured on the unchanged code with forward-mode complex AD
// (verifyByComplexADAt, off-axis samples) on the rendered answers:
//
//	1/sqrt((2x+1)^2 (3x+1)^2 (x+5))               worst relative error 0.975   (wrong answer)
//	x/sqrt((2x+1)^2 (3x+1)^2 (x+5))               1.85
//	1/((x+1) sqrt((2x+1)^2 (3x+1)^2 (x+5)))       1.41
//	1/sqrt((2x+1)^2 (3x+1)^2 (x+5)(x+7))          1.01
//	1/sqrt((3x+1)^2 (x+5)^3)                      2.60
//	1/sqrt((2x+3)^2 (5x+1)^2 (x+2))               12.5
//	(2x+1)/sqrt((2x+1)^2 (3x+1)^2 (x+5))          "Non-elementary integral"   (it is 1/((3x+1) sqrt(x+5)))
//	1/sqrt(-(x-1)^2 (x-2)(x-3))                   "Non-elementary integral"   (the sign was lost)
//	1/sqrt((x+1)^2 (4x^2+1))                      "Non-elementary integral"
//	1/sqrt((2x+1)^2 (3x+1)^2 (x+5))^3             "Non-elementary integral"
//
// Every one is an elementary integral: with the exact unit the answer differentiates to the
// integrand to 1e-8 or better at every sample.
func TestSquareFactorRadicandIntegralsDifferentiateBack(t *testing.T) {
	pts := []complex128{complex(0.3, 0.1), complex(1.0, 0.1), complex(2.5, 0.1), complex(0.6, -0.1), complex(1.7, 0.05)}
	for _, src := range []string{
		// Wrong answers before the fix.
		"1/sqrt((2*x+1)^2*(3*x+1)^2*(x+5))",
		"x/sqrt((2*x+1)^2*(3*x+1)^2*(x+5))",
		"1/((x+1)*sqrt((2*x+1)^2*(3*x+1)^2*(x+5)))",
		"1/sqrt((2*x+1)^2*(3*x+1)^2*(x+5)*(x+7))",
		"1/sqrt((3*x+1)^2*(x+5)^3)",
		"1/sqrt((2*x+3)^2*(5*x+1)^2*(x+2))",
		// False "Non-elementary integral" verdicts before the fix.
		"(2*x+1)/sqrt((2*x+1)^2*(3*x+1)^2*(x+5))",
		"1/sqrt(-(x-1)^2*(x-2)*(x-3))",
		"1/sqrt((x+1)^2*(4*x^2+1))",
		"1/sqrt((2*x+1)^2*(3*x+1)^2*(x+5))^3",
	} {
		src := src
		t.Run(src, func(t *testing.T) {
			out, err := IntegrateString(src, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if IsNoElementaryAnswerOutput(out) {
				t.Fatalf("an elementary integral was declared %q", out)
			}
			v, err := verifyByComplexADAt(out, src, "x", nil, pts)
			if err != nil {
				t.Fatalf("verifier: %v (answer %s)", err, out)
			}
			if v.checked < 4 {
				t.Fatalf("only %d sample points evaluated (excluded %v); answer %s", v.checked, v.excluded, out)
			}
			if v.worst > 1e-6 {
				t.Fatalf("the answer does not differentiate to the integrand: worst relative error %.3e over %d points\nanswer: %s", v.worst, v.checked, out)
			}
		})
	}
}
