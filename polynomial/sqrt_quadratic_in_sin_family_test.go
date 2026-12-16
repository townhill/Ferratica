package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-ymj7 gap (2): the POST-SUBSTITUTION algebraic forms.
//
// WHY THE FAMILY IS ELEMENTARY. With t = cos(x), dt = -sin(x) dx and sin^2 x = 1 - t^2:
//
//	INT sqrt(A^2 + B^2 sin^2 x)/sin(x) dx = -INT sqrt((A^2+B^2) - B^2 t^2)/(1 - t^2) dt
//
// which is R(t, sqrt(quadratic)) -- Euler-integrable, giving log and arctan terms. The poles at
// t = +-1 are OFF the curve: there the radicand is A^2+B^2-B^2 = A^2, not zero.
//
// SCOPE OF THIS FILE. ymj7 listed three gaps. The trig originals and the reported parametric
// target (gaps 1 and 3) are already covered by TestSqrtQuadraticInSinCos_Bridge in
// integrate_sqrt_quadratic_symbolic_test.go, which integrates them and verifies numerically with
// the parameters supplied -- so they are deliberately NOT repeated here.
//
// What that test does not cover is gap (2): ymj7 recorded that the Euler path missed even the
// concrete post-substitution forms sqrt(2-t^2)/(1-t^2) and sqrt(13-9t^2)/(1-t^2), returning
// non-elementary despite their being R(t,sqrt(quadratic)) with an off-curve pole. Those are the
// bridge's TARGET: if they decline, the bridge is useless no matter how well it substitutes. They
// are pinned here in their own right.

func TestSqrtQuadraticOffCurvePoleFormsAreElementary(t *testing.T) {
	// Each entry is the image of a sqrt(A^2+B^2 sin^2 x)/sin(x) integrand under t = cos(x):
	// radicand (A^2+B^2) - B^2 t^2 over 1 - t^2.
	cases := []struct{ expr, variable, from string }{
		{"sqrt(2-t^2)/(1-t^2)", "t", "A=B=1"},
		{"sqrt(13-9*t^2)/(1-t^2)", "t", "A=2, B=3"},
		{"sqrt(5-4*t^2)/(1-t^2)", "t", "A=1, B=2"},
		{"sqrt(2-x^2)/(1-x^2)", "x", "A=B=1, in x"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, tc.variable)
			if err != nil {
				t.Fatalf("%s (the t=cos image of %s) is R(t,sqrt(quadratic)) with an off-curve "+
					"pole at t=+-1 and is elementary; it must not error: %v", tc.expr, tc.from, err)
			}
			if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s is elementary; got %q", tc.expr, got)
			}
			if v := verifyAntiderivativeNumericVerdict(tc.expr, got, tc.variable, nil); v == numericDerivativeFail {
				t.Fatalf("%s: answer %q fails the numeric derivative check", tc.expr, got)
			}
		})
	}
}

// TestSqrtQuadraticOffCurvePoleCheckIsDecisive is the non-vacuity guard: the test above rejects
// only on numericDerivativeFail, so it would prove nothing if the verdict merely abstained on
// these shapes. This confirms the check actually returns FAIL on wrong answers for the same
// integrand.
func TestSqrtQuadraticOffCurvePoleCheckIsDecisive(t *testing.T) {
	const expr = "sqrt(2-t^2)/(1-t^2)"
	for _, wrong := range []string{
		"t",
		"sqrt(2-t^2)",
		"arcsin(t/sqrt(2))",
	} {
		if v := verifyAntiderivativeNumericVerdict(expr, wrong, "t", nil); v != numericDerivativeFail {
			t.Errorf("numeric check did not reject %q for %s (verdict %v); the assertion above would be vacuous",
				wrong, expr, v)
		}
	}
}
