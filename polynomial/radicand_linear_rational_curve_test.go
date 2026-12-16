package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Unit guard for the genus-0 condition that scopes the radical-model canonicalization
// (Ferratica-i8ck).
//
// buildRationalPower adjoins the BASE root w^q = f, rather than y^q = f^p, only when this
// predicate holds. The condition is Trager Ch.5 §5.3's precondition for the gcd-based log
// argument (printed p.277): for f linear the curve w^q = f is rational, since
// x = (w^q - c0)/c1 gives K(x,w) = K(w).
//
// It is tested directly rather than only through integration because both directions matter and
// each has a distinct failure mode:
//
//   - a FALSE NEGATIVE on a parametric linear radicand silently reverts int x^m*(a+b*x)^(p/q) dx
//     with p > 1 to declining. That is the class this repo has been bitten by before -- a guard
//     written as p.Var == baseVar skips parametric input, because a PolyMV's main variable need
//     not be the base variable. a+b*x is exactly such an input, so it is checked explicitly.
//   - a FALSE POSITIVE on a higher-degree radicand widens the canonicalization corpus-wide and
//     regresses (1+x^4)^(3/4)/(2+x^4)^2 from a verified real primitive to an unverified complex
//     one, which is why 1+x^4 is pinned here as well as in TestChebyshevRadicalPullback.
func TestRadicandIsLinearRationalCurve(t *testing.T) {
	cases := []struct {
		expr string
		want bool
		why  string
	}{
		{"a+b*x", true, "the target family: parametric and linear"},
		{"a^3+b^3*x", true, "parametric coefficients of higher degree in the PARAMETERS are still constants"},
		{"c+d*x", true, "the second linear factor of the two-factor members"},
		{"-a^3-b^3*x", true, "sign variants must not change the verdict"},
		{"1+x", true, "numeric linear"},
		{"a+b*x^2", false, "quadratic in x: the certificate x = (w^q-c0)/c1 does not apply"},
		{"1+x^4", false, "the Chebyshev radicand, whose model must stay as it is"},
		{"x^3+1", false, "cubic in x"},
		{"a*x^2+b*x+c", false, "quadratic with parametric coefficients is still quadratic"},
		{"a", false, "no x at all, so there is no linear model to build"},
	}
	for _, tc := range cases {
		fb := NewFieldBuilderWithParams("x", []string{"a", "b", "c", "d"})
		expr, perrs := parser.Parse(tc.expr)
		if len(perrs) > 0 {
			t.Fatalf("%s: parse failed: %v", tc.expr, perrs)
		}
		rf, err := fb.Build(expr)
		if err != nil {
			t.Fatalf("%s: build failed: %v", tc.expr, err)
		}
		if got := fb.radicandIsLinearRationalCurve(rf); got != tc.want {
			t.Errorf("radicandIsLinearRationalCurve(%q) = %v, want %v (%s)",
				tc.expr, got, tc.want, tc.why)
		}
	}
}
