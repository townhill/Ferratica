package algebraic_test

// Public regression for Ferratica-0y53q.6/.7 (review findings A3/A4): integrands
// D(c*sqrt(x^3+k x) + log(a x + b sqrt(x^3+k x))) written out by hand. The log argument has a
// simple zero at the branch place over x = 0, the place the core residue divisor used to drop. The
// public answer must be a primitive that differentiates back to the integrand (checked by the
// chain rule at complex points off the real axis, sharing no code with the integrator) or an
// honest decline -- never "Non-elementary" and never a wrong primitive.

import (
	"fmt"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func bpPublicIntegrand(k int64, c string, a, b int64) string {
	y := fmt.Sprintf("sqrt(x^3+(%d)*x)", k)
	dy := fmt.Sprintf("(3*x^2+(%d))/(2*%s)", k, y)
	return fmt.Sprintf("(%s)*%s + ((%d)+(%d)*%s)/((%d)*x+(%d)*%s)", c, dy, a, b, dy, a, b, y)
}

func TestA3BranchPlaceResiduePublic(t *testing.T) {
	cases := []struct {
		k    int64
		c    string
		a, b int64
	}{
		{1, "2", 3, 2}, {-1, "2", 3, 2}, {2, "2", 3, 2}, {3, "2", 3, 2}, {-4, "2", 3, 2},
		{5, "1", 1, 1}, {-2, "-3", -2, 5},
	}
	for _, tc := range cases {
		integrand := bpPublicIntegrand(tc.k, tc.c, tc.a, tc.b)
		t.Run(integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			lower := strings.ToLower(rendered)
			if polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Fatalf("an elementary integrand reported non-elementary: %s", rendered)
			}
			if strings.Contains(lower, "undecided") || strings.TrimSpace(rendered) == "" {
				t.Logf("declined: %s", rendered)
				return
			}
			checked := 0
			for _, x := range mixedResidueSamples {
				got, e1 := derivativeOfRendered(rendered, x)
				if e1 != nil {
					t.Fatalf("differentiating the printed answer at x=%v: %v\nrendered: %s", x, e1, rendered)
				}
				want, e2 := evalIntegrandComplex(integrand, x)
				if e2 != nil {
					t.Fatalf("evaluating the integrand at x=%v: %v", x, e2)
				}
				if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
					continue
				}
				if d := cmplx.Abs(got - want); d > 1e-6*(1+cmplx.Abs(want)) {
					t.Fatalf("the printed answer does not differentiate to the integrand at x=%v: |d| = %.3e\nrendered: %s", x, d, rendered)
				}
				checked++
			}
			if checked < 5 {
				t.Fatalf("only %d usable samples\nrendered: %s", checked, rendered)
			}
			t.Logf("= %.200s", rendered)
		})
	}
}
