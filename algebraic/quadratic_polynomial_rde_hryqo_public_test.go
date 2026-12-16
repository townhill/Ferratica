package algebraic_test

// Ferratica-hryqo end to end: (c + p(x)·sqrt(a·x² + b·x + c0))/p(x) with a != 1 or b != 0
// reached the quadratic polynomial route, which wrote c·log(x + y) for every radicand and stopped
// its degree reduction one step short. The core accepted the result because it had log terms, and
// only the numeric refuter kept it from the user, as "Undecided" for an elementary integral.
//
// The printed answer is differentiated by the chain rule (rootsum_rendered_verification_test.go,
// which shares no code with the integrator), so a wrong elementary answer fails here too.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestQuadraticPolynomialRouteGeneralRadicand_hryqo(t *testing.T) {
	cases := []struct {
		integrand  string
		samples    []float64
		elementary bool // false: no wrong answer may escape, but a decline is allowed
	}{
		{"(1+x*sqrt(4*x^2+1))/x", []float64{0.3, 0.7, 1.4, 2.9, 4.1}, true},
		{"(1+x*sqrt(9*x^2+4))/x", []float64{0.3, 0.7, 1.4, 2.9, 4.1}, true},
		{"(1+(x-1)*sqrt(4*x^2+1))/(x-1)", []float64{1.3, 1.7, 2.4, 3.9, 5.1}, true},
		{"(1+x*sqrt(x^2+2*x+2))/x", []float64{0.3, 0.7, 1.4, 2.9, 4.1}, true},
		{"(1+x*sqrt(4*x^2+4*x+5))/x", []float64{0.3, 0.7, 1.4, 2.9, 4.1}, true},
		{"(1+x*sqrt(x^2+1))/x", []float64{0.3, 0.7, 1.4, 2.9, 4.1}, true},
		{"(1+x*sqrt(2*x^2+3))/x", []float64{0.3, 0.7, 1.4, 2.9, 4.1}, false},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			res, err := polynomial.IntegrateString(c.integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if polynomial.IsNoElementaryAnswerOutput(res) || strings.TrimSpace(res) == "" {
				if c.elementary {
					t.Fatalf("expected an elementary primitive, got %q", res)
				}
				t.Logf("declined: %q", res)
				return
			}
			worst := 0.0
			for _, xv := range c.samples {
				x := complex(xv, 0)
				got, e1 := derivativeOfRendered(res, x)
				want, e2 := evalIntegrandComplex(c.integrand, x)
				if e1 != nil || e2 != nil {
					t.Fatalf("x=%v: differentiating/evaluating failed: %v / %v", xv, e1, e2)
				}
				if r := cmplx.Abs(got-want) / (1 + cmplx.Abs(want)); r > worst {
					worst = r
				}
			}
			if worst > 1e-8 {
				t.Fatalf("the PRINTED answer does not differentiate to the integrand "+
					"(worst relative difference %.3e)\n%s", worst, res)
			}
			t.Logf("%s (worst relative difference %.3e)", res, worst)
		})
	}
}
