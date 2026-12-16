package algebraic_test

// Charlwood routing regressions (Ferratica, gpe6 pole-router scope).
//
// Both integrands are elementary and were solved by the polynomial/RDE route. The gpe6 pole
// router diverted them to Trager's logarithmic reduction on the strength of a CORRECT pole
// classification -- they do have genuine unramified finite poles -- but that machinery declines
// them, so both silently became "Non-elementary integral". Diverting is destructive: the
// polynomial branch already falls through to the logarithmic path on failure, so attempting it
// first only ever costs time.
//
// These check the VALUE, not just that something elementary came back: the printed answer is
// re-parsed by the verifier in rootsum_rendered_verification_test.go -- which shares no code with
// the integrator -- and differentiated by the chain rule. An answer that is elementary but wrong
// would pass a shape check and fail here.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestCharlwoodRoutingRegressions(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		samples   []float64
	}{
		{
			// Charlwood #10. Unramified poles at 2x^2-1, coprime to the discriminant 4(1-x^2);
			// the expected answer's atanh(x*sqrt 2)/sqrt 2 term sits exactly there.
			// |x| < 1 keeps 1-x^2 > 0, and the samples avoid x = +-1/sqrt(2) ~ 0.7071.
			name:      "x*log(x+sqrt(1-x^2))/sqrt(1-x^2)",
			integrand: "x*log(x+sqrt(1-x^2))/sqrt(1-x^2)",
			samples:   []float64{0.12, 0.28, 0.41, 0.55, 0.82, 0.91, 0.96},
		},
		{
			// Charlwood #.. log(1+x*sqrt(1+x^2)); golden-ratio constants in the log arguments.
			// 1+x*sqrt(1+x^2) > 0 for x > 0.
			name:      "log(1+x*sqrt(1+x^2))",
			integrand: "log(1+x*sqrt(1+x^2))",
			samples:   []float64{0.4, 0.9, 1.5, 2.3, 3.7, 5.1, 7.9},
		},
	}

	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			res, err := polynomial.IntegrateString(c.integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if polynomial.IsNoElementaryAnswerOutput(res) || strings.TrimSpace(res) == "" {
				t.Fatalf("expected an elementary primitive, got %q", res)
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
			t.Logf("verified at %d points, worst relative difference %.3e", len(c.samples), worst)
		})
	}
}
