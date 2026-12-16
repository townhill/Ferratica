package algebraic_test

// Machine-precision check of the PRINTED answers for the sqrt(a+b/x) family (see
// polynomial/rational_radicand_quadratic_family_test.go for the history). The polynomial-side
// pins differentiate by central differences, whose round-off on these large-coefficient answers
// reaches ~1e-6; here the rendered string is re-parsed and differentiated by the chain rule in
// forward-mode dual numbers (rootsum_rendered_verification_test.go), so a dropped or wrong term
// cannot hide below the tolerance. Parameters are bound at samples of both signs: sqrt(a) of a
// symbolic a has no sign.

import (
	"math/cmplx"
	"testing"
	"time"

	"ferratica/polynomial"
)

var rationalRadicandRenderedIntegrands = []string{
	"(c+d/x)^3/(a+b/x)^(5/2)", // the reported hang
	"1/(a+b/x)^(5/2)",
	"(c+d/x)/(a+b/x)^(5/2)",
	"(c+d/x)^2/(a+b/x)^(5/2)",
	"(c+d/x)^3/(a+b/x)^(3/2)",
	"(c+d/x)^3/(a+b/x)^(1/2)",
	"(c+d/x)^3*(a+b/x)^(1/2)",
	"(c+d/x)^3/(a+b/x)^(7/2)",
	"(c+d/x)^4/(a+b/x)^(5/2)",
	"(c+d/x)^2*(a+b/x)^(3/2)",
	"(a+b/x)^(3/2)",
	"x^2*(c+d/x)^3/(a+b/x)^(5/2)",
	"(c+d/x^2)/(a+b/x^2)^(3/2)",
	"1/(2+5/x)^(5/2)",
	"(3+2/x)^3/(2+5/x)^(5/2)",
	"(1+2/x)^3/(3-4/x)^(5/2)",
	"x*(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^3",
	"(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^4",
	"(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^5",
	"(c*x+2)^3*sqrt(a*x^2+b*x)/(a*x+b)^4",
	"(c+d/x)^3/(a+b/x^2)^(5/2)",
	"(3+2/x)^3/(2+5/x^2)^(5/2)",
	"(c+d/x)^2/(a+b/x^2)^(3/2)",
	"x*(c+d/x)^3/(a+b/x^2)^(5/2)",
}

func TestRationalRadicandQuadratic_RenderedAnswersDifferentiateExactly(t *testing.T) {
	paramSets := []map[string]complex128{
		{"a": 2.3, "b": 1.7, "c": 0.9, "d": -1.1},
		{"a": -1.3, "b": 2.9, "c": -0.6, "d": 0.8},
		{"a": 0.7, "b": -0.4, "c": 1.3, "d": 0.5},
	}
	xs := []complex128{
		complex(0.7, 0.1), complex(1.9, 0.1), complex(3.1, 0.1),
		complex(-0.6, 0.1), complex(0.3, -0.2), complex(2.2, 0.7),
	}
	for _, integrand := range rationalRadicandRenderedIntegrands {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			type outcome struct {
				s   string
				err error
			}
			ch := make(chan outcome, 1)
			go func() {
				s, err := polynomial.IntegrateString(integrand, "x")
				ch <- outcome{s, err}
			}()
			var rendered string
			select {
			case o := <-ch:
				if o.err != nil {
					t.Fatalf("IntegrateString: %v", o.err)
				}
				rendered = o.s
			case <-time.After(10 * time.Minute):
				t.Fatal("did not terminate")
			}
			if polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Fatalf("got %q; the curve has genus 0", rendered)
			}
			for _, ps := range paramSets {
				var bs []curveBinding
				for k, v := range ps {
					v := v
					bs = append(bs, curveBinding{name: k, f: func(complex128) cdual { return cdual{v, 0} }})
				}
				for _, x := range xs {
					got, err := derivativeOfRendered(rendered, x, bs...)
					if err != nil {
						t.Fatalf("differentiating %q at x=%v %v: %v", rendered, x, ps, err)
					}
					want, err := evalIntegrandComplex(integrand, x, bs...)
					if err != nil {
						t.Fatal(err)
					}
					if d := cmplx.Abs(got - want); d > 1e-7*(1+cmplx.Abs(want)) {
						t.Fatalf("at x=%v %v: d/dx(printed) = %v, integrand = %v (|diff| %g)\nprinted: %s",
							x, ps, got, want, d, rendered)
					}
				}
			}
		})
	}
}
