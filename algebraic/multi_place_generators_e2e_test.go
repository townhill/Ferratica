package algebraic_test

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// End-to-end tests for the multi-place elementary-side construction (Ferratica-c557,
// stage c557a). The core-level tests are in multi_place_generators_test.go (package algebraic);
// these go through polynomial.IntegrateString, so they also cover the field presentation
// (FieldBuilder canonicalises f^(2/3) on the base-root generator f^(1/3) for a rational cubic f,
// polynomial/builder.go radicandIsRationalCubicCurve) and the rendering of the RootSum answer.
//
// Independent check. The rendered string is re-parsed by the gaqc complex-AD harness, which shares
// no code with the integrator, and differentiated by the chain rule at points OFF the real axis
// (a real-axis sample sits on a branch cut). It is compared with the integrand AND with the
// derivative of the closed form found independently of the integrator,
//
//	int dx/((c+d x^3)(a+b x^3)^(2/3)) = sum over w^3 = K of (w/(6 d K)) log(x (a+b x^3)^(1/3) - w),
//	K = -b c^2/d^2   (ad = 2bc),
//
// so that the two primitives agree up to a constant.

var multiPlaceSamples = []complex128{
	complex(0.9, 0.21), complex(1.6, 0.31), complex(-0.7, 0.27), complex(2.3, -0.2),
	complex(0.4, 0.5), complex(-1.4, -0.3), complex(3.1, 0.12), complex(-2.2, 0.17),
}

// closedFormDerivative is d/dx of sum_{w^3=K} (w/(6dK)) log(x y - w), y = (a+b x^3)^(1/3) principal,
// y' = b x^2/y^2.
func closedFormDerivative(a, b, c, d float64, x complex128) complex128 {
	m := complex(a, 0) + complex(b, 0)*x*x*x
	y := cmplx.Pow(m, complex(1.0/3.0, 0))
	yp := complex(b, 0) * x * x / (y * y)
	K := -b * c * c / (d * d)
	w0 := math.Cbrt(K)
	var sum complex128
	for k := 0; k < 3; k++ {
		w := complex(w0, 0) * cmplx.Exp(complex(0, 2*math.Pi*float64(k)/3))
		coeff := w / complex(6*d*K, 0)
		sum += coeff * (y + x*yp) / (x*y - w)
	}
	return sum
}

func TestMultiPlaceElementaryEndToEnd(t *testing.T) {
	cases := []struct {
		integrand  string
		a, b, c, d float64
	}{
		{"1/((1+2*x^3)*(1+x^3)^(2/3))", 1, 1, 1, 2},
		{"1/((1+16*x^3)*(1+8*x^3)^(2/3))", 1, 8, 1, 16},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			t.Logf("rendered: %s", rendered)
			if strings.Contains(rendered, "AppellF1(") || strings.Contains(rendered, "Hypergeometric") {
				t.Fatalf("the integral is elementary, but the answer is a special function: %s", rendered)
			}
			if polynomial.IsNoElementaryAnswerOutput(rendered) || strings.TrimSpace(rendered) == "" {
				t.Fatalf("expected an elementary primitive, got %q", rendered)
			}

			// (1) the rendered answer differentiates to the integrand.
			assertRenderedPrimitive(t, tc.integrand, rendered, multiPlaceSamples, 1e-7)

			// (2) and to the derivative of the independent closed form, so the two primitives
			// differ by a constant.
			maxClosed, maxIntegrand := 0.0, 0.0
			for _, x := range multiPlaceSamples {
				got, err := derivativeOfRendered(rendered, x)
				if err != nil {
					t.Fatalf("differentiating the rendered answer at %v: %v", x, err)
				}
				want := closedFormDerivative(tc.a, tc.b, tc.c, tc.d, x)
				diff := cmplx.Abs(got - want)
				if diff > 1e-7*(1+cmplx.Abs(want)) {
					t.Fatalf("d/dx(rendered) = %v but d/dx(closed form) = %v at x = %v (|diff| = %g)", got, want, x, diff)
				}
				maxClosed = math.Max(maxClosed, diff)
				if f, ferr := evalIntegrandComplex(tc.integrand, x); ferr == nil {
					maxIntegrand = math.Max(maxIntegrand, cmplx.Abs(got-f))
				}
			}
			t.Logf("max |d/dx(rendered) - d/dx(closed form)| = %.2e, max |d/dx(rendered) - integrand| = %.2e over %d off-axis samples",
				maxClosed, maxIntegrand, len(multiPlaceSamples))

			// What the package's own differentiation verifier says (recorded, not asserted to be
			// non-skipped: it skips algebraic extensions that need reduction by the minimal polynomial).
			if ver := polynomial.VerifyByDifferentiation(tc.integrand, rendered, "x"); ver != nil {
				t.Logf("VerifyByDifferentiation: valid=%v skipped=%v details=%q", ver.Valid, ver.IsSkipped(), ver.Details)
				if !ver.Valid {
					t.Errorf("VerifyByDifferentiation refutes the answer: %+v", ver)
				}
			}
		})
	}
}

// TestMultiPlaceScopeEndToEnd_NeverAWrongElementaryAnswer: integrands the construction does not
// serve must not gain a wrong elementary answer. Whatever comes back is either a special function
// (the AppellF1 fallback, certified elsewhere), a non-elementary verdict, or an elementary primitive
// that the independent complex-AD check confirms.
func TestMultiPlaceScopeEndToEnd_NeverAWrongElementaryAnswer(t *testing.T) {
	for _, integrand := range []string{
		// No Q-model (the radicand 1+2x^3 has no rational root), ad = 2bc: elementary in truth.
		"1/((1+4*x^3)*(1+2*x^3)^(2/3))",
		// The scope example from the brief: no Q-model, ad = 2bc; the residue sits at one place.
		"1/((1+x^3)*(2+x^3)^(2/3))",
		// Torsion residue divisors but a nonzero holomorphic remainder: NOT elementary.
		"(1+x^3)^(1/3)/(1+2*x^3)^2",
		// Non-torsion: certified non-elementary by the place reduction.
		"(1+x^3)^(1/3)/(1+3*x^3)^2",
		// ad != 2bc.
		"1/((1+3*x^3)*(1+x^3)^(2/3))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(integrand, "x")
			if err != nil {
				t.Logf("IntegrateString declined: %v", err)
				return
			}
			t.Logf("rendered: %.300s", rendered)
			switch {
			case strings.Contains(rendered, "AppellF1(") || strings.Contains(rendered, "Hypergeometric"),
				polynomial.IsNoElementaryAnswerOutput(rendered), strings.Contains(rendered, "Undecided"):
				return
			}
			assertRenderedPrimitive(t, integrand, rendered, multiPlaceSamples, 1e-7)
		})
	}
}
