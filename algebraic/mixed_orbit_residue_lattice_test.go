package algebraic_test

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// End-to-end tests for Ferratica-y7kl (through polynomial.IntegrateString, so that the
// presentation of the field, the routing and the rendering are all covered; a stage test alone does
// not prove reachability).
//
// Two defects, one family. ∫ dx/((c + d x^3)(a + b x^3)^(2/3)) is elementary exactly when ad = 2bc (the
// family of multi_place_generators.go), and for that family
//
//  1. R(z) = z^m (z^3 - 2/(27abc^3))^k, which splits as (rational root) x (quadratic orbit) as soon as
//     2/(27abc^3) is a rational cube, e.g. R = z^m (3z - 1)^k (9z^2 + 3z + 1)^k for a=2, b=c=d=1. The
//     orbit's classical construction succeeds, so no residue-lattice route ran (control flow,
//     log_part.go mixedOrbitLatticeRescue);
//  2. the Weierstrass model of the curve needed a RATIONAL root of a + b x^3 and a rational-cube
//     leading coefficient, which 2 + x^3 and 1 + 2x^3 do not have (algebraic/cubic model over a number
//     field, nonelementary_cert.go cubicModelOverK).
//
// Independent check. The rendered string is re-parsed by the gaqc complex-AD harness, which shares no
// code with the integrator, and differentiated by the chain rule at points OFF the real axis (a
// real-axis sample sits on a branch cut). It is compared with the integrand AND with the derivative of
// the closed form found independently of the integrator,
//
//	∫ dx/((c+d x^3)(a+b x^3)^(2/3)) = Σ_{w^3=K} (w/(6 d K)) log(x (a+b x^3)^(1/3) − w),  K = −b c^2/d^2,
//
// so that the two primitives agree up to a constant. multiPlaceSamples and closedFormDerivative are
// shared with multi_place_generators_e2e_test.go.

const y7klTol = 1e-9

// y7klCheckElementary integrates, asserts a non-special-function elementary primitive, and compares
// the rendered derivative with the integrand and with the closed form at every sample.
func y7klCheckElementary(t *testing.T, integrand string, a, b, c, d float64) (string, time.Duration) {
	t.Helper()
	start := time.Now()
	rendered, err := polynomial.IntegrateString(integrand, "x")
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	t.Logf("%s: %s; rendered length %d", integrand, elapsed.Round(time.Millisecond), len(rendered))
	if strings.Contains(rendered, "AppellF1(") || strings.Contains(rendered, "Hypergeometric") {
		t.Fatalf("the integral is elementary, but the answer is a special function: %.300s", rendered)
	}
	if polynomial.IsNoElementaryAnswerOutput(rendered) || strings.Contains(rendered, "Undecided") || strings.TrimSpace(rendered) == "" {
		t.Fatalf("expected an elementary primitive, got %.300s", rendered)
	}
	// (1) the rendered answer differentiates to the integrand.
	assertRenderedPrimitive(t, integrand, rendered, multiPlaceSamples, y7klTol)
	// (2) and to the derivative of the independent closed form.
	maxClosed := 0.0
	for _, x := range multiPlaceSamples {
		got, derr := derivativeOfRendered(rendered, x)
		if derr != nil {
			t.Fatalf("differentiating the rendered answer at %v: %v", x, derr)
		}
		want := closedFormDerivative(a, b, c, d, x)
		diff := cmplx.Abs(got - want)
		if diff > y7klTol*(1+cmplx.Abs(want)) {
			t.Fatalf("d/dx(rendered) = %v but d/dx(closed form) = %v at x = %v (|diff| = %g)", got, want, x, diff)
		}
		maxClosed = math.Max(maxClosed, diff)
	}
	// (3) the closed form itself differentiates to the integrand, so the check above is not circular.
	for _, x := range multiPlaceSamples {
		want, ierr := evalIntegrandComplex(integrand, x)
		if ierr != nil {
			t.Fatalf("evaluating the integrand at %v: %v", x, ierr)
		}
		got := closedFormDerivative(a, b, c, d, x)
		if diff := cmplx.Abs(got - want); diff > y7klTol*(1+cmplx.Abs(want)) {
			t.Fatalf("the closed form is not an antiderivative: d/dx = %v, integrand = %v at x = %v (|diff| = %g)", got, want, x, diff)
		}
	}
	t.Logf("max |d/dx(rendered) - d/dx(closed form)| = %.2e over %d off-axis samples", maxClosed, len(multiPlaceSamples))
	return rendered, elapsed
}

// TestMixedOrbitElementary_NoQModel: the elementary members whose curve has no Q-model. The first is
// the reproducer of the bead (a=2, b=c=d=1, M = 2 + x^3: no rational root); the others vary which of
// the two obstructions holds and whether the root of the radicand already lies in the residue field.
func TestMixedOrbitElementary_NoQModel(t *testing.T) {
	cases := []struct {
		name       string
		integrand  string
		a, b, c, d float64
	}{
		// M = 2 + x^3 irreducible; K_c = Q(w); E = K_c(2^(1/3)) of degree 6.
		{"a=2,b=1,c=1,d=1", "1/((1+x^3)*(2+x^3)^(2/3))", 2, 1, 1, 1},
		// M = 1 + 2x^3: no rational root AND a leading coefficient that is not a cube.
		{"a=1,b=2,c=1,d=4", "1/((1+4*x^3)*(1+2*x^3)^(2/3))", 1, 2, 1, 4},
		// M = 4 + x^3: the root 4^(1/3) already lies in K_c = Q(w, 2^(1/3)), so E = K_c.
		{"a=4,b=1,c=2,d=1", "1/((2+x^3)*(4+x^3)^(2/3))", 4, 1, 2, 1},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			y7klCheckElementary(t, tc.integrand, tc.a, tc.b, tc.c, tc.d)
		})
	}
}

// TestMixedOrbitElementary_RegressionsStayElementary: members with a Q-model were elementary before
// and must stay so; the new rescue and the new model must not disturb them.
func TestMixedOrbitElementary_RegressionsStayElementary(t *testing.T) {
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
			y7klCheckElementary(t, tc.integrand, tc.a, tc.b, tc.c, tc.d)
		})
	}
}

// TestMixedOrbitScope_NeverAWrongVerdict: integrands the route is NOT meant to turn elementary. Each
// must come back as a special function, a non-elementary verdict, or an elementary primitive that the
// independent complex-AD check confirms; never as an unchecked elementary claim.
//
//   - (2+x^3)^(1/3)/(1+x^3)^2: a=2, b=c=d=1, ad = 2bc, and the residue divisors are 2-torsion, but the
//     integrand is y/(1+x^3)^2 (the 1/3 power, not 2/3), whose holomorphic remainder is nonzero.
//   - (1+9x^3)^(1/3)/(1+x^3)^2: K = b - a = 8 is a rational cube, so the residues are a rational root
//     and a quadratic orbit, and the residue divisors are NON-torsion (see the core test).
//   - (1+x^3)^(1/3)/(1+2x^3)^2: 2-torsion divisors with a nonzero holomorphic remainder: not
//     elementary, and must not be reported elementary.
func TestMixedOrbitScope_NeverAWrongVerdict(t *testing.T) {
	for _, integrand := range []string{
		"(2+x^3)^(1/3)/(1+x^3)^2",
		"(1+9*x^3)^(1/3)/(1+x^3)^2",
		"(1+x^3)^(1/3)/(1+2*x^3)^2",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			start := time.Now()
			rendered, err := polynomial.IntegrateString(integrand, "x")
			t.Logf("%s in %s", integrand, time.Since(start).Round(time.Millisecond))
			if err != nil {
				t.Logf("declined: %v", err)
				return
			}
			t.Logf("rendered: %.240s", rendered)
			switch {
			case strings.Contains(rendered, "AppellF1("), strings.Contains(rendered, "Hypergeometric"),
				polynomial.IsNoElementaryAnswerOutput(rendered), strings.Contains(rendered, "Undecided"):
				return
			}
			assertRenderedPrimitive(t, integrand, rendered, multiPlaceSamples, y7klTol)
		})
	}
}
