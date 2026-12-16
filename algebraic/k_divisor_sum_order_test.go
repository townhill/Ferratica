package algebraic_test

import (
	"regexp"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// End-to-end tests for the order-l divisor sum (Ferratica-8nqp, algebraic/k_divisor_sum_order.go),
// through polynomial.IntegrateString: a stage test alone does not prove reachability.
//
// On y^3 = a + b x^3 with ad = 2bc,
//
//	int dx / ((c + d x^3)(a + b x^3)^(2/3)) = sum_{w^3 = K} (w/(6 d K)) log(x y - w),  K = -b c^2/d^2,
//
// and div(x y - w) = 2 D_w - 2 (places at infinity): the residue divisor D_w is 2-torsion and has
// THREE places over the roots of c + d x^3 — over Q(w) a linear prime and a quadratic prime of
// Q(w)[x] — so neither the order-1 divisor sum (it needs D_w principal) nor the single-place
// ladder (it sees one K-rational place) finds it. Before this construction the answer was two
// RootSums over a degree-6 common residue field K_c (~1200 characters), or a decline when K_c was
// too large. The MINIMAL form is ONE RootSum per residue orbit over that orbit's own field.
//
// Independent check: the rendered string is re-parsed by the complex-AD harness of
// rootsum_rendered_verification_test.go, which shares no code with the integrator, and
// differentiated by the chain rule at points OFF the real axis (a real-axis sample sits on a branch
// cut), against the integrand AND against the closed form above (y7klCheckElementary).

var (
	sigmaBlock       = regexp.MustCompile(`Σ_\{z: ([^}]*)\}`)
	cbrtSquaredPower = regexp.MustCompile(`cbrt\([^()]*\)\^2`)
)

// canonicalAnswer renders the answer with the RootSum notation kept (the default "explicit" mode
// writes the roots of a binomial residue polynomial out as radicals).
func canonicalAnswer(t *testing.T, integrand string) string {
	t.Helper()
	out, err := polynomial.IntegrateStringWithDisplayMode(integrand, "x", polynomial.AlgebraicLogDisplayCanonical)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(canonical): %v", err)
	}
	return out
}

// TestDivisorSumOrderEndToEnd_OneRootSumOverTheOrbitField: the Q-model members of the family.
// The answer is ONE RootSum over the degree-3 residue polynomial, with a log argument linear in y.
func TestDivisorSumOrderEndToEnd_OneRootSumOverTheOrbitField(t *testing.T) {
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
			// (1) default rendering: elementary, AD-verified against the integrand and the closed form.
			rendered, elapsed := y7klCheckElementary(t, tc.integrand, tc.a, tc.b, tc.c, tc.d)
			t.Logf("explicit (%s, %d chars): %s", elapsed.Round(time.Millisecond), len(rendered), rendered)
			if len(rendered) > 600 {
				t.Errorf("the reduced form is expected to be short (the K_c form was ~1200 characters), got %d", len(rendered))
			}
			if strings.Contains(rendered, "z^6") {
				t.Errorf("the answer still lives over a degree-6 field: %s", rendered)
			}

			// (2) canonical rendering: exactly one RootSum, over a cubic, linear in y.
			canon := canonicalAnswer(t, tc.integrand)
			t.Logf("canonical (%d chars): %s", len(canon), canon)
			sums := sigmaBlock.FindAllStringSubmatch(canon, -1)
			if len(sums) != 1 {
				t.Fatalf("want exactly ONE RootSum, found %d in %s", len(sums), canon)
			}
			poly := sums[0][1]
			if !strings.Contains(poly, "z^3") || strings.Contains(poly, "z^4") || strings.Contains(poly, "z^6") {
				t.Errorf("the RootSum polynomial %q is not a cubic", poly)
			}
			if cbrtSquaredPower.MatchString(canon) {
				t.Errorf("the log argument is not linear in y (cbrt(..)^2 occurs): %s", canon)
			}
			assertRenderedPrimitive(t, tc.integrand, canon, multiPlaceSamples, y7klTol)
		})
	}
}

// TestDivisorSumOrderEndToEnd_MixedRationalAndQuadraticOrbit: 1/((1+x^3)(2+x^3)^(2/3)) has
// a = 2, b = c = d = 1, K = -1: R(z) = z^m (3z-1)^k (9z^2+3z+1)^k, a rational root (an orbit over
// K = Q, whose divisor has a linear and a quadratic prime) and a quadratic orbit (three
// K-rational places). Each orbit's exact generator sits at order 2; the assembled sum is
// (1/6) log(1 + x y) - (1/12) log(1 - x y + x^2 y^2) - (1/(2 sqrt 3)) arctan(...), which replaces the
// two degree-6 RootSums (z^6 + z^5 + ...) of the common-residue-field route.
func TestDivisorSumOrderEndToEnd_MixedRationalAndQuadraticOrbit(t *testing.T) {
	integrand := "1/((1+x^3)*(2+x^3)^(2/3))"
	rendered, elapsed := y7klCheckElementary(t, integrand, 2, 1, 1, 1)
	t.Logf("explicit (%s, %d chars): %s", elapsed.Round(time.Millisecond), len(rendered), rendered)
	if strings.Contains(rendered, "z^6") || strings.Contains(rendered, "Σ") {
		t.Errorf("the answer is not the reduced per-orbit form: %s", rendered)
	}
	if len(rendered) > 400 {
		t.Errorf("the reduced form is expected to be short, got %d characters", len(rendered))
	}

	canon := canonicalAnswer(t, integrand)
	t.Logf("canonical (%d chars): %s", len(canon), canon)
	sums := sigmaBlock.FindAllStringSubmatch(canon, -1)
	if len(sums) > 1 {
		t.Errorf("want at most ONE RootSum (the quadratic orbit; the rational orbit is a plain log), found %d in %s", len(sums), canon)
	}
	for _, s := range sums {
		if strings.Contains(s[1], "z^3") || strings.Contains(s[1], "z^6") {
			t.Errorf("the RootSum polynomial %q is not the quadratic orbit", s[1])
		}
	}
	assertRenderedPrimitive(t, integrand, canon, multiPlaceSamples, y7klTol)
}

// TestDivisorSumOrderEndToEnd_PlacesNeedingADegree54CommonField: ad = 2bc with a = 3, b = 5,
// c = 3, d = 10. The K_c construction needs a degree-54 common residue field and used to decline.
// The per-orbit construction needs only Q(w) (degree 3), the three places forming ONE nonlinear
// prime of degree 3, so the integral is now elementary.
func TestDivisorSumOrderEndToEnd_PlacesNeedingADegree54CommonField(t *testing.T) {
	integrand := "1/((3+10*x^3)*(3+5*x^3)^(2/3))"
	rendered, elapsed := y7klCheckElementary(t, integrand, 3, 5, 3, 10)
	t.Logf("explicit (%s, %d chars): %s", elapsed.Round(time.Millisecond), len(rendered), rendered)
	canon := canonicalAnswer(t, integrand)
	t.Logf("canonical (%d chars): %s", len(canon), canon)
	sums := sigmaBlock.FindAllStringSubmatch(canon, -1)
	if len(sums) != 1 {
		t.Fatalf("want exactly ONE RootSum, found %d in %s", len(sums), canon)
	}
	if poly := sums[0][1]; !strings.Contains(poly, "z^3") || strings.Contains(poly, "z^6") {
		t.Errorf("the RootSum polynomial %q is not a cubic", poly)
	}
	assertRenderedPrimitive(t, integrand, canon, multiPlaceSamples, y7klTol)
}

// TestDivisorSumOrderEndToEnd_NonElementaryStaysNonElementary: the rescue must not turn a
// non-elementary integral into an elementary-looking one. The first integrand has 2-torsion residue
// divisors, so an exact order-2 generator EXISTS structurally, but the integral is not elementary
// (a nonzero holomorphic remainder, holomorphic_remainder_certificate.go): the generator's dlog sum
// is not the integrand and has to fail the exact gate. The second has non-torsion divisors. Both
// must still come back as the special-function antiderivative, never as logarithms.
func TestDivisorSumOrderEndToEnd_NonElementaryStaysNonElementary(t *testing.T) {
	for _, integrand := range []string{
		"(1+x^3)^(1/3)/(1+2*x^3)^2",
		"(1+9*x^3)^(1/3)/(1+x^3)^2",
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
			if strings.Contains(rendered, "log(") || strings.Contains(rendered, "Σ") || strings.Contains(rendered, "arctan(") {
				t.Fatalf("a non-elementary integral was printed as an elementary primitive: %.400s", rendered)
			}
			if !strings.Contains(rendered, "AppellF1(") && !polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Fatalf("expected the special-function antiderivative or no elementary antiderivative, got %.400s", rendered)
			}
		})
	}
}
