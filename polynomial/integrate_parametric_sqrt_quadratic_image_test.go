package polynomial

// integrateParametricSqrtQuadraticImage (Ferratica-5aztz): recognition and acceptance.
// The end-to-end family, which needs the algebraic core, is in
// algebraic/parametric_sqrt_quadratic_pullback_regression_test.go.

import (
	"testing"

	"ferratica/parser"
)

// The recognizer reads the differential field the image builds in, so it must accept exactly the
// rational functions of u and ONE sqrt(g(u)), g quadratic over Q(params) with a nonzero
// discriminant and a symbolic parameter somewhere, and nothing else.
func TestParametricSqrtQuadraticImageRecognition(t *testing.T) {
	in := []string{
		"1/(4*(a+b*u^2)*sqrt(c+d*u^2))",   // the x^3 row of RUBI 1.1.3.4 under u = x^4
		"u^2/(4*(a+b*u^2)*sqrt(c+d*u^2))", // the x^11 row
		"u^4/(4*(a+b*u^2)*sqrt(c+d*u^2))", // the x^19 row
		"sqrt(c+d*u^2)/(a+b*u^2)",         // the radical in the numerator
		"(c+d*u^2)^(3/2)/(a+b*u)",         // a half-integer power of the same radicand
		"1/((a+b*u)^2*sqrt(c+d*u^2))",     // a repeated pole
		"1/((1+u^2)*sqrt(c+d*u^2))",       // the parameter only in the radicand
		"1/((a+b*u)*sqrt(1+u^2))",         // the parameter only in the rational part
		"u/(sqrt(a-b*u^2)*(c+d*u))",       // a negative leading coefficient
		"sqrt(a+b*u^2)/(c+u^2)",           // a parametric radicand over a numeric pole set
		"(1+sqrt(c+d*u^2))/(a+b*u+u^2)",   // the radical inside a sum
	}
	for _, src := range in {
		image, errs := parser.Parse(src)
		if len(errs) > 0 || image == nil {
			t.Fatalf("%s: parse error %v", src, errs)
		}
		if !parametricSqrtQuadraticImageInFamily(image, "u") {
			t.Errorf("%s: a member of the family was not recognized", src)
		}
	}
}

// An image outside the family is declined BEFORE any inner integration: the route must not turn
// into an open-ended recursion.
func TestParametricSqrtQuadraticImageDeclinesOutsideTheFamily(t *testing.T) {
	calls := stubInnerIntegration(t, "u", IntegrationStatusSuccess, &VerificationResult{Valid: true, Details: "stub"})
	for _, src := range []string{
		"1/sqrt(a+b*u+c*u^2)",           // not centered: a documented section 7 performance guardrail
		"u^3*sqrt(a+b*u+c*u^2)",         // not centered: 3 parameters, past 10 minutes through the pipeline
		"1/((d+e*u)*sqrt(a+b*u+c*u^2))", // not centered
		"1/((1+u)*sqrt(2+u^2))",         // no parameter: the numeric Euler solver's family
		"sqrt(a+b*u)/(c+d*u)",           // degree 1 radicand: the linear-radical routes
		"1/sqrt(a+b*u^3)",               // cubic radicand: an elliptic curve
		"1/sqrt(c+d*u^4)",               // quartic radicand: genus 1
		"1/sqrt(a+b*u+c*u^2+d*u^3+u^4)", // quartic radicand with all coefficients
		"(a+b*u^2)^(1/3)/(c+d*u)",       // a cube root, not a square root
		"sqrt(a+b*u^2)/(c+sqrt(d+u))",   // two distinct radicals
		"sin(u)/sqrt(a+b*u^2)",          // another function of u
		"exp(u)*sqrt(a+b*u^2)",          // another function of u
		"u^2/(c+d*u)",                   // no radical at all
		"sqrt(a*u^2)/(1+b*u)",           // degenerate: g = a*u^2 has zero discriminant
		"sqrt(a*(u+b)^2)/(c+u)",         // degenerate: g = a*(u+b)^2
		"1/(u*sqrt(a+b))",               // the radicand does not involve u
	} {
		image, errs := parser.Parse(src)
		if len(errs) > 0 || image == nil {
			t.Fatalf("%s: parse error %v", src, errs)
		}
		if parametricSqrtQuadraticImageInFamily(image, "u") {
			t.Errorf("%s: recognized as a member of the family", src)
		}
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", nil); ok {
			t.Errorf("%s: accepted with %q", src, out)
		}
	}
	if *calls != 0 {
		t.Errorf("%d inner integrations were started for images outside the family", *calls)
	}
}

const sqrtQuadraticImage = "1/((a+b*u^2)*sqrt(c+d*u^2))"

// A member of the family is delegated exactly once, and the inner answer counts only with
// evidence: a skipped record on a closed form, a refuted root sum and the no-answer sentinel are
// declines, never verdicts about the integral.
func TestParametricSqrtQuadraticImageRequiresEvidence(t *testing.T) {
	image, errs := parser.Parse(sqrtQuadraticImage)
	if len(errs) > 0 || image == nil {
		t.Fatalf("parse error %v", errs)
	}
	skipped := &VerificationResult{Valid: true, Skipped: true, Details: "skipped: algebraic root-sum/splitting-field display form"}

	t.Run("verified success is delegated once and returned", func(t *testing.T) {
		calls := stubInnerIntegration(t, "arctan(u)", IntegrationStatusSuccess, &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"})
		out, ok := integrateParametricSqrtQuadraticImage(image, "u", nil)
		if !ok || out != "arctan(u)" {
			t.Fatalf("a verified inner success was declined or altered: ok=%v out=%q", ok, out)
		}
		if *calls != 1 {
			t.Errorf("%d inner integrations, want 1", *calls)
		}
	})
	t.Run("closed form with a skipped record", func(t *testing.T) {
		stubInnerIntegration(t, "arctan(u)", IntegrationStatusUnsupported, skipped)
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", nil); ok {
			t.Fatalf("an unverified closed form was accepted: %q", out)
		}
	})
	t.Run("wrong root sum with a skipped record", func(t *testing.T) {
		stubInnerIntegration(t, "Σ_{z: a*z^2 - 1 = 0} z*log(u - z)", IntegrationStatusUnsupported, skipped)
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", nil); ok {
			t.Fatalf("a refuted root sum was accepted: %q", out)
		}
	})
	t.Run("no-answer sentinel", func(t *testing.T) {
		stubInnerIntegration(t, "Non-elementary integral", IntegrationStatusPartial, nil)
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", nil); ok {
			t.Fatalf("the no-answer sentinel was accepted: %q", out)
		}
	})
	t.Run("empty answer", func(t *testing.T) {
		stubInnerIntegration(t, "", IntegrationStatusSuccess, &VerificationResult{Valid: true, Details: "stub"})
		if out, ok := integrateParametricSqrtQuadraticImage(image, "u", nil); ok {
			t.Fatalf("an empty answer was accepted: %q", out)
		}
	})
}

// The route reaches the new solver only after the older ones declined, and it must not change what
// they decide: the numeric radicand (no parameter) is not the family, so the Euler solver keeps it.
func TestParametricSqrtQuadraticImageLeavesNumericImagesToTheEulerSolver(t *testing.T) {
	calls := stubInnerIntegration(t, "u", IntegrationStatusSuccess, &VerificationResult{Valid: true, Details: "stub"})
	image, errs := parser.Parse("1/((1+u^2)*sqrt(2+u^2))")
	if len(errs) > 0 || image == nil {
		t.Fatalf("parse error %v", errs)
	}
	if _, ok := integrateParametricSqrtQuadraticImage(image, "u", nil); ok {
		t.Fatalf("a parameter-free image was claimed by the parametric solver")
	}
	if *calls != 0 {
		t.Errorf("%d inner integrations for a parameter-free image", *calls)
	}
}

// The route offers an image to this solver only at the LARGEST valid n. When a larger pullback was
// valid but no solver took its image, a smaller n would hand the later routes a less reduced image
// and preempt the one that decides the integrand: x^7*(c+d*x^4)^(3/2)/(a+b*x^4)^2 took 48 ms
// through them and 4.3 s through the n = 2 image, and x^3*sqrt(a+c*x^4) changed its printed form.
func TestParametricSqrtQuadraticImageOnlyAtTheLargestValidPullback(t *testing.T) {
	cases := []struct {
		src   string
		calls int
		why   string
	}{
		{"x^3/((a+b*x^8)*sqrt(c+d*x^8))", 1, "n = 4 is the largest valid n and its image is the conic"},
		{"x^11/((a+b*x^8)*sqrt(c+d*x^8))", 1, "n = 4 (n = 12 and 6 do not divide the denominator's exponent)"},
		{"x*sqrt(a+c*x^4)", 1, "n = 2 is the only valid n"},
		{"x^7*sqrt(c+d*x^4)/(a+b*x^4)", 0, "n = 4 is valid with a LINEAR radical image no solver here takes; n = 2 must not be tried"},
		{"x^7*(c+d*x^4)^(3/2)/(a+b*x^4)^2", 0, "the 48 ms case: n = 4 is valid and linear, n = 2 would have preempted the later routes"},
	}
	for _, c := range cases {
		calls := stubInnerIntegration(t, "u", IntegrationStatusSuccess, &VerificationResult{Valid: true, Details: "stub"})
		expr, errs := parser.Parse(c.src)
		if len(errs) > 0 || expr == nil {
			t.Fatalf("%s: parse error %v", c.src, errs)
		}
		tryIntegratePowerPullbackSubstitution(expr, "x")
		if *calls != c.calls {
			t.Errorf("%s: %d inner integrations, want %d (%s)", c.src, *calls, c.calls, c.why)
		}
	}
}
