package polynomial

// integrateParametricLinearRadicalImage (Ferratica-m8s48): recognition and acceptance.
// The end-to-end family, which needs the algebraic core, is in
// algebraic/parametric_linear_radical_regression_test.go.

import (
	"testing"

	"ferratica/parser"
)

// stubInnerIntegration replaces the inner integration entry point and counts its calls.
func stubInnerIntegration(t *testing.T, formatted string, status IntegrationStatus, ver *VerificationResult) *int {
	t.Helper()
	calls := 0
	prev := innerIntegrateExprFn
	innerIntegrateExprFn = func(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
		calls++
		return &IntegrationOutcome{
			Expr: expr, Variable: variable, Status: status, Formatted: formatted,
			Certificate: &IntegrationCertificate{Engine: "service-heuristic", Method: "algebraic", Verification: ver},
		}, nil
	}
	t.Cleanup(func() { innerIntegrateExprFn = prev })
	return &calls
}

// An image outside the family is declined BEFORE any inner integration: the route must not turn
// into an open-ended recursion.
func TestParametricLinearRadicalImageDeclinesOutsideTheFamily(t *testing.T) {
	calls := stubInnerIntegration(t, "u", IntegrationStatusSuccess, &VerificationResult{Valid: true, Details: "stub"})
	for _, src := range []string{
		"(1+2*u)^(1/3)/(3+5*u)",           // numeric radicand: its own solver and output
		"sqrt(a+b*u)/(c+d*u)",             // q = 2: the older routes
		"(a+b*u)^(1/3)*(c+d*u)^(1/3)",     // two radicands
		"(a+b*u^2)^(1/3)/(c+d*u)",         // not affine: positive genus in general
		"(a+b*u)^(1/3)*exp(u)",            // another function of u
		"(a+b*u)^(1/3)*log(c+u)",          // another function of u
		"u^2/(c+d*u)",                     // no radical at all
		"(a+b*u)^(1/3)/(c+(e+f*u)^(1/2))", // a second radical inside the rational part
	} {
		image, errs := parser.Parse(src)
		if len(errs) > 0 || image == nil {
			t.Fatalf("%s: parse error %v", src, errs)
		}
		if out, ok := integrateParametricLinearRadicalImage(image, "u"); ok {
			t.Errorf("%s: accepted with %q", src, out)
		}
	}
	if *calls != 0 {
		t.Errorf("%d inner integrations were started for images outside the family", *calls)
	}
}

const (
	linearImage        = "1/(u*(a+b*u)^(1/3))"
	linearImageCorrect = "Σ_{z: a*z^3 - 1 = 0} z*log(cbrt(a + u*b) - z^2*a)"
	linearImageWrong   = "Σ_{z: a*z^3 - 1 = 0} 2*z*log(cbrt(a + u*b) - z^2*a)"
)

// A member of the family is delegated once. The core's parametric root-sum answers carry a SKIPPED
// verification record and a non-success status; such an answer is accepted only because the
// 256-bit root-sum verifier confirms it on the image, and a wrong one is declined.
func TestParametricLinearRadicalImageRequiresConfirmedInnerAnswer(t *testing.T) {
	image, errs := parser.Parse(linearImage)
	if len(errs) > 0 || image == nil {
		t.Fatalf("parse error %v", errs)
	}
	skipped := &VerificationResult{Valid: true, Skipped: true, Details: "skipped: algebraic root-sum/splitting-field display form"}

	t.Run("confirmed root sum with a skipped record", func(t *testing.T) {
		calls := stubInnerIntegration(t, linearImageCorrect, IntegrationStatusUnsupported, skipped)
		out, ok := integrateParametricLinearRadicalImage(image, "u")
		if !ok || out == "" {
			t.Fatalf("a confirmed inner answer was declined")
		}
		if *calls != 1 {
			t.Errorf("%d inner integrations, want 1", *calls)
		}
		if v := verifyRenderedRootSumNumeric(linearImage, out, "u"); v != renderedMatch {
			t.Errorf("the returned string is not the confirmed answer: verdict %v, %q", v, out)
		}
	})
	t.Run("wrong root sum with a skipped record", func(t *testing.T) {
		stubInnerIntegration(t, linearImageWrong, IntegrationStatusUnsupported, skipped)
		if out, ok := integrateParametricLinearRadicalImage(image, "u"); ok {
			t.Fatalf("a refuted inner answer was accepted: %q", out)
		}
	})
	t.Run("non-root-sum answer without evidence", func(t *testing.T) {
		stubInnerIntegration(t, "3*cbrt(a + u*b)", IntegrationStatusUnsupported, skipped)
		if out, ok := integrateParametricLinearRadicalImage(image, "u"); ok {
			t.Fatalf("an unverified closed form was accepted: %q", out)
		}
	})
	t.Run("no-answer sentinel", func(t *testing.T) {
		stubInnerIntegration(t, "Non-elementary integral", IntegrationStatusPartial, nil)
		if out, ok := integrateParametricLinearRadicalImage(image, "u"); ok {
			t.Fatalf("the no-answer sentinel was accepted: %q", out)
		}
	})
	t.Run("verified success", func(t *testing.T) {
		stubInnerIntegration(t, linearImageCorrect, IntegrationStatusSuccess, &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"})
		if _, ok := integrateParametricLinearRadicalImage(image, "u"); !ok {
			t.Fatalf("a verified inner success was declined")
		}
	})
}
