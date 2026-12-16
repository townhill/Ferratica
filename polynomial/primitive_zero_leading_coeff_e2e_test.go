package polynomial

import (
	"regexp"
	"strings"
	"testing"
)

// Ferratica-ocwh4, end to end. For these integrands the exact core's reduction leaves a
// primitive polynomial whose leading coefficient is zero in k = Q(x)(y) but not reduced mod
// y^2 - S. The primitive step used to end "not decided" there, so the core declined and only a
// later route answered. With the zero term dropped (Bronstein IntegratePrimitivePolynomial,
// printed p.158: if p ∈ k then return(0, 1)) the core answers itself.
func TestExactCoreAnswersAfterDroppingZeroLeadingCoefficient(t *testing.T) {
	for _, integrand := range []string{
		"x^3*arcsinh(x)/(1+x^2)^(3/2)",
		"x^3*arctanh(x)/(1-x^2)^(3/2)",
		"x^2*log(x)/(x^3+1)^(3/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.Verify = true
			core, err := integrateExprExactCore(integrand, "x", opts, NoOpTracer{})
			if err != nil {
				t.Fatalf("exact core failed: %v", err)
			}
			if core == nil || core.Result == nil || !core.Result.IsElementary {
				t.Fatalf("expected the exact core to answer, got %+v", core)
			}
			res := core.Result
			answer := strings.TrimSpace(FormatIntegrationResultWithMode(res, "x", AlgebraicLogDisplayExplicit))
			// The core prints in its tower variables (y1 = sqrt(...), t2 = log(...)); map them back.
			if core.Builder != nil {
				answer = core.Builder.FormatWithSubstitution(answer)
			}
			for name, repl := range res.VarSubstitutions {
				answer = regexp.MustCompile(`\b`+regexp.QuoteMeta(name)+`\b`).ReplaceAllString(answer, "("+repl+")")
			}
			if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
				t.Fatalf("core answer %q is not certified by complex AD: kind=%v details=%q", answer, ver.Kind(), ver.Details)
			}
			tampered := "(11/10)*(" + answer + ")"
			if verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x").Certifies() {
				t.Fatalf("tamper control: complex AD certified %q", tampered)
			}
		})
	}
}
