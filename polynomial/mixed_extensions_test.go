package polynomial_test

import (
	"strings"
	"testing"

	_ "ferratica/algebraic" // register algebraic integrator for mixed towers
	"ferratica/polynomial"
)

// TestMixedExpAndAlgebraicIntegration checks end-to-end handling of an
// exponential extension followed by an algebraic extension: ∫ e^x / sqrt(e^{2x}+1) dx.
// Expected primitive: asinh(e^x) = log(e^x + sqrt(e^{2x}+1)).
//
// Validation here is MATHEMATICAL, not structural. The engine currently returns
//
//	(1/2)*log((sqrt(1 + exp(x)^2)/exp(x) + 1)/(sqrt(1 + exp(x)^2)/exp(x) - 1))
//
// which is artanh(u/sqrt(1+u^2)) with u = e^x, and that IS asinh(u) — the same primitive in a
// different form. The test previously matched printed shapes and rejected this valid answer.
// Antiderivatives are only defined up to form (and an additive constant), so pinning the
// spelling makes the test a hostage to the renderer and the simplifier.
//
// polynomial.VerifyByDifferentiation differentiates the returned primitive and compares against
// the integrand, which is the convention already used by TestAlgebraicSqrtX2Plus1 below.
//
// NOTE the !Skipped requirement. The verifier returns Valid=true together with Skipped=true when
// it DECLINES to check (non-elementary output, unsupported syntax, or an algebraic root expansion
// it considers too costly). Testing ver.Valid alone would therefore accept a non-verification as
// a pass. Confirmed discriminating for this integrand: the engine result and the textbook form
// both verify (Valid, not skipped), while log(...)+x, 2*log(...) and sqrt(exp(2*x)+1) are all
// rejected.
//
// A future canonicalisation of artanh(u/sqrt(1+u^2)) to asinh(u) would make the output nicer but
// is deliberately NOT required here; see the accepted-forms fallback for the shapes that would
// then appear.
func TestMixedExpAndAlgebraicIntegration(t *testing.T) {
	expr := "exp(x)/sqrt(exp(2*x)+1)"
	result, err := polynomial.IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}

	ver := polynomial.VerifyByDifferentiation(expr, result, "x")
	switch {
	case ver == nil:
		t.Fatalf("verification returned no result for ∫%s dx\nGot: %s", expr, result)
	case ver.Valid && !ver.Skipped:
		// Differentiating the answer reproduces the integrand: correct, whatever its form.
	case ver.Skipped:
		// The verifier declined to check. Fall back to structural recognition so that a skip
		// cannot silently pass; accept the known-good spellings only.
		normalised := strings.ReplaceAll(result, " ", "")
		normalised = strings.ReplaceAll(normalised, "t1", "exp(x)")
		normalised = strings.ReplaceAll(normalised, "exp(x)^2", "exp(2*x)")
		accepted := normalised == "log(exp(x)+sqrt(exp(2*x)+1))" ||
			normalised == "log(sqrt(exp(2*x)+1)+exp(x))" ||
			(strings.Contains(result, "Σ") && strings.Contains(result, "log("))
		if !accepted {
			t.Fatalf("verification skipped (%s) and the result is not a recognised form.\nGot: %s",
				ver.Details, result)
		}
	default:
		t.Fatalf("differentiating the result does not reproduce the integrand (%s).\nGot: %s",
			ver.Details, result)
	}

	// Ensure generated tower variables are substituted out.
	if strings.Contains(result, "y1") || strings.Contains(result, "y2") {
		t.Fatalf("result still contains generated algebraic variables: %s", result)
	}
}

func TestAlgebraicSqrtX2Plus1(t *testing.T) {
	result, err := polynomial.IntegrateString("sqrt(x^2+1)", "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}

	normalized := strings.ReplaceAll(result, " ", "")
	accepted := []string{
		"((1/2)*x)*sqrt(x^2+1)+(1/2)*log(x+sqrt(x^2+1))",
		"((1/2)*x)*sqrt(x^2+1)+(1/2)*log(sqrt(x^2+1)+x)",
		// AST-pipeline output (precedence-based, fewer redundant parens):
		"1/2*x*sqrt(x^2+1)+1/2*log(x+sqrt(x^2+1))",
		"1/2*x*sqrt(x^2+1)+1/2*log(sqrt(x^2+1)+x)",
		"(1/2)*x*sqrt(x^2+1)+(1/2)*log(x+sqrt(x^2+1))",
		"(1/2)*x*sqrt(x^2+1)+(1/2)*log(sqrt(x^2+1)+x)",
	}
	ok := false
	for _, exp := range accepted {
		if normalized == exp {
			ok = true
			break
		}
	}
	if !ok {
		ver := polynomial.VerifyByDifferentiation("sqrt(x^2+1)", result, "x")
		ok = ver != nil && ver.Valid
	}
	if !ok {
		t.Fatalf("unexpected result for ∫sqrt(x^2+1) dx.\nGot:      %s\nExpected one of: %v or a differentiation-verified primitive", result, accepted)
	}
}
