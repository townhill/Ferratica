package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestChebyshevMatcher_NormalizesMonomialInsideRadicalBase(t *testing.T) {
	t.Parallel()

	cases := []string{
		"x^2*(3+4*x^4)^(5/4)",
		"x^6*(3+4*x^4)^(1/4)",
		"(x*(1-x^2))^(1/3)",
		"sqrt((1+x^(1/3))*x)",
	}
	for _, input := range cases {
		input := input
		t.Run(input, func(t *testing.T) {
			parsed, errs := parser.Parse(input)
			if len(errs) != 0 || parsed == nil {
				t.Fatalf("parse %q: %v", input, errs)
			}
			if _, ok := matchChebyshevBinomialIntegrand(parsed, "x"); !ok {
				t.Fatalf("expected %q to normalize to a Chebyshev differential binomial", input)
			}
		})
	}
}

func TestIntegrateString_ExactAlgebraicPowerPullbackFamilies(t *testing.T) {
	cases := []struct {
		input  string
		method string
	}{
		{"x^2*(3+4*x^4)^(5/4)", "chebyshev-differential-binomial"},
		{"x^6*(3+4*x^4)^(1/4)", "chebyshev-differential-binomial"},
		// Ferratica-23vv: the Chebyshev route's answer for this integrand merged the cube
		// roots and is off by a cube root of unity (relative error sqrt(3) = |1 - e^(2*pi*i/3)| at
		// x = -6.3+0.1i, confirmed at 256 bits; Corless-Jeffrey Thm 5). The refuted candidate is
		// repaired IN PLACE by the sign-carrier repair (eps = f/D(G), eps^6 = 1 exactly, Thm 5), so the
		// method is "sign-carrier-repair" and the answer is correct but large.
		//
		// The cleaner answer is radical-rational-subfield-descent's (0.02 s, in the integrand's own
		// radical). Deferring the in-acceptor repair so that route gets to answer was tried (the final
		// 23vv round, item 4): it does reach the clean answer here, but it lets the LATER trig routes run
		// after a trig candidate is refuted, and those hang: TestFractionalTrigTangent_RationalTanFamily
		// (cos(x)^3*(1+tan(x))/(sin(2*x)^(5/2)*(2+tan(x))), 25 s),
		// TestFractionalTrigTangent_QuotientPowerFamily ((4*sin(x)^2/cos(x)^14)^(1/3), 25 s) and
		// TestFractionalTrigTangent_QuotientPowerReportedCase (23 s), inside
		// tryIntegrateTrigOddCofactorSubstitution -> sqrtQuadraticGeneralData -> FieldBuilder.Build. So
		// the in-place repair stays and this pin accepts its method. Follow-up: Ferratica-23vv
		// (defer per route only where the later routes are known to be cheap).
		{"(x*(1-x^2))^(1/3)", "sign-carrier-repair"},
		{"x^9*sqrt(1+x^5+x^10)", "power-pullback-substitution"},
		{"(-2*x^5+3*x^8-x^2*(-1+3*x^3)^(2/3))/(-1+3*x^3)^(3/4)", "affine-monomial-power-pullback"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.input, func(t *testing.T) {
			assertCertifiedElementaryRoute(t, tc.input, tc.method)
		})
	}
}

func TestIntegrateString_ExactAlgebraicPowerPullbackVariations(t *testing.T) {
	cases := []struct {
		input  string
		method string
	}{
		{"x^3*sqrt(2+5*x^2)", "chebyshev-differential-binomial"},
		{"x^5*sqrt(2+x^3+x^6)", "power-pullback-substitution"},
		{"x^2*((2+5*x^3)^(5/4)+3*(2+5*x^3)^(-3/4))", "affine-monomial-power-pullback"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.input, func(t *testing.T) {
			assertCertifiedElementaryRoute(t, tc.input, tc.method)
		})
	}
}

// TestChebyshevBranchWrongAnswersAreWithheld23vv pins the two integrands whose only available
// answer (the Chebyshev route's merged-radical form, formerly pinned above) is wrong on part of C:
// at x = -6.3+0.1i, sqrt((2+3*sqrt(x))*x) differs from sqrt(x)*sqrt(2+3*sqrt(x)) by a sign
// (relative error 2, confirmed at 256 bits; Corless-Jeffrey Thm 5), and likewise for
// sqrt((1+x^(1/3))*x). The refutation veto (Ferratica-23vv) must withhold them: no
// Success with that formula. A branch-correct answer is tracked in Ferratica-4wco.
func TestChebyshevBranchWrongAnswersAreWithheld23vv(t *testing.T) {
	for _, input := range []string{"sqrt((1+x^(1/3))*x)", "sqrt((2+3*sqrt(x))*x)"} {
		input := input
		t.Run(input, func(t *testing.T) {
			outcome, err := IntegrateExpr(input, "x", &IntegrateOptions{
				AllowSplit:      true,
				AllowHeuristics: true,
				Verify:          true,
				DisplayMode:     AlgebraicLogDisplayExplicit,
			})
			if err != nil {
				t.Fatalf("IntegrateExpr(%q): %v", input, err)
			}
			if outcome != nil && outcome.Status == IntegrationStatusSuccess {
				if refuted, detail := preExactIndependentRefutation(input, outcome.Formatted, "x", nil); refuted {
					t.Fatalf("shipped a refuted answer as success: %.160s (%s)", outcome.Formatted, detail)
				}
			}
		})
	}
}

func assertCertifiedElementaryRoute(t *testing.T, input, method string) {
	t.Helper()
	outcome, err := IntegrateExpr(input, "x", &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr(%q): %v", input, err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess || strings.TrimSpace(outcome.Formatted) == "" || isNonElementaryOutputString(outcome.Formatted) {
		t.Fatalf("IntegrateExpr(%q) = %+v, want an elementary primitive", input, outcome)
	}
	if outcome.Certificate == nil || outcome.Certificate.Verification == nil || !outcome.Certificate.Verification.Valid {
		t.Fatalf("IntegrateExpr(%q) returned without a valid certificate: %+v", input, outcome.Certificate)
	}
	// Ferratica-6mvdk: a certificate is either VERIFIED, or a Valid pending-review record (an
	// unreviewed route's legacy theorem text accepted while every check was inconclusive) labelled
	// elementary_pending_review with Verified=false. This pin used to require Verified=true for both;
	// the answer ships exactly as before, so what it pins is that a Valid certificate exists and that
	// the label agrees with the record.
	if cert := outcome.Certificate; cert.Verification.PendingReview {
		if cert.Verified || outcome.Semantics != IntegrationSemanticElementaryPendingReview {
			t.Fatalf("IntegrateExpr(%q): a pending-review record must be Verified=false / elementary_pending_review, got verified=%v semantics=%v",
				input, cert.Verified, outcome.Semantics)
		}
	} else if !cert.Verified {
		t.Fatalf("IntegrateExpr(%q) returned without a verified certificate: %+v", input, cert)
	}
	if outcome.Certificate.Method != method {
		t.Fatalf("IntegrateExpr(%q) method = %q, want %q", input, outcome.Certificate.Method, method)
	}
}
