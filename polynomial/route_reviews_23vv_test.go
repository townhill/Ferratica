package polynomial

// Tests that back the written reviews of the pre-exact allowlist (Ferratica-23vv). Each
// hypothesis a review says a route checks has a case here that fails without the check.

import (
	"math/big"
	"testing"

	"ferratica/parser"
)

// lcm-radical-basevar: x -> u^n is exact for u = x^(1/n) (Log u = Log x / n), so x^(p/q) = u^(p*n/q)
// on principal branches. Flattening a NESTED power (x^v)^w to x^(v*w) is exact only when w is an
// integer or -1 < v <= 1 (Corless-Jeffrey Thm 1/2: (z^v)^w = z^(v*w) * exp(2*pi*i*w*K(v*ln z)),
// K = 0 on the whole plane iff -1 < v <= 1). ((x^2)^(1/4) is NOT x^(1/2): they differ by a sign for
// Re x < 0.)
func TestLCMRadicalBaseVarDeclinesBranchInexactNestedPowers23vv(t *testing.T) {
	declines := []string{
		"1/(1+(x^2)^(1/4)+x^(1/3))",    // w = 1/4, v = 2: not exact
		"1/(1+sqrt(x^2)+x^(1/3))",      // sqrt(x^2) = |x| on R, ±x on C
		"1/(1+(x^3)^(1/6)+x^(1/4))",    // v = 3
		"1/(1+(x^(-2))^(1/2)+x^(1/3))", // v = -2
		"1/(1+(x^(-1))^(1/2)+x^(1/3))", // v = -1 is the open end: arg = pi gives K = -1 for... excluded
	}
	for _, src := range declines {
		e, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", src, errs)
		}
		if out, ok := tryIntegrateLCMRadicalBaseVar(e, "x"); ok {
			t.Errorf("%s: the route must decline a branch-inexact nested power, got %q", src, out)
		}
	}
	accepts := []string{
		"(x^(1/2))^3/(1+x^(1/3))", // integer outer exponent: always exact
		"1/(1+(x^(1/3))^(1/2))",   // inner exponent 1/3 in (-1,1]
		"1/(1+(x^(-1/2))^(1/3))",  // inner exponent -1/2 in (-1,1]
		"1/(1+(x^(1/2))^(1/3))",   // inner exponent 1/2 in (-1,1]
	}
	for _, src := range accepts {
		e, _ := parser.Parse(src)
		out, ok := tryIntegrateLCMRadicalBaseVar(e, "x")
		if !ok {
			t.Errorf("%s: the exact nested power must still be accepted", src)
			continue
		}
		// The answers carry algebraic constants (cbrt of large rationals) whose float64 cancellation
		// is noisy, so use the 256-bit arbiter, not the float64-only helper.
		if refuted, why := preExactIndependentRefutation(src, out, "x", nil); refuted {
			t.Errorf("%s: answer %q is refuted on principal branches: %s", src, out, why)
		}
	}
}

// cbrt is the principal cube root, of a negative real constant too (one notation,
// Ferratica-2je1n and Ferratica-h65e2; this test pinned the opposite, real-root
// reading until then, under which the gate certified Cardano answers that are wrong as printed).
// The CLI's evalf gives cbrt(-8) = 1 + sqrt(3)*i, so d/dx[x*cbrt(-8)] is not -2.
func TestRefuterReadsCbrtOfNegativeConstantsAsPrincipalRoots23vv(t *testing.T) {
	if refuted, _ := preExactIndependentRefutation("-2", "x*cbrt(-8)", "x", nil); !refuted {
		t.Fatalf("x*cbrt(-8) is (1+sqrt(3)*i)*x under the principal cube root: -2 must be refuted")
	}
	// The real cube root of -8 is written -cbrt(8).
	if refuted, d := preExactIndependentRefutation("-2", "x*(-cbrt(8))", "x", nil); refuted {
		t.Fatalf("x*(-cbrt(8)) is -2*x: %s", d)
	}
	if refuted, d := preExactIndependentRefutation("1+sqrt(-3)", "x*cbrt(-8)", "x", nil); refuted {
		t.Fatalf("x*cbrt(-8) is (1+sqrt(-3))*x under the principal cube root: %s", d)
	}
	if refuted, _ := preExactIndependentRefutation("-3", "x*cbrt(-8)", "x", nil); !refuted {
		t.Fatalf("a wrong constant must still be refuted")
	}
	// A cbrt that involves the variable has the same principal reading (the identity
	// cbrt(x) = x^(1/3) that the display rewrite relies on).
	if refuted, d := preExactIndependentRefutation("1/(3*x^(2/3))", "cbrt(x)", "x", nil); refuted {
		t.Fatalf("cbrt(x) is x^(1/3) off the axis: %s", d)
	}
}

// lcm-radical-basevar accepts the u-space answer only when the inner exact-core result passes the
// in-field differentiation check (route_inner_evidence.go). A skipped or failed inner check is not
// evidence: the route declines.
func TestLCMRadicalBaseVarRequiresInnerEvidence23vv(t *testing.T) {
	e, _ := parser.Parse("1/(1+x^(1/3))")
	out, ok := tryIntegrateLCMRadicalBaseVar(e, "x")
	if !ok {
		t.Fatalf("control: the route must handle 1/(1+x^(1/3)), got %q", out)
	}
	if good, why := pin23vvAnswerChecks("1/(1+x^(1/3))", out, "x"); !good {
		t.Fatalf("control answer %q: %s", out, why)
	}
	defer func(old func(*IntegrationResult, *PolyOverField, *PolyOverField, *DifferentialField) *VerificationResult) {
		verifyInnerCoreResult = old
	}(verifyInnerCoreResult)
	for name, ver := range map[string]*VerificationResult{
		"mismatch":     {Valid: false, Details: "D(result) != integrand"},
		"skipped":      {Valid: true, Skipped: true, Details: "skipped: advisory"},
		"absent check": nil,
	} {
		ver := ver
		verifyInnerCoreResult = func(*IntegrationResult, *PolyOverField, *PolyOverField, *DifferentialField) *VerificationResult {
			return ver
		}
		if got, ok := tryIntegrateLCMRadicalBaseVar(e, "x"); ok {
			t.Errorf("%s inner check must make the route decline, got %q", name, got)
		}
	}
}

// radical-rational-subfield-descent accepts an image answer only when the INNER integration is a
// Success carrying a genuine verification (route_inner_evidence.go).
func TestRadicalRationalPullbackRequiresInnerEvidence23vv(t *testing.T) {
	const src = "1/((2+3*x^5)^(1/5)*(5+7*x^5))"
	e, _ := parser.Parse(src)
	out, ok := tryIntegrateRadicalRationalPullback(e, "x")
	if !ok {
		t.Fatalf("control: the route must handle %s", src)
	}
	if refuted, why := preExactIndependentRefutation(src, out, "x", nil); refuted {
		t.Fatalf("control answer is refuted: %s", why)
	}
	defer func(old func(string, string, *IntegrateOptions, ...Tracer) (*IntegrationOutcome, error)) {
		innerIntegrateExprFn = old
	}(innerIntegrateExprFn)
	real := innerIntegrateExprFn
	mutations := map[string]func(*IntegrationOutcome){
		"unsupported status": func(o *IntegrationOutcome) { o.Status = IntegrationStatusUnsupported },
		"skipped record": func(o *IntegrationOutcome) {
			o.Certificate.Verification = &VerificationResult{Valid: true, Skipped: true, Details: "skipped: advisory"}
		},
		"no record": func(o *IntegrationOutcome) { o.Certificate.Verification = nil },
		"invalid record": func(o *IntegrationOutcome) {
			o.Certificate.Verification = &VerificationResult{Valid: false, Details: "verification failed"}
		},
	}
	install := func(mutate func(*IntegrationOutcome)) {
		innerIntegrateExprFn = func(expr, v string, opts *IntegrateOptions, tr ...Tracer) (*IntegrationOutcome, error) {
			o, err := real(expr, v, opts, tr...)
			if o != nil && o.Certificate != nil {
				mutate(o)
			}
			return o, err
		}
	}
	// THE CORRECT (STRICT) RULE: with the pending-review relaxation removed an unverified inner
	// result makes the route decline.
	saved := pendingReviewInnerEvidenceRoutes
	pendingReviewInnerEvidenceRoutes = map[string]string{}
	for name, mutate := range mutations {
		install(mutate)
		if got, ok := tryIntegrateRadicalRationalPullback(e, "x"); ok {
			t.Errorf("strict rule, %s: an inner result that is not verified must make the route decline, got %q", name, got)
		}
	}
	pendingReviewInnerEvidenceRoutes = saved
	// PENDING REVIEW (Ferratica-4wco): the legacy behaviour is back for an inner result that
	// printed a formula ...
	for name, mutate := range mutations {
		install(mutate)
		if _, ok := tryIntegrateRadicalRationalPullback(e, "x"); !ok {
			t.Errorf("pending-review rule, %s: the legacy behaviour (accept a printed formula) is expected", name)
		}
	}
	// ... but never for a refuted record, a refutation veto outcome, or the no-answer sentinel.
	for name, mutate := range map[string]func(*IntegrationOutcome){
		"refuted record": func(o *IntegrationOutcome) {
			o.Certificate.Verification = &VerificationResult{Valid: false, Details: "refuted: D(answer) != integrand at x = 2"}
		},
		"veto outcome": func(o *IntegrationOutcome) {
			o.Status = IntegrationStatusUnsupported
			o.Certificate.Engine = "refutation-veto"
		},
		"no-answer text": func(o *IntegrationOutcome) { o.Formatted = "Non-elementary integral" },
	} {
		install(mutate)
		if got, ok := tryIntegrateRadicalRationalPullback(e, "x"); ok {
			t.Errorf("pending-review rule, %s: must still decline, got %q", name, got)
		}
	}
}

// The affine-coordinate split is valid only if the expansion recomposes to the numerator exactly.
func TestRadicalPullbackHornerRecomposition23vv(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	two := NewRationalConst(big.NewRat(2, 1))
	one := NewRationalConst(big.NewRat(1, 1))
	// num = x^2 + 1 in the coordinate u = x + 1: x^2 + 1 = u^2 - 2u + 2.
	coordinate := x.Add(one)
	num := NewPolyVar("x").Mul(NewPolyVar("x")).Add(NewPolyConst(big.NewRat(1, 1)))
	good := []*RationalFunc{two, two.Neg(), one}
	if !radicalPullbackHornerRecomposes(good, coordinate, num) {
		t.Fatalf("u^2 - 2u + 2 recomposes to x^2 + 1")
	}
	bad := []*RationalFunc{two, two.Neg(), two}
	if radicalPullbackHornerRecomposes(bad, coordinate, num) {
		t.Fatalf("a wrong expansion must not recompose")
	}
	if radicalPullbackHornerRecomposes([]*RationalFunc{nil}, coordinate, num) {
		t.Fatalf("a missing coefficient must not recompose")
	}
}

// primitive-logarithm-rde: D[x/L] = (L - x*L')/L^2 equals (L-1)/L^2 only when x*L' = 1, i.e. L is
// c + log(x). W1 shipped x/(2*log(x)+3) for (2*log(x)+2)/(2*log(x)+3)^2 because the numerator is
// L-1 for that L too.
func TestPrimitiveLogQuotientRequiresUnitLogDerivative23vv(t *testing.T) {
	declines := []string{
		"(2*log(x)+2)/(2*log(x)+3)^2",
		"(3*log(x)+2)/(3*log(x)+3)^2",
		"(a*log(x)+a-1)/(a*log(x)+1)^2",
		"(1-log(x)-3)/(3-log(x))^2",
	}
	for _, src := range declines {
		e, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", src, errs)
		}
		if out, ok := tryIntegratePrimitiveLogQuotient(e, "x"); ok {
			t.Errorf("%s: L' != 1/x, the route must decline, got %q", src, out)
		}
	}
	accepts := []string{
		"(log(x)+3-1)/(log(x)+3)^2",
		"(log(x)-1)/log(x)^2",
		"5*(c+log(x)-1)/(c+log(x))^2",
		"(log(x)-3)/(log(x)-2)^2",
	}
	for _, src := range accepts {
		e, _ := parser.Parse(src)
		out, ok := tryIntegratePrimitiveLogQuotient(e, "x")
		if !ok {
			t.Errorf("%s: the genuine c+log(x) family must still be handled", src)
			continue
		}
		if good, why := pin23vvAnswerChecks(src, out, "x"); !good {
			t.Errorf("%s: answer %q is wrong: %s", src, out, why)
		}
	}
}

// symbolic-affine-cubic-rationalization: the antiderivative divides by s = cbrt(q), q = (b*c-d*a)/d;
// q = 0 (the denominator proportional to a+b*x) makes it 0/0.
func TestSymbolicAffineCubicDeclinesDegenerateQ23vv(t *testing.T) {
	for _, src := range []string{
		"(1+x)^(1/3)/(2+2*x)",
		"(a+b*x)^(1/3)/(a+b*x)",
		"(a+b*x)^(1/3)/(2*a+2*b*x)",
		"5*(3+2*x)^(1/3)/(6+4*x)",
	} {
		e, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", src, errs)
		}
		if out, ok := tryIntegrateSymbolicAffineCubicOverAffine(e, "x"); ok {
			t.Errorf("%s: q = 0 must decline, got %q", src, out)
		}
	}
	for _, src := range []string{
		"(1+x)^(1/3)/(2+3*x)",
		"(a+b*x)^(1/3)/(c+d*x)",
		"k*(a+b*x)^(1/3)/(c+d*x)",
		"(5-2*x)^(1/3)/(7+x)",
	} {
		e, _ := parser.Parse(src)
		out, ok := tryIntegrateSymbolicAffineCubicOverAffine(e, "x")
		if !ok {
			t.Errorf("%s: the genuine family must still be handled", src)
			continue
		}
		if refuted, why := preExactIndependentRefutation(src, out, "x", nil); refuted {
			t.Errorf("%s: answer %q is refuted: %s", src, out, why)
		}
	}
}

// integrateCertifiedSubstitutionImage used to check only Verification.Valid, which is true on a
// SKIPPED check too; a skipped inner record is not a certificate (route_inner_evidence.go).
func TestCertifiedSubstitutionImageRequiresNonSkippedInnerRecord23vv(t *testing.T) {
	img, _ := parser.Parse("1/(1+u^2)")
	if _, _, ok := integrateCertifiedSubstitutionImage(img, "u"); !ok {
		t.Fatalf("control: a genuinely verified rational image must be accepted")
	}
	defer func(old func(string, string, *IntegrateOptions, ...Tracer) (*IntegrationOutcome, error)) {
		innerIntegrateExprFn = old
	}(innerIntegrateExprFn)
	real := innerIntegrateExprFn
	// skippedInner makes the inner call report a Valid-but-skipped record, and optionally replaces
	// the inner answer.
	skippedInner := func(answer string) {
		innerIntegrateExprFn = func(expr, v string, opts *IntegrateOptions, tr ...Tracer) (*IntegrationOutcome, error) {
			o, err := real(expr, v, opts, tr...)
			if o != nil && o.Certificate != nil {
				o.Certificate.Verified = true
				o.Certificate.Verification = &VerificationResult{Valid: true, Skipped: true, Details: "skipped: advisory"}
				if answer != "" {
					o.Formatted = answer
				}
			}
			return o, err
		}
	}
	// A skipped record alone is not evidence: cbrt images are outside both exact field certificates.
	cb, _ := parser.Parse("cbrt(u)")
	skippedInner("")
	if out, _, ok := integrateCertifiedSubstitutionImage(cb, "u"); ok {
		t.Fatalf("a Valid-but-skipped inner record must not certify an image the exact certificates cannot decide, got %q", out)
	}
	// ... but the gate's exact field certificate can stand in for the skipped check when it decides
	// the pair (image, inner answer) (innerOutcomeEvidenceFor) ...
	skippedInner("")
	if _, _, ok := integrateCertifiedSubstitutionImage(img, "u"); !ok {
		t.Errorf("a skipped inner record with an exactly certified answer must be accepted")
	}
	// ... and never for a wrong inner answer.
	skippedInner("arctan(2*u)")
	if out, _, ok := integrateCertifiedSubstitutionImage(img, "u"); ok {
		t.Errorf("a skipped inner record with a WRONG answer must not be accepted, got %q", out)
	}
}
