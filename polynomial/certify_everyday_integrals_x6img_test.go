package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-x6img: everyday integrals that shipped uncertified are now certified exactly
// (branch-safe field certificate, arcsinh, one odd radical, Kummer M derivative rule, skipped-answer
// upgrade), and the branch-unsafe certificate of arcsin(x) for 1/(sqrt(x-1)*sqrt(-1-x)) is refused.

const (
	x6imgCase1 = "(1/2)*x*sqrt(1 + x^2) + (1/2)*arcsinh(x)"
	x6imgCase2 = "(((1 + x^1)^(1/2)/x^(1/2))^3 + (1 + x^1)^(1/2)/x^(1/2))/(4*((1 + x^1)^(1/2)/x^(1/2))^4 - 8*((1 + x^1)^(1/2)/x^(1/2))^2 + 4) + 1/8*log(((1 + x^1)^(1/2)/x^(1/2) - 1)/((1 + x^1)^(1/2)/x^(1/2) + 1))"
	x6imgCase3 = "(-1)/3*log((1 + x^3)^(1/3)/x^1 - 1) + 1/6*log(3*((1 + x^3)^(1/3)/x^1)^2 + 3*(1 + x^3)^(1/3)/x^1 + 3) + (-1)/sqrt(3)*arctan((2*(1 + x^3)^(1/3)/x^1 + 1)/sqrt(3))"
	x6imgCase4 = "x*Hypergeometric1F1(1/2, 3/2, x^2)"
)

func x6imgIntegrate(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	o, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
	if err != nil || o == nil {
		t.Fatalf("IntegrateExpr(%q): %v", expr, err)
	}
	return o
}

func TestX6imgFiveIntegralsAreCertified(t *testing.T) {
	cases := []struct {
		expr, formatted string
		sem             IntegrationSemanticStatus
	}{
		{"sqrt(x^2+1)", x6imgCase1, IntegrationSemanticProvedElementary},
		{"sqrt(x)*sqrt(x+1)", x6imgCase2, IntegrationSemanticProvedElementary},
		{"1/(1+x^3)^(1/3)", x6imgCase3, IntegrationSemanticProvedElementary},
		{"exp(x^2)", x6imgCase4, IntegrationSemanticCertifiedSpecialFunction},
		{"1/(sqrt(1+x)*sqrt(1-x))", "arcsin(x)", IntegrationSemanticProvedElementary},
	}
	for _, c := range cases {
		o := x6imgIntegrate(t, c.expr)
		if o.Status != IntegrationStatusSuccess || o.Semantics != c.sem || o.Certificate == nil || !o.Certificate.Verified {
			t.Errorf("%s: status=%v semantics=%v verified=%v", c.expr, o.Status, o.Semantics, o.Certificate != nil && o.Certificate.Verified)
		}
		if o.Formatted != c.formatted {
			t.Errorf("%s: shipped answer changed:\n got  %s\n want %s", c.expr, o.Formatted, c.formatted)
		}
	}
}

// Variations of the same families, pinned to what they actually do.
func TestX6imgVariations(t *testing.T) {
	certified := []string{"sqrt(x^2+4)", "sqrt(4*x^2+1)", "x^2*sqrt(x^2+1)", "sqrt(x)*sqrt(x+2)", "sqrt(2*x)*sqrt(x+1)",
		"1/(1-x^3)^(1/3)", "1/(sqrt(1+2*x)*sqrt(1-2*x))"}
	for _, e := range certified {
		o := x6imgIntegrate(t, e)
		if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary || !o.Certificate.Verified {
			t.Errorf("%s: status=%v sem=%v verified=%v", e, o.Status, o.Semantics, o.Certificate.Verified)
		}
	}
	// exp(x^2+x): its answer carries the constant exp(-1/4), which the exact check declines; the final
	// branch-aware complex-AD check of special-function answers certifies it (Ferratica-ksb37).
	special := []string{"x/(1+x^3)^(1/3)", "exp(2*x^2)", "3*exp(x^2)", "exp(x^2/2)", "exp(x)/sqrt(x)", "exp(x^2+x)"}
	for _, e := range special {
		o := x6imgIntegrate(t, e)
		if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticCertifiedSpecialFunction || !o.Certificate.Verified {
			t.Errorf("%s: status=%v sem=%v verified=%v", e, o.Status, o.Semantics, o.Certificate.Verified)
		}
	}
	// NOT certified, kept honest: the answer ships labelled pending review.
	//   1/(1+x^5)^(1/5): the quintic residue towers carry nested constant radicals (several degree-2
	//     constants beside the fifth root), outside the Kummer-independence check.
	for _, e := range []string{"1/(1+x^5)^(1/5)"} {
		o := x6imgIntegrate(t, e)
		if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticElementaryPendingReview || o.Certificate.Verified {
			t.Errorf("%s: status=%v sem=%v verified=%v", e, o.Status, o.Semantics, o.Certificate.Verified)
		}
	}
	// arcsin(x/2): the exact certificate declines (the proportional-radical elimination does not
	// reach sqrt(2+x)*sqrt(2-x)); the answer ships with the unsupported status as before.
	if o := x6imgIntegrate(t, "1/(sqrt(2+x)*sqrt(2-x))"); o.Status != IntegrationStatusUnsupported || o.Certificate.Verified {
		t.Errorf("1/(sqrt(2+x)*sqrt(2-x)): status=%v verified=%v", o.Status, o.Certificate.Verified)
	}
}

func TestX6imgExactFieldCertificateControls(t *testing.T) {
	refuse := [][2]string{
		{"1/(sqrt(x-1)*sqrt(-1-x))", "arcsin(x)"},
		{"1/(sqrt(-1-x)*sqrt(x-1))", "arcsin(x)"},
		{"1/(sqrt(1+x)*sqrt(1-x))", "-arcsin(x)"},
		{"1/(sqrt(1+x)*sqrt(1-x))", "2*arcsin(x)"},
		{"1/sqrt(x^2+1)", "x*arcsinh(x)"},
		{"1/sqrt(x^2+1)", "2*arcsinh(x)"},
		{"sqrt(x^2+1)", "(1/2)*x*sqrt(1 + x^2) - (1/2)*arcsinh(x)"},
		{"1/(sqrt(x+1)*sqrt(x-1))", "arccosh(x)"},
		{"1/(1+x^3)^(1/3)", strings.Replace(x6imgCase3, "1/6*log", "1/5*log", 1)},
		{"sqrt(x)*sqrt(x+1)", strings.Replace(x6imgCase2, "1/8*log", "1/4*log", 1)},
		// y^3 = x^3 is reducible and the principal (x^3)^(1/3) differs from x for x < 0.
		{"1/(x^3)^(1/3)", "log(x)"},
	}
	for _, c := range refuse {
		if _, ok := preExactExactFieldCertificate(c[0], c[1], "x"); ok {
			t.Errorf("certificate must REFUSE %q -> %q", c[0], c[1])
		}
	}
	accept := [][2]string{
		{"1/(sqrt(1+x)*sqrt(1-x))", "arcsin(x)"},
		{"1/sqrt(1-x^2)", "arcsin(x)"},
		{"1/sqrt(x^2+1)", "arcsinh(x)"},
		{"sqrt(x^2+1)", x6imgCase1},
		{"sqrt(x)*sqrt(x+1)", x6imgCase2},
		{"1/(1+x^3)^(1/3)", x6imgCase3},
	}
	for _, c := range accept {
		if _, ok := preExactExactFieldCertificate(c[0], c[1], "x"); !ok {
			t.Errorf("certificate must ACCEPT %q -> %q", c[0], c[1])
		}
	}
}

// (x^2)^(1/3) = y, y^3 = x^2 (multiplicity 2, coprime to 3: a field). D(y) = (2/3) y/x, so
// D(3*y*x^(-1)*...) is checked by hand: D(y/x) = (2/3)y/x^2 - y/x^2 = -(1/3) y/x^2, hence
// D(-3*y/x) = y/x^2 = (x^2)^(1/3)/x^2.
func TestX6imgOddRadicalMultiplicityCoprime(t *testing.T) {
	if _, ok := preExactExactFieldCertificate("(x^2)^(1/3)/x^2", "(-3)*(x^2)^(1/3)/x", "x"); !ok {
		t.Errorf("(x^2)^(1/3)/x^2 -> -3*(x^2)^(1/3)/x should be certified (y^3 - x^2 is irreducible)")
	}
	if _, ok := preExactExactFieldCertificate("(x^2)^(1/3)/x^2", "3*(x^2)^(1/3)/x", "x"); ok {
		t.Errorf("wrong sign must be refused")
	}
}

func TestX6imgKummerMDerivativeRule(t *testing.T) {
	run := func(integrand, answer string) *VerificationResult {
		i, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %q", integrand)
		}
		a, errs := parser.Parse(answer)
		if len(errs) > 0 {
			t.Fatalf("parse %q", answer)
		}
		return verifyKummerMByDerivativeRule(integrand, answer, i, a, "x")
	}
	accept := [][2]string{
		{"exp(x^2)", x6imgCase4},
		{"exp(x)/sqrt(x)", "(x^(1/2)/(1/2))*Hypergeometric1F1(1/2,3/2,x)"},
		{"exp(2*x^2)", "(x)*Hypergeometric1F1(1/2,3/2,(2)*((x)^2))"},
	}
	for _, c := range accept {
		if !run(c[0], c[1]).Certifies() {
			t.Errorf("should certify %q -> %q", c[0], c[1])
		}
	}
	refuse := [][2]string{
		{"exp(x^2)", "2*x*Hypergeometric1F1(1/2,3/2,x^2)"},
		{"exp(x^2)", "x*Hypergeometric1F1(1/2,3/2,2*x^2)"},
		{"exp(x^2)", "x*Hypergeometric1F1(1/2,5/2,x^2)"},
		{"exp(x^2)", "x*Hypergeometric1F1(1/2,3/2,x^2)+x"},
		{"exp(x^2)", "x^2*Hypergeometric1F1(1/2,3/2,x^2)"},
		{"exp(-x^2)", "x*Hypergeometric1F1(1/2,3/2,x^2)"},
	}
	for _, c := range refuse {
		if run(c[0], c[1]).Certifies() {
			t.Errorf("must NOT certify %q -> %q", c[0], c[1])
		}
	}
}

func TestX6imgAcceptanceReasonText(t *testing.T) {
	pending := preExactAcceptanceReason("substitution family", newRouteRecomputation("details"), "step 4b")
	if strings.Contains(pending, "verified:") || !strings.Contains(pending, "PENDING REVIEW") {
		t.Errorf("pending reason wrong: %q", pending)
	}
	ok := preExactAcceptanceReason("direct elementary family", newVerified("details"), "exact certificate")
	if !strings.Contains(ok, "and verified: exact certificate") || strings.Contains(ok, "PENDING") {
		t.Errorf("verified reason wrong: %q", ok)
	}
}

// Ferratica-x6img: a Hypergeometric1F1 call inside log/exp/sqrt, a non-integer power or a power
// exponent was built with D(T)=0 and certified wrongly. The derivative rule now declines those shapes
// and still decides rational uses (sums, products, quotients, integer powers).
func TestX6imgKummerMDeclinesNonRationalUse(t *testing.T) {
	const M = "Hypergeometric1F1(1/2,3/2,x)"
	direct := func(integrand, answer string) *VerificationResult {
		i, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %q", integrand)
		}
		a, errs := parser.Parse(answer)
		if len(errs) > 0 {
			t.Fatalf("parse %q", answer)
		}
		return verifyKummerMByDerivativeRule(integrand, answer, i, a, "x")
	}
	certifiedBoth := func(integrand, answer string) (bool, bool) {
		r := direct(integrand, answer)
		v := VerifyByDifferentiation(integrand, answer, "x")
		return r != nil && r.Certifies(), v != nil && v.Certifies()
	}
	mustNot := [][2]string{
		{"1", "x+log(" + M + ")"},
		{"1", "x+exp(" + M + ")"},
		{"1", "x+log(Hypergeometric1F1(1/2,3/2,x^2))"},
		{"1", "x+sqrt(" + M + ")"},
		{"1", "x+(" + M + ")^(1/2)"},
		{"1", "x+2^" + M},
		{"1", "x+exp(x*" + M + ")"},
		{"1", "x+" + M + "^2"},
		{"1", "x+1/(1+" + M + ")"},
		{"exp(x^2)", "x*Hypergeometric1F1(1/2,3/2,Hypergeometric1F1(1/2,3/2,x))"},
		{"exp(a*x^2)", "x*Hypergeometric1F1(1/2,3/2,x^2)"},
		{"exp(a*x^2)", "2*x*Hypergeometric1F1(1/2,3/2,a*x^2)"},
	}
	for _, c := range mustNot {
		d, v := certifiedBoth(c[0], c[1])
		if d || v {
			t.Errorf("must NOT certify %q -> %q (direct=%v, VerifyByDifferentiation=%v)", c[0], c[1], d, v)
		}
	}
	// The six non-rational shapes must be declined outright, not merely refuted.
	for _, c := range mustNot[:7] {
		if r := direct(c[0], c[1]); r != nil {
			t.Errorf("non-rational use %q should decline (nil), got %q", c[1], r.Details)
		}
	}
	// Rational uses that are correct still certify.
	mustYes := [][2]string{
		{"exp(x^2)", "x*Hypergeometric1F1(1/2,3/2,x^2)"},
		// Squares and quotients of M are rational uses; the M terms cancel, so the integrand is M-free.
		{"exp(x^2)", "x*Hypergeometric1F1(1/2,3/2,x^2)+Hypergeometric1F1(1/2,3/2,x^2)^2-Hypergeometric1F1(1/2,3/2,x^2)^2"},
		// D(xT) = T + x*(1/2)(2ax/(a x^2))(E - T) = E.
		{"exp(a*x^2)", "x*Hypergeometric1F1(1/2,3/2,a*x^2)"},
	}
	// D(x^2 T^2) = 2xT^2 + 2x^2 T T' with T' = (E - T)/x equals 2xTE, so this pair is correct, but its
	// integrand contains M, which the rule declines by design: only numerically consistent, never exact.
	if v := VerifyByDifferentiation("2*x*Hypergeometric1F1(1/2,3/2,x^2)*exp(x^2)", "x^2*Hypergeometric1F1(1/2,3/2,x^2)^2", "x"); v == nil || v.Certifies() {
		t.Errorf("M-bearing integrand is outside the rule and must not be certified exactly: %+v", v)
	}
	for _, c := range mustYes {
		v := VerifyByDifferentiation(c[0], c[1], "x")
		if v == nil || !v.Certifies() {
			t.Errorf("should certify %q -> %q, got %+v", c[0], c[1], v)
			continue
		}
		if c[0] == "exp(x^2)" && !strings.HasPrefix(v.Details, "✓ verified exactly: D(M(a,a+1,w))") {
			t.Errorf("wrong certificate for %q: %q", c[1], v.Details)
		}
	}
}
