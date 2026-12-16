package polynomial

// Tests that back the second batch of written route reviews and the radical-free exact certificate
// (Ferratica-23vv, follow-up). Each hypothesis a review says a route checks has a case here
// that fails without the check.

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func routeRun23vv(t *testing.T, fn func(ast.Expr, string) (string, bool), src string) (string, bool) {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%q: %v", src, errs)
	}
	return fn(e, "x")
}

// affine-polynomial-hyperbolic-rde: the theorem is exact for every nonzero slope, and every
// hypothesis is checked (one sinh/cosh, affine coefficients free of x, nonzero slope).
func TestAffineTimesHyperbolic23vv(t *testing.T) {
	handled := []string{
		"(x+1)*cosh(a*x+b)",
		"(a*x+b)*sinh(c*x)",
		"x*sinh(x)*exp(a)",
		"x*sinh(x)*sqrt(a)",
		"(x/3+1/2)*sinh(2*x+1)",
		"5*x*cosh(3*x)",
		"(x-2)*sinh(x/2)",
		"(x-2)*sinh(-x/2)",
		"(a*x)*cosh(-a*x+1)",
		"(x+a)*cosh(x*b)*c",
	}
	for _, src := range handled {
		out, ok := routeRun23vv(t, tryIntegrateAffineTimesHyperbolicSymbolic, src)
		if !ok {
			t.Errorf("%q: the route must handle it", src)
			continue
		}
		if good, why := pin23vvAnswerChecks(src, out, "x"); !good {
			t.Errorf("%q: answer %q is wrong: %s", src, out, why)
		}
	}
	declined := []string{
		"x*sinh(0*x)",         // slope 0: the formula divides by k
		"x*sinh(x)*sinh(x)",   // two hyperbolic factors
		"x*exp(x)*sinh(x)",    // a carrier in the polynomial part
		"x*sinh(x^2)",         // the argument is not affine
		"x^2*sinh(x)",         // degree 2
		"sinh(x)",             // degree 0 (not the degree-one RDE)
		"x*sinh(x)/(1+x)",     // a nonconstant denominator
		"x*sinh(x)*tanh(x)",   // a second hyperbolic call (read as a CONSTANT by the builder: W-found)
		"x*cosh(x)*sech(x)",   // sech, csch, coth, tanh are not counted as sinh/cosh factors
		"x*sinh(x)*coth(2*x)", // ... and none of them is an x-free coefficient
		"(x+tanh(x))*cosh(x)", // a hyperbolic call inside the polynomial part
		"x*sinh(x)*sqrt(x)",   // a radical of x in the polynomial part
		"x*sinh(x*exp(x))",    // the slope carries a generator
		"x*sinh(sqrt(x)*2+1)", // not affine in x
	}
	for _, src := range declined {
		if out, ok := routeRun23vv(t, tryIntegrateAffineTimesHyperbolicSymbolic, src); ok {
			t.Errorf("%q: the route must decline, got %q", src, out)
		}
	}
}

// exp-poly-trig: x-free factors multiply the primitive in the degree-0 branch too. The branch
// dropped them, so a*exp(x)*sin(x) built exp(x)*(sin(x)-cos(x))/2 and only the finite-difference gate
// kept it from shipping.
func TestExpPolyTrigConstantFactors23vv(t *testing.T) {
	for _, src := range []string{
		"a*exp(x)*sin(x)",
		"2*exp(x)*sin(x)",
		"exp(x)*sin(x)*log(a)",
		"b*exp(2*x)*cos(3*x)",
		"d^x*sin(x)*a",
		"exp(a*x)*sin(b*x)*c",
		"(3/7)*exp(x)*cos(2*x)",
	} {
		out, ok := routeRun23vv(t, tryIntegrateExpPolyTrig, src)
		if !ok {
			t.Errorf("%q: the route must handle a constant factor", src)
			continue
		}
		if good, why := pin23vvAnswerChecks(src, out, "x"); !good {
			t.Errorf("%q: answer %q is wrong: %s", src, out, why)
		}
		if refuted, why := preExactIndependentRefutation(src, out, "x", nil); refuted {
			t.Errorf("%q: answer %q is refuted: %s", src, out, why)
		}
	}
}

// (b^u)^q = exp(q*u*log b) holds on C only for an integer q (Corless-Jeffrey Thm 5: the factor
// exp(2*pi*i*q*K(u*log b)) is locally constant but not 1 off the central strip). For a fractional q the
// route multiplies the primitive of the rewritten integrand by eps = f/f_rewritten, a root of unity of
// order dividing the denominator of q (eps^m = 1 is the theorem), so the answer is an antiderivative of f
// on EVERY region -- including where K(u*log b) != 0, which the samples below sit in.
func TestExpPolyTrigFractionalNestedPowerIsSignCarried23vv(t *testing.T) {
	// Points with |Im(x)*log b| > pi, where K != 0 and the unrepaired rewrite is wrong.
	farTwo := []complex128{0.3 + 5i, -0.7 + 6.5i, 1.2 - 5.5i, 0.4 + 9i}
	farThree := []complex128{0.3 + 4i, -0.7 + 6i, 1.2 - 4.5i, 0.4 + 8i}
	for _, tc := range []struct {
		src  string
		far  []complex128
		root string
	}{
		{"(2^x)^(1/2)*sin(x)", farTwo, "sign"},
		{"(3^x)^(1/3)*x*cos(x)", farThree, "cube root of unity"},
		{"cos(3/2*x)/(3^(3*x))^(1/4)", farThree, "fourth root of unity"},
	} {
		out, ok := routeRun23vv(t, tryIntegrateExpPolyTrig, tc.src)
		if !ok {
			t.Errorf("%q: the route must handle it with the %s carried", tc.src, tc.root)
			continue
		}
		if good, why := pin23vvAnswerChecks(tc.src, out, "x"); !good {
			t.Errorf("%q: answer %q is wrong near the real axis: %s", tc.src, out, why)
		}
		v, err := verifyByComplexADAt(out, tc.src, "x", nil, tc.far)
		if err != nil || v.checked < len(tc.far)-1 || v.worst > 1e-5 {
			t.Errorf("%q: answer %q is not an antiderivative where K(u*log b) != 0: %+v %v", tc.src, out, v, err)
		}
		// The unrepaired rewrite (what the route did before) is wrong there: this is the premise.
		e := mustParse23vv(t, tc.src)
		if rewritten, changed := rewritePositiveConstantNestedPowerCarriers(e, "x"); changed {
			plain, plainOK := tryIntegrateExpPolyTrig(rewritten, "x")
			if !plainOK {
				t.Fatalf("%q: the rewritten integrand must integrate", tc.src)
			}
			pv, perr := verifyByComplexADAt(plain, tc.src, "x", nil, tc.far)
			if perr == nil && pv.checked > 0 && pv.worst < 1e-5 {
				t.Errorf("%q: premise: the unrepaired rewrite %q should be wrong at the far samples", tc.src, plain)
			}
		}
	}
	// Multiplicative positions only: integer powers, quotients, a unary minus and a sum of such terms (each
	// addend gets its own eps) are carried; a carrier inside a sum, a function argument or a fractional
	// power of something else is not (f/f_rewritten is not locally constant there) and declines.
	for _, tc := range []struct {
		src string
		far []complex128
	}{
		{"(-3)*(2^x)^(1/2)*sin(x)", farTwo},
		{"sin(x)/(2^x)^(1/2)", farTwo},
		{"(2^x)^(1/2)*sin(x) + (3^x)^(1/3)*cos(x)", farTwo},
		{"(2^x)^(1/2)*x*cos(x) - (3^x)^(1/3)*sin(2*x)", farTwo},
	} {
		out, ok := routeRun23vv(t, tryIntegrateExpPolyTrig, tc.src)
		if !ok {
			t.Errorf("%q: a carrier in a multiplicative position (or a sum of such terms) must be handled", tc.src)
			continue
		}
		if v, err := verifyByComplexADAt(out, tc.src, "x", nil, tc.far); err != nil || v.checked < len(tc.far)-1 || v.worst > 1e-5 {
			t.Errorf("%q: answer %q is not an antiderivative where K(u*log b) != 0: %+v %v", tc.src, out, v, err)
		}
		if v, err := verifyByComplexADAt(out, tc.src, "x", nil, farThree); err != nil || v.worst > 1e-5 {
			t.Errorf("%q: answer %q is not an antiderivative at the far samples (3^x branch): %+v %v", tc.src, out, v, err)
		}
	}
	for _, src := range []string{
		"(2^x)^(1/2) + x",               // a carrier next to a non-carrier term: no trig factor, declines
		"(2^x)^(1/2) + (3^x)^(1/3)",     // two carriers, nothing to integrate by the ansatz
		"sin((2^x)^(1/2))",              // a carrier inside a function argument
		"((2^x)^(1/2)+1)*sin(x)",        // a carrier inside a sum under a product
		"((2^x)^(1/2)+x)*cos(x)",        // the sum has no eps
		"(((2^x)^(1/2))^(1/3))*sin(x)",  // a carrier under a fractional power
		"(2^x)^(1/2)*sin(x) + x*cos(x)", // one addend has no carrier and no exp factor
		"(sin(x)*(2^x)^(1/2)+1)^2",      // a carrier inside a sum inside a power
	} {
		if out, ok := routeRun23vv(t, tryIntegrateExpPolyTrig, src); ok {
			t.Errorf("%q: the route must decline (a carrier is not in a multiplicative position), got %q", src, out)
		}
	}
	// ... and no pipeline answer for them is refuted off the strip (the veto and the gate are the backstop).
	for _, src := range []string{"(2^x)^(1/2) + x", "(2^x)^(1/2) + (3^x)^(1/3)", "((2^x)^(1/2)+1)*sin(x)"} {
		o, err := IntegrateExpr(src, "x", nil)
		if err != nil || o == nil {
			continue
		}
		if o.Status == IntegrationStatusSuccess {
			if refuted, why := preExactIndependentRefutation(src, o.Formatted, "x", nil); refuted {
				t.Errorf("%q shipped a refuted Success %q: %s", src, o.Formatted, why)
			}
		}
	}
	// A symbolic outer exponent is not rewritten at all.
	if out, ok := routeRun23vv(t, tryIntegrateExpPolyTrig, "(2^x)^(q)*sin(x)"); ok {
		t.Errorf("a symbolic nested exponent must decline, got %q", out)
	}
	for _, src := range []string{"(2^x)^2*sin(x)", "(3^x)^(-1)*x*cos(x)"} {
		out, ok := routeRun23vv(t, tryIntegrateExpPolyTrig, src)
		if !ok {
			t.Errorf("%q: an integer nested power is exact and must be handled", src)
			continue
		}
		if good, why := pin23vvAnswerChecks(src, out, "x"); !good {
			t.Errorf("%q: answer %q is wrong: %s", src, out, why)
		}
	}
	if !hasFractionalNestedConstantPowerCarrier(mustParse23vv(t, "(2^x)^(1/2)"), "x") ||
		hasFractionalNestedConstantPowerCarrier(mustParse23vv(t, "(2^x)^2"), "x") {
		t.Errorf("hasFractionalNestedConstantPowerCarrier misclassifies")
	}
}

func mustParse23vv(t *testing.T, src string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%q: %v", src, errs)
	}
	return e
}

// The radical-free exact certificate: a clean record for a correct answer decided by the exact field
// comparison; none for a wrong answer, an out-of-shape pair, or a verdict that was not the exact
// comparison.
func TestPreExactTranscendentalFieldCertificate23vv(t *testing.T) {
	good := []struct{ expr, answer string }{
		{"sin(x)*log(cos(x))*cos(x)^3", "(-1)*(1/4*cos(x)^4*log(cos(x)) - 1/16*cos(x)^4)"},
		{"cos(x)/(1+sin(x))", "log(1+sin(x))"},
		{"1/(2+sin(x))", "2/sqrt(3)*arctan((2*tan(x/2)+1)/sqrt(3))"},
		{"1/(a+b*sin(x))", "2/sqrt(a^2 - b^2)*arctan((a*tan((1/2)*x) + b)/sqrt(a^2 - b^2))"},
		{"1/(a+cos(x)+b*sin(x))", "(-2)/sqrt(b^2 + 1 - a^2)*atanh(((a - 1)*tan((1/2)*x) + b)/sqrt(b^2 + 1 - a^2))"},
		{"exp(x)*sin(x)", "exp(x)*(sin(x)-cos(x))/2"},
	}
	for _, tc := range good {
		cert, ok := preExactTranscendentalFieldCertificate(tc.expr, tc.answer, "x")
		if !ok || cert == nil || !cert.Valid || cert.IsSkipped() ||
			strings.Contains(cert.Details, "skipped:") || strings.Contains(cert.Details, "refuted:") ||
			!strings.Contains(cert.Details, "verified exactly") {
			t.Errorf("%s -> %s: want a clean exact record, got ok=%v %+v", tc.expr, tc.answer, ok, cert)
		}
	}
	bad := []struct{ why, expr, answer string }{
		{"wrong log argument", "cos(x)/(1+sin(x))", "log(2+sin(x))"},
		{"wrong constant", "cos(x)/(1+sin(x))", "2*log(1+sin(x))"},
		{"wrong parametric shift", "1/(a+b*sin(x))", "2/sqrt(a^2 - b^2)*arctan((a*tan((1/2)*x) + 2*b)/sqrt(a^2 - b^2))"},
		{"radical of an x-dependent expression is the Kummer question", "x/sqrt(x^2+1)", "sqrt(x^2+1)"},
		{"asin adjoins sqrt(1-u^2)", "1/sqrt(1-x^2)", "asin(x)"},
		{"symbolic exponent", "d^x", "d^x/log(d)"},
		{"special function", "exp(-x^2)", "sqrt(pi)/2*erf(x)"},
		{"abs has real-variable semantics", "abs(x)", "x*abs(x)/2"},
		{"three parameters", "1/(a+b*sin(x)+c)", "x"},
	}
	for _, tc := range bad {
		if cert, ok := preExactTranscendentalFieldCertificate(tc.expr, tc.answer, "x"); ok {
			t.Errorf("%s: %s -> %s must not be certified: %+v", tc.why, tc.expr, tc.answer, cert)
		}
	}
	// Over-size: not attempted.
	var sb strings.Builder
	sb.WriteString("sin(x)")
	for i := 0; i < preExactTransCertMaxNodes; i++ {
		sb.WriteString("+sin(x)")
	}
	if _, ok := preExactTranscendentalFieldCertificate(sb.String(), "x", "x"); ok {
		t.Errorf("an over-size pair must not be attempted")
	}
}

// Only the exact field comparison counts; a numeric finite difference, a theorem-pattern verdict, a
// skip and a refutation do not.
func TestIsExactFieldVerification23vv(t *testing.T) {
	yes := []string{
		"✓ verified: D(integral) = integrand",
		"✓ verified by standalone differentiation and exact field comparison",
		"✓ verified by standalone AST differentiation and exact field comparison",
		"✓ verified by termwise standalone differentiation and exact field comparison",
	}
	no := []string{
		"✓ verified by real-axis numeric finite difference (dependent trig reduction not symbolically reducible)",
		"✓ verified by real-axis numeric finite difference (symbolic reduction incomplete: x)",
		"✓ verified by complex automatic differentiation at 12 samples",
		"✓ verified by theorem: chain rule",
		"skipped: verification requires dependent trig reduction",
		"",
	}
	for _, d := range yes {
		if !isExactFieldVerification(&VerificationResult{Valid: true, Details: d}) {
			t.Errorf("%q must count as the exact comparison", d)
		}
	}
	for _, d := range no {
		if isExactFieldVerification(&VerificationResult{Valid: true, Details: d}) {
			t.Errorf("%q must not count as the exact comparison", d)
		}
	}
	if isExactFieldVerification(&VerificationResult{Valid: false, Details: yes[0]}) ||
		isExactFieldVerification(&VerificationResult{Valid: true, Skipped: true, Details: yes[0]}) ||
		isExactFieldVerification(nil) {
		t.Errorf("an invalid, skipped or absent record is never exact")
	}
}

// A route that is not on the allowlist ships a transcendental candidate exactly when the exact field
// certificate decides it; the record is the certificate, never "theorem-certified".
func TestAcceptPreExactCandidate23vv_TranscendentalCertificate(t *testing.T) {
	const notAllowed = "chain-rule"
	if soundPreExactTheorems[notAllowed] {
		t.Fatalf("test premise: %s must not be allowlisted", notAllowed)
	}
	d := acceptPreExactCandidate(preExactAcceptance{
		Method: notAllowed, TheoremDetails: "t", Expr: "cos(x)/(1+sin(x))", Formatted: "log(1+sin(x))", Variable: "x",
	})
	if !d.Accepted || d.Verification == nil || !strings.Contains(d.Verification.Details, "verified exactly") ||
		strings.Contains(d.Verification.Details, "theorem-certified") {
		t.Fatalf("the exact certificate must accept it with a certificate record, got %+v", d)
	}
	d = acceptPreExactCandidate(preExactAcceptance{
		Method: notAllowed, TheoremDetails: "t", Expr: "cos(x)/(1+sin(x))", Formatted: "log(2+sin(x))", Variable: "x",
	})
	if d.Accepted {
		t.Fatalf("a wrong transcendental answer must be declined: %+v", d)
	}
}

// An inner integration whose own verification was skipped is still evidence when the exact
// certificate decides the pair (image, inner answer); a wrong or unparseable inner answer, and an
// outcome that is not a Success, are not.
func TestInnerOutcomeEvidenceForExactCertificate23vv(t *testing.T) {
	skipped := &IntegrationCertificate{Verified: true, Verification: &VerificationResult{Valid: true, Skipped: true, Details: "skipped: advisory"}}
	mk := func(status IntegrationStatus, formatted string, c *IntegrationCertificate) *IntegrationOutcome {
		return &IntegrationOutcome{Status: status, Formatted: formatted, Certificate: c}
	}
	if ok, _ := innerOutcomeEvidence(mk(IntegrationStatusSuccess, "atan(t)", skipped)); ok {
		t.Fatalf("test premise: a skipped inner record is not evidence by itself")
	}
	if ok, why := innerOutcomeEvidenceFor("1/(t^2+1)", "t", mk(IntegrationStatusSuccess, "atan(t)", skipped)); !ok {
		t.Errorf("an exactly certified inner answer is evidence: %s", why)
	}
	if ok, _ := innerOutcomeEvidenceFor("1/(t^2+1)", "t", mk(IntegrationStatusSuccess, "atan(2*t)", skipped)); ok {
		t.Errorf("a wrong inner answer is not evidence")
	}
	if ok, _ := innerOutcomeEvidenceFor("1/(t^2+1)", "t", mk(IntegrationStatusUnsupported, "atan(t)", skipped)); ok {
		t.Errorf("an inner outcome that is not a Success is not evidence")
	}
	if ok, _ := innerOutcomeEvidenceFor("1/(t^2+1)", "t", mk(IntegrationStatusSuccess, "Non-elementary integral", skipped)); ok {
		t.Errorf("the no-answer sentinel is not evidence")
	}
	// A radical image goes through the radical certificate.
	if ok, why := innerOutcomeEvidenceFor("1/sqrt(1-t^2)", "t", mk(IntegrationStatusSuccess, "arcsin(t)", skipped)); !ok {
		t.Errorf("a radical image certified by the radical certificate is evidence: %s", why)
	}
}

// affineCoeffStringsFromExpr promises coefficients free of the variable. The builder reads a call it
// has no extension for (tanh(x), cosh(x), ...) as an opaque constant, so the contract is checked on the
// returned text.
func TestAffineCoeffStringsAreFreeOfTheVariable23vv(t *testing.T) {
	for _, src := range []string{"x*tanh(x)", "x*cosh(x)", "x*sech(x)", "tanh(x)+x", "x*coth(2*x)+1", "(x+1)*csch(x)"} {
		e := mustParse23vv(t, src)
		if p0, p1, ok := affineCoeffStringsFromExpr(e, "x"); ok {
			t.Errorf("%q: coefficients (%q, %q) depend on x and must be refused", src, p0, p1)
		}
	}
	for _, tc := range []struct{ src, p0, p1 string }{
		{"a*x+b", "b", "a"},
		{"3*x-2", "-2", "3"},
		{"x*cosh(a)+1", "1", "cosh(a)"},
	} {
		e := mustParse23vv(t, tc.src)
		p0, p1, ok := affineCoeffStringsFromExpr(e, "x")
		if !ok || p0 != tc.p0 || p1 != tc.p1 {
			t.Errorf("%q: got (%q, %q, %v), want (%q, %q, true)", tc.src, p0, p1, ok, tc.p0, tc.p1)
		}
	}
}

// The radical certificate in gate mode: exp carriers in the radicands (Kummer theory over
// Q(params)(x, exp generators)), perfect-square constant radicals, and radicals proportional by a
// positive rational square (the sqrt(1-u^2/4) of D arcsin(u/2) next to sqrt(4-u^2)).
func TestPreExactExactFieldCertificate23vv_ExpCarrierAndScaledRadicals(t *testing.T) {
	certified := []struct{ expr, answer, v string }{
		{"exp(t)*sqrt(4-exp(2*t))", "(1/2)*exp(t)*sqrt(4 + (-1)*exp(t)^2) + 2*arcsin(exp(t)/sqrt(4))", "t"},
		{"sqrt(-4+exp(2*t))", "sqrt(exp(2*t) - 4) - 2*arctan(1/2*sqrt(exp(2*t) - 4))", "t"},
		{"exp(2*t)*sqrt(4-exp(4*t))", "(1/2)*((1/2)*exp(2*t)*sqrt(4 + (-1)*exp(2*t)^2) + 2*arcsin(exp(2*t)/sqrt(4)))", "t"},
		{"sqrt(4-u^2)", "(1/2)*u*sqrt(4-u^2)+2*arcsin(u/2)", "u"},
		{"sqrt(4-u^2)", "(1/2)*u*sqrt(4-u^2)+2*arcsin(u/sqrt(4))", "u"},
		{"sqrt(9-u^2)", "(1/2)*u*sqrt(9-u^2)+(9/2)*arcsin(u/3)", "u"},
		{"u*sqrt(4-u^2)/u", "(1/2)*u*sqrt(4 + (-1)*u^2) + 2*arcsin(u/sqrt(4))", "u"},
	}
	for _, tc := range certified {
		cert, ok := preExactExactFieldCertificate(tc.expr, tc.answer, tc.v)
		if !ok || cert == nil || !cert.Valid || cert.IsSkipped() || !strings.Contains(cert.Details, "verified exactly") {
			t.Errorf("%s -> %s: want an exact certificate, got ok=%v %+v", tc.expr, tc.answer, ok, cert)
		}
	}
	refused := []struct{ why, expr, answer, v string }{
		{"wrong coefficient", "sqrt(4-u^2)", "(1/2)*u*sqrt(4-u^2)+3*arcsin(u/2)", "u"},
		{"wrong scale inside arcsin", "sqrt(4-u^2)", "(1/2)*u*sqrt(4-u^2)+2*arcsin(u/3)", "u"},
		{"wrong coefficient, exp carrier", "sqrt(-4+exp(2*t))", "sqrt(exp(2*t) - 4) - 3*arctan(1/2*sqrt(exp(2*t) - 4))", "t"},
		{"wrong coefficient, exp carrier and arcsin", "exp(t)*sqrt(4-exp(2*t))", "(1/2)*exp(t)*sqrt(4 + (-1)*exp(t)^2) + 3*arcsin(exp(t)/sqrt(4))", "t"},
		// A merged radical is the branch-blind step: sqrt(A)*sqrt(B) and sqrt(A*B) differ by a sign
		// on part of the plane (Corless-Jeffrey), and the tower is Kummer-dependent.
		{"merged radicals over an exp carrier", "sqrt(1+exp(t))*sqrt(2+exp(t))", "sqrt((1+exp(t))*(2+exp(t)))", "t"},
		{"merged radicals over x", "sqrt(x)*sqrt(x+1)+sqrt(x^2+x)", "x*sqrt(x^2+x)", "x"},
		// sqrt(-P) = +-i*sqrt(P) depends on the sign of Im P: a NEGATIVE proportionality is never
		// substituted away.
		{"negative proportionality", "sqrt(4-u^2)+sqrt(u^2-4)", "u*sqrt(4-u^2)+u*sqrt(u^2-4)", "u"},
		// Out of the exp shape: a nonaffine exp argument, and two parameters next to an exp carrier.
		{"non-affine exp argument", "exp(t^2)*sqrt(4-exp(2*t^2))", "x", "t"},
		{"two parameters with an exp carrier", "exp(t)*sqrt(a-b*exp(2*t))", "x", "t"},
	}
	for _, tc := range refused {
		if cert, ok := preExactExactFieldCertificate(tc.expr, tc.answer, tc.v); ok {
			t.Errorf("%s: %s -> %s must not be certified: %+v", tc.why, tc.expr, tc.answer, cert)
		}
	}
	// The narrower contract of every other caller is unchanged: an exp generator in a radicand, and a
	// proportional radical, are still refused there.
	if radicalTransportCertifiesExactly("sqrt(exp(2*t) - 4) - 2*arctan(1/2*sqrt(exp(2*t) - 4))", "sqrt(-4+exp(2*t))", "t") {
		t.Errorf("radicalTransportCertifiesExactly must keep refusing an exp generator in a radicand")
	}
	if radicalTransportCertifiesExactly("(1/2)*u*sqrt(4-u^2)+2*arcsin(u/2)", "sqrt(4-u^2)", "u") {
		t.Errorf("radicalTransportCertifiesExactly must keep refusing a proportional radical")
	}
}

func TestSimplifyPerfectSquareConstantRadicals23vv(t *testing.T) {
	for _, tc := range []struct {
		in, want string
		changed  bool
	}{
		{"arcsin(u/sqrt(4))", "arcsin(u/2)", true},
		{"sqrt(9/4)*x", "3/2*x", true},
		{"(25/9)^(1/2)+x", "5/3 + x", true},
		{"sqrt(2)*x", "sqrt(2)*x", false},   // not a perfect square
		{"sqrt(-4)*x", "sqrt(-4)*x", false}, // negative: the imaginary unit, never rewritten
		{"sqrt(x)+sqrt(a)", "sqrt(x)+sqrt(a)", false},
		{"sqrt(8/9)", "sqrt(8/9)", false}, // numerator not a square
	} {
		e := mustParse23vv(t, tc.in)
		before := formatExpr(e)
		got, changed := simplifyPerfectSquareConstantRadicals(e)
		if changed != tc.changed {
			t.Errorf("%s: changed=%v, want %v", tc.in, changed, tc.changed)
			continue
		}
		if formatExpr(e) != before {
			t.Errorf("%s: the input tree was mutated", tc.in)
		}
		// Compare through a parse round trip: a rational literal prints as (3/2) but parses as 3/2.
		if want, have := formatExpr(mustParse23vv(t, tc.want)), formatExpr(mustParse23vv(t, formatExpr(got))); have != want {
			t.Errorf("%s: got %s, want %s", tc.in, have, want)
		}
	}
}

// Ferratica-cllv: the field build behind VerifyByDifferentiation's exact verdict reads a
// hyperbolic call as an opaque CONSTANT, so it "verified exactly" x*f(x) as the antiderivative of f(x)
// (and x*f(x)^2 of f(x)^2) for every hyperbolic f. No exact certificate this gate issues may accept a
// hyperbolic call until the builder adjoins hyperbolics as genuine exp extensions.
func TestTranscendentalCertificateRefusesHyperbolics23vv(t *testing.T) {
	type pair struct{ expr, answer string }
	var wrong []pair
	for _, f := range []string{"sinh", "cosh", "tanh", "coth", "sech", "csch"} {
		wrong = append(wrong,
			pair{f + "(x)", "x*" + f + "(x)"},
			pair{f + "(x)^2", "x*" + f + "(x)^2"},
		)
	}
	wrong = append(wrong,
		pair{"x*coth(x)^2", "(1/2)*x^2*coth(x)^2"},
		pair{"csch(x)^2", "x*csch(x)^2"},
		pair{"tanh(x)", "x*tanh(x)"},
		pair{"(x/2+3)*coth(1-x)^2", "((1/4)*x^2+3*x)*coth(1-x)^2"}, // W13
	)
	// The same pairs for the genuine extensions stay refused (they are wrong), which is why the
	// hyperbolic exclusion is the only thing that changed.
	for _, f := range []string{"sin", "cos", "tan", "cot", "sec", "csc", "exp", "log", "arctan", "arctanh"} {
		wrong = append(wrong, pair{f + "(x)", "x*" + f + "(x)"}, pair{f + "(x)^2", "x*" + f + "(x)^2"})
	}
	skipped := &IntegrationOutcome{Status: IntegrationStatusSuccess,
		Certificate: &IntegrationCertificate{Verified: true, Verification: &VerificationResult{Valid: true, Skipped: true, Details: "skipped: advisory"}}}
	for _, p := range wrong {
		if cert, ok := preExactTranscendentalFieldCertificate(p.expr, p.answer, "x"); ok {
			t.Errorf("transcendental certificate must refuse %s <- %s: %+v", p.expr, p.answer, cert)
		}
		if cert, ok := preExactExactFieldCertificate(p.expr, p.answer, "x"); ok {
			t.Errorf("radical certificate must refuse %s <- %s: %+v", p.expr, p.answer, cert)
		}
		if d := acceptPreExactCandidate(preExactAcceptance{Method: "chain-rule", TheoremDetails: "t", Expr: p.expr, Formatted: p.answer, Variable: "x"}); d.Accepted {
			t.Errorf("the gate must decline %s <- %s: %s", p.expr, p.answer, d.Reason)
		}
		o := *skipped
		o.Formatted = p.answer
		if ok, _ := innerOutcomeEvidenceFor(p.expr, "x", &o); ok {
			t.Errorf("innerOutcomeEvidenceFor must not rescue %s <- %s with a certificate", p.expr, p.answer)
		}
	}
	// CORRECT hyperbolic pairs: the certificates now refuse them too (conservative: a refusal is
	// "not decided", never a verdict), and the independent refuter does not refute them.
	for _, p := range []pair{
		{"x*sinh(x)", "x*cosh(x)-sinh(x)"},
		{"coth(x)", "log(sinh(x))"},
		{"x*sech(x)^2", "x*tanh(x)-log(cosh(x))"},
	} {
		if _, ok := preExactTranscendentalFieldCertificate(p.expr, p.answer, "x"); ok {
			t.Errorf("transcendental certificate must refuse (hyperbolic, cllv) the correct pair %s <- %s", p.expr, p.answer)
		}
		if _, ok := preExactExactFieldCertificate(p.expr, p.answer, "x"); ok {
			t.Errorf("radical certificate must refuse (hyperbolic, cllv) the correct pair %s <- %s", p.expr, p.answer)
		}
		// cdEval has no coth/sech/csch, so only the pair it can evaluate is confirmed by complex AD; the
		// others are merely not refuted (unevaluable samples are inconclusive, never a refutation).
		if !strings.Contains(p.expr, "coth") && !strings.Contains(p.expr, "sech") && !strings.Contains(p.expr, "csch") {
			if good, why := pin23vvAnswerChecks(p.expr, p.answer, "x"); !good {
				t.Errorf("control: %s <- %s should check out by complex AD: %s", p.expr, p.answer, why)
			}
		}
		if refuted, why := preExactIndependentRefutation(p.expr, p.answer, "x", nil); refuted {
			t.Errorf("control: %s <- %s refuted: %s", p.expr, p.answer, why)
		}
	}
}

// The pending-review list (CLAUDE.md section 7 override, Ferratica-4wco): an unreviewed route
// ships its legacy theorem text for an INCONCLUSIVE verdict only, and only after every refutation.
func TestPendingReviewPreExactRoutes23vv(t *testing.T) {
	want := []string{
		"two-affine-power-mobius-rationalization", "rational-sqrt-quadratic-euler",
		"bounded-rational-sqrt-quadratic-decomposition", "exp-quadratic-radical-substitution",
		"chebyshev-differential-binomial", "reciprocal-shifted-nested-radical-pole-reduction",
		"pure-trig-weierstrass-direct", "power-pullback-substitution", "affine-monomial-power-pullback",
		"linear-radical-rationalization", "shifted-linear-power-radical",
		// Added with TestLogInverseTrigPullbackFamilies (see pullback_ibp_gate_23vv_test.go): the
		// two routes the acceptance gate declined for want of a verification record.
		"primitive-log-algebraic-pullback", "inverse-trig-times-rational-by-parts",
	}
	if len(pendingReviewPreExactRoutes) != len(want) {
		t.Errorf("pending list has %d entries, want %d", len(pendingReviewPreExactRoutes), len(want))
	}
	for _, m := range want {
		if pendingReviewPreExactRoutes[m] != "Ferratica-4wco" {
			t.Errorf("%s must map to Ferratica-4wco, got %q", m, pendingReviewPreExactRoutes[m])
		}
		if soundPreExactTheorems[m] {
			t.Errorf("%s is both reviewed and pending review", m)
		}
	}
	if pendingReviewInnerEvidenceRoutes["radical-rational-subfield-descent"] != "Ferratica-4wco" {
		t.Errorf("the inner-evidence relaxation must name radical-rational-subfield-descent")
	}

	const pending = "rational-sqrt-quadratic-euler"
	const theorem = "legacy statement"
	// cbrt is outside both exact certificates, so these rows reach the allowlist / pending step.
	const expr, good, bad = "cbrt(x)", "3/4*x*cbrt(x)", "3/2*x*cbrt(x)"
	skipped := &VerificationResult{Valid: true, Skipped: true, Details: "skipped: unsupported verification syntax"}
	rejected := &VerificationResult{Details: "rejected by real-axis numeric finite difference: D(integral) does not match the integrand"}
	verified := &VerificationResult{Valid: true, Details: "✓ verified: D(integral) = integrand"}

	d := acceptPreExactCandidate(preExactAcceptance{Method: pending, TheoremDetails: theorem, Expr: expr, Formatted: good, Variable: "x", Ver: skipped})
	if !d.Accepted || d.Verification == nil || !d.Verification.Valid || d.Verification.IsSkipped() {
		t.Fatalf("an inconclusive candidate of a pending-review route must ship: %+v", d)
	}
	det := d.Verification.Details
	if !strings.HasPrefix(det, "legacy theorem text accepted pending review (Ferratica-4wco): "+theorem+"; independent verification inconclusive: ") ||
		strings.Contains(det, "skipped:") || strings.HasPrefix(det, "refuted:") {
		t.Errorf("record shape: %q", det)
	}
	// Every refutation still declines.
	if d := acceptPreExactCandidate(preExactAcceptance{Method: pending, TheoremDetails: theorem, Expr: expr, Formatted: good, Variable: "x", Ver: rejected}); d.Accepted {
		t.Errorf("the route's own refutation must decline: %+v", d)
	}
	if d := acceptPreExactCandidate(preExactAcceptance{Method: pending, TheoremDetails: theorem, Expr: expr, Formatted: good, Variable: "x", DeclineHard: true}); d.Accepted {
		t.Errorf("declineHard must decline: %+v", d)
	}
	if d := acceptPreExactCandidate(preExactAcceptance{Method: pending, TheoremDetails: theorem, Expr: expr, Formatted: bad, Variable: "x", Ver: skipped}); d.Accepted || !d.Refuted {
		t.Errorf("the independent refuter must decline a wrong answer: %+v", d)
	}
	work := newIntegrationRouteWork()
	work.recordRefutation(expr, good, "refuted earlier on this request")
	if d := acceptPreExactCandidate(preExactAcceptance{Work: work, Method: pending, TheoremDetails: theorem, Expr: expr, Formatted: good, Variable: "x", Ver: skipped}); d.Accepted {
		t.Errorf("a refutation recorded for the pair must decline: %+v", d)
	}
	// Not a blanket accept: no theorem text, or a method outside both lists, still declines.
	if d := acceptPreExactCandidate(preExactAcceptance{Method: pending, Expr: expr, Formatted: good, Variable: "x", Ver: skipped}); d.Accepted {
		t.Errorf("a pending route with no theorem text must decline: %+v", d)
	}
	// PENDING REVIEW IS THE DEFAULT: a route on neither list ships the same legacy record (given theorem
	// text) -- the documentation map changes nothing.
	if d := acceptPreExactCandidate(preExactAcceptance{Method: "chain-rule", TheoremDetails: theorem, Expr: expr, Formatted: good, Variable: "x", Ver: skipped}); !d.Accepted ||
		d.Verification == nil || !strings.HasPrefix(d.Verification.Details, "legacy theorem text accepted pending review (Ferratica-4wco): "+theorem) {
		t.Errorf("a route on neither list ships as legacy pending review by default: %+v", d)
	}
	if d := acceptPreExactCandidate(preExactAcceptance{Method: "chain-rule", Expr: expr, Formatted: good, Variable: "x", Ver: skipped}); d.Accepted {
		t.Errorf("a route on neither list with no theorem text and a skipped check must decline: %+v", d)
	}
	// A genuine verification is kept unchanged, never replaced by the legacy record.
	if d := acceptPreExactCandidate(preExactAcceptance{Method: pending, TheoremDetails: theorem, Expr: expr, Formatted: good, Variable: "x", Ver: verified}); !d.Accepted || d.Verification != verified {
		t.Errorf("a verified candidate keeps its own record: %+v", d)
	}
}
