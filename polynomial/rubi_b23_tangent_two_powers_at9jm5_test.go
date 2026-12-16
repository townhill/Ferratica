package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-at9jm.5: RUBI 4.3.4 line 163, (a+b*tan(e+f*x))^m*(c+d*tan(e+f*x))^n*(A+B*tan(e+f*x)+C*tan(e+f*x)^2),
// ran past 120 s on main b6b24983c with no answer. The partial-fraction builder (integrate_trig_tangent_two_powers.go)
// and the gated pre-core run of the special-image route (integrate_trig_tangent_two_powers_precore.go) answer it.

// TestRubiB23TangentTwoPowersAt9jm5Row runs the row through the public string API and certifies the answer against
// RUBI's with RubiResultEquivalent, as the RUBI harness does.
func TestRubiB23TangentTwoPowersAt9jm5Row(t *testing.T) {
	integrand := "(a+b*tan(e+f*x))^m*(c+d*tan(e+f*x))^n*(A+B*tan(e+f*x)+C*tan(e+f*x)^2)"
	expected := "-1/2*(B+i*(A-C))*AppellF1(1+m,-n,1,2+m,-d*(a+b*tan(e+f*x))/(b*c-a*d),(a+b*tan(e+f*x))/(a-i*b))*(a+b*tan(e+f*x))^(1+m)*(c+d*tan(e+f*x))^n/((a-i*b)*f*(1+m)*(b*(c+d*tan(e+f*x))/(b*c-a*d))^n)-1/2*(A+i*B-C)*AppellF1(1+m,-n,1,2+m,-d*(a+b*tan(e+f*x))/(b*c-a*d),(a+b*tan(e+f*x))/(a+i*b))*(a+b*tan(e+f*x))^(1+m)*(c+d*tan(e+f*x))^n/((i*a-b)*f*(1+m)*(b*(c+d*tan(e+f*x))/(b*c-a*d))^n)+C*hypergeometric([1+m,-n],[2+m],-d*(a+b*tan(e+f*x))/(b*c-a*d))*(a+b*tan(e+f*x))^(1+m)*(c+d*tan(e+f*x))^n/(b*f*(1+m)*(b*(c+d*tan(e+f*x))/(b*c-a*d))^n)"
	params := []string{"A", "B", "C", "a", "b", "c", "d", "e", "f", "m", "n"}
	result, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("IntegrateStringWithParams: %v", err)
	}
	if !strings.Contains(result, "AppellF1") || !strings.Contains(result, "Hypergeometric2F1") {
		t.Fatalf("expected an Appell F1 + 2F1 answer, got %s", result)
	}
	if !RubiResultEquivalent(integrand, "x", result, expected) {
		t.Fatalf("answer not equivalent to RUBI's:\n got  %s\n want %s", result, expected)
	}
}

// ttpPreCoreAnswer calls the gated pre-core route directly (the pipeline's pre-exact walk is not needed to test the
// route) and certifies the answer by complex AD, refuting its 11/10 tamper.
func ttpPreCoreAnswer(t *testing.T, integrand string, params []string) string {
	t.Helper()
	out, ok := trigTangentSpecialImagePreCoreOutcome(integrand, "x", &IntegrateOptions{Params: params, AllowHeuristics: true, Verify: true}, nil)
	if !ok || out == nil || out.Status != IntegrationStatusSuccess {
		t.Fatalf("%q: the gated pre-core route declined", integrand)
	}
	if !strings.Contains(out.Formatted, "AppellF1") && !strings.Contains(out.Formatted, "Hypergeometric2F1") {
		t.Fatalf("%q: answer has no special function: %s", integrand, out.Formatted)
	}
	ttsiCertifyAndTamper(t, integrand, out.Formatted)
	return out.Formatted
}

// ttpBuilderRouteAnswer runs the special-image route with the partial-fraction builder as its only candidate
// (charts, kappa factors, back-substitution and every check against the original integrand as in the route), and
// certifies the answer by complex AD, refuting its 11/10 tamper.
func ttpBuilderRouteAnswer(t *testing.T, integrand string, params []string) string {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	answer, ver, ok := ttsiRunWith(parsed, integrand, "x", params, "", ttpOnlyCandidates)
	if !ok || ver == nil || !ver.Certifies() {
		t.Fatalf("%q: the partial-fraction builder gave no certified answer", integrand)
	}
	ttsiCertifyAndTamper(t, integrand, answer)
	return answer
}

// ttpVariationParams are the parameters of the variations (the parameter e spelled g, which the verifier would
// otherwise read as Euler's number).
var ttpVariationParams = []string{"A", "B", "C", "a", "b", "c", "d", "g", "f", "h", "k", "m", "n"}

// TestTrigTangentTwoPowersVariations: the family the rule covers, through the builder alone.
func TestTrigTangentTwoPowersVariations(t *testing.T) {
	for _, integrand := range []string{
		// the row itself
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)",
		// a linear numerator (C = 0), no B, and a constant numerator
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*(A+B*tan(g+f*x))",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*(A+C*tan(g+f*x)^2)",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n",
		// a numeric exponent beside the symbolic one, either way round
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^(1/2)*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)",
		"(a+b*tan(g+f*x))^(2/3)*(c+d*tan(g+f*x))^n*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)",
		// cot in place of tan (the cot chart, D(cot) = -(1+cot^2))
		"(a+b*cot(g+f*x))^m*(c+d*cot(g+f*x))^n*(A+B*cot(g+f*x)+C*cot(g+f*x)^2)",
		"(a+b*cot(g+f*x))^m*(c+d*cot(g+f*x))^n*(A+B*cot(g+f*x))",
		// a sign flip and a numeric argument
		"(a-b*tan(2*x))^m*(c-d*tan(2*x))^n*(A-B*tan(2*x)+C*tan(2*x)^2)",
		// a base proportional to 1+i*u (one pole folds into the power: RUBI 4.3.2 line 1172)
		"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^n",
		// a third linear factor as a simple pole and as a double pole, beside the quadratic numerator too
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n/(h+k*tan(g+f*x))",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n/(h+k*tan(g+f*x))^2",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)/(h+k*tan(g+f*x))",
		// a numerator of higher degree than the denominator (a polynomial part with two 2F1 terms)
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*tan(g+f*x)^3",
	} {
		ttpBuilderRouteAnswer(t, integrand, ttpVariationParams)
	}
}

// TestTrigTangentTwoPowersPreCoreClaims: the integrands the gated pre-core route takes (two powers, the certificate,
// and no batch-23 builder answers the image).
func TestTrigTangentTwoPowersPreCoreClaims(t *testing.T) {
	for _, integrand := range []string{
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*(A+C*tan(g+f*x)^2)",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^(1/2)*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)",
		"(a+b*tan(g+f*x))^(2/3)*(c+d*tan(g+f*x))^n*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)",
		"(a+b*cot(g+f*x))^m*(c+d*cot(g+f*x))^n*(A+B*cot(g+f*x)+C*cot(g+f*x)^2)",
		"(a-b*tan(2*x))^m*(c-d*tan(2*x))^n*(A-B*tan(2*x)+C*tan(2*x)^2)",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n/(h+k*tan(g+f*x))",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n/(h+k*tan(g+f*x))^2",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*tan(g+f*x)^3",
	} {
		ttpPreCoreAnswer(t, integrand, ttpVariationParams)
	}
}

// TestTrigTangentTwoPowersPreCoreDeclines: integrands outside the gate. The first two HAVE elementary antiderivatives,
// which the certificate must never deny; the others are not provably non-elementary by this certificate, or are not
// the shape.
func TestTrigTangentTwoPowersPreCoreDeclines(t *testing.T) {
	all := []string{"A", "B", "C", "a", "b", "c", "d", "g", "f", "m", "n"}
	for _, integrand := range []string{
		// d/dx (a+b*tan)^(m+1) = (m+1)*b*f*(a+b*tan)^m*(1+tan^2): R has no pole
		"(a+b*tan(g+f*x))^m*(1+tan(g+f*x)^2)",
		// d/dx [(a+b*tan)^m/(tan - c)]: only a double pole at u = c
		"(a+b*tan(g+f*x))^(m-1)*(m*b*(tan(g+f*x)-c)-(a+b*tan(g+f*x)))*(1+tan(g+f*x)^2)/(tan(g+f*x)-c)^2",
		// both poles u = +-i lie at the roots of the powers: no simple pole where t'/t is regular
		"(a+i*a*tan(g+f*x))^m*(c-i*c*tan(g+f*x))^n",
		// only rational exponents: t is algebraic, not a hyperexponential monomial
		"(a+b*tan(g+f*x))^(1/2)*(c+d*tan(g+f*x))^(1/3)",
		// two powers with one root
		"(b*tan(g+f*x))^m*(d*tan(g+f*x))^n",
		// one power: older routes answer these after the core, so the pre-core run defers (THE GATE)
		"(a+b*tan(g+f*x))^m*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)",
		"(a+b*tan(g+f*x))^m/(c+d*tan(g+f*x))^2",
		// two powers whose image a batch-23 builder answers: the routes after the core own them (THE RUN)
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n",
		"(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n*(A+B*tan(g+f*x))",
		"(a+b*cot(g+f*x))^m*(c+d*cot(g+f*x))^n*(A+B*cot(g+f*x))",
		"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^n",
		// a call outside the shape
		"(a+b*tan(g+f*x))^m*sin(g+f*x)",
	} {
		if out, ok := trigTangentSpecialImagePreCoreOutcome(integrand, "x", &IntegrateOptions{Params: all, AllowHeuristics: true, Verify: true}, nil); ok {
			t.Fatalf("%q: the gated pre-core route answered %s", integrand, out.Formatted)
		}
	}
	// A nested request never runs the route.
	if _, ok := trigTangentSpecialImagePreCoreOutcome("(a+b*tan(g+f*x))^m*(c+d*tan(g+f*x))^n", "x",
		&IntegrateOptions{Params: all, AllowHeuristics: true, nestedWork: true}, nil); ok {
		t.Fatalf("the route ran in a nested request")
	}
}

// TestTrigTangentTwoPowersPostFailureOnePower: one power is not run before the core, but the builder is the last
// candidate of the post-failure special-image route, which answers these when the older builders do not (RUBI 4.3.4
// line 169 and 4.3.2 line 1310 shapes).
func TestTrigTangentTwoPowersPostFailureOnePower(t *testing.T) {
	all := []string{"A", "B", "C", "a", "b", "c", "d", "g", "f", "m"}
	for _, integrand := range []string{
		"(a+b*tan(g+f*x))^m*(A+B*tan(g+f*x)+C*tan(g+f*x)^2)/(c+d*tan(g+f*x))^2",
		"(a+b*tan(g+f*x))^m/(c+d*tan(g+f*x))^3",
	} {
		out, ok := trigTangentSpecialImageFallbackOutcome(integrand, "x", nil, &IntegrateOptions{Params: all, AllowHeuristics: true, Verify: true}, nil)
		if !ok || out == nil || out.Status != IntegrationStatusSuccess {
			t.Fatalf("%q: the post-failure special-image route declined", integrand)
		}
		ttsiCertifyAndTamper(t, integrand, out.Formatted)
	}
}

// TestTrigTangentTwoPowersBuilderImages: the partial-fraction builder on images in u, each answer certified by complex
// AD against the image and its tamper refuted; and the certificate's verdict on each image.
func TestTrigTangentTwoPowersBuilderImages(t *testing.T) {
	params := []string{"A", "B", "C", "a", "b", "c", "d", "f", "h", "k", "m", "n"}
	for _, tc := range []struct {
		image string
		cert  bool
	}{
		{"((a + b*u)^m*(c + d*u)^n*(A + B*u + C*u^2))/(f*(1 + u^2))", true},
		{"-((a + b*u)^m*(c + d*u)^n*(A + B*u))/(f*(1 + u^2))", true},
		{"((a + i*a*u)^m*(c + d*u)^n)/(f*(1 + u^2))", true},
		{"((a + b*u)^m*(A + B*u + C*u^2))/(f*(1 + u^2)*(c + d*u)^2)", true},
		{"(a + b*u)^m*(c + d*u)^n/((h + k*u)^2*(1 + u^2))", true},
		{"(a + b*u)^m*(c + d*u)^n*u^4/(1 + u^2)", true},
		{"(a + b*u)^(1/2)*(c + d*u)^(1/3)/(1 + u^2)", false},
		{"(a + b*u)^m*(c + d*u)^n", false},
		{"(a + b*u)^(m - 1)*(m*b*(u - c) - (a + b*u))/(u - c)^2", false},
	} {
		parsed, errs := parser.Parse(tc.image)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", tc.image, errs)
		}
		r, ok := ttpReadImage(parsed, "u", params)
		if !ok {
			t.Fatalf("%q: the reader declined", tc.image)
		}
		if got := r.nonElementary(); got != tc.cert {
			t.Fatalf("%q: certificate %v, want %v", tc.image, got, tc.cert)
		}
		H, ok := r.antiderivative()
		if !ok {
			t.Fatalf("%q: the builder declined", tc.image)
		}
		answer := formatExpr(H)
		if ver := verifyHypergeometricAnswerByComplexAD(tc.image, answer, "u"); !ver.Certifies() {
			t.Fatalf("%q: not certified: %s (%s)", tc.image, answer, ver.Details)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(tc.image, "(11/10)*("+answer+")", "u"); !ver.Refuted() {
			t.Fatalf("%q: the tampered answer was not refuted (%s)", tc.image, ver.Details)
		}
	}
	// Shapes the reader declines: two powers with one root, three powers, a non-linear power base.
	for _, image := range []string{
		"(b*u)^m*(d*u)^n/(1 + u^2)",
		"(a + b*u)^m*(c + d*u)^n*(h + k*u)^m/(1 + u^2)",
		"(a + b*u^2)^m/(1 + u^2)",
	} {
		parsed, _ := parser.Parse(image)
		if _, ok := ttpReadImage(parsed, "u", params); ok {
			t.Fatalf("%q: the reader accepted it", image)
		}
	}
}
