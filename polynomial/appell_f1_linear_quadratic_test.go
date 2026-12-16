package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Tests of the linear-times-quadratic Appell F1 route (integrate_appell_linear_quadratic.go):
// C*(d+e*x)^m*(a+b*x+c*x^2)^p by the shift u = d+e*x, the root split of the quadratic and, for a
// nonpositive integer m, the inversion v = 1/u (RUBI 1.2.1.2 rows 738/739, 2485-2492, 2566-2574).

// lqRubi are RUBI's own answers for rows of the d+e*x / quadratic family, copied from
// test_suites/rubi_generated/rubi_1_algebraic_functions_1_2_trinomial_products_1_2_1_quadratic_1_2_1_2_d_e_x_m_a_b_x_c_x_2_p_test.go
// (line numbers are RUBI's source lines). RubiResultEquivalent must accept our answer against each:
// it certifies AppellF1 answers by complex AD, so this checks the same family RUBI answers in.
var lqRubi = []struct {
	line      int
	integrand string
	rubi      string
	form      string // the form that must build it: u-form or v-form
}{
	{738, "(a+c*x^2)^p/(d+e*x)^(2*p)",
		"(d+e*x)^(1-2*p)*(a+c*x^2)^p*AppellF1(1-2*p,-p,-p,2-2*p,(d+e*x)/(d-e*sqrt(-a)/sqrt(c)),(d+e*x)/(d+e*sqrt(-a)/sqrt(c)))/(e*(1-2*p)*(1+(-d-e*x)/(d-e*sqrt(-a)/sqrt(c)))^p*(1+(-d-e*x)/(d+e*sqrt(-a)/sqrt(c)))^p)",
		"u-form"},
	{739, "(d+e*x)^(-1-2*p)*(a+c*x^2)^p",
		"-1/2*(a+c*x^2)^p*AppellF1(-2*p,-p,-p,1-2*p,(d+e*x)/(d-e*sqrt(-a)/sqrt(c)),(d+e*x)/(d+e*sqrt(-a)/sqrt(c)))/(e*p*(d+e*x)^(2*p)*(1+(-d-e*x)/(d-e*sqrt(-a)/sqrt(c)))^p*(1+(-d-e*x)/(d+e*sqrt(-a)/sqrt(c)))^p)",
		"u-form"},
	{2566, "(a+b*x+c*x^2)^p/(d+e*x)",
		"2^(-1+2*p)*(a+b*x+c*x^2)^p*AppellF1(-2*p,-p,-p,1-2*p,1/2*(2*c*d-e*(b-sqrt(b^2-4*a*c)))/(c*(d+e*x)),1/2*(2*d-e*(b+sqrt(b^2-4*a*c))/c)/(d+e*x))/(e*p*(e*(b+2*c*x-sqrt(b^2-4*a*c))/(c*(d+e*x)))^p*(e*(b+2*c*x+sqrt(b^2-4*a*c))/(c*(d+e*x)))^p)",
		"v-form"},
	{2567, "(a+b*x+c*x^2)^p/(d+e*x)^2",
		"-4^p*(a+b*x+c*x^2)^p*AppellF1(1-2*p,-p,-p,2*(1-p),1/2*(2*c*d-e*(b-sqrt(b^2-4*a*c)))/(c*(d+e*x)),1/2*(2*d-e*(b+sqrt(b^2-4*a*c))/c)/(d+e*x))/(e*(1-2*p)*(d+e*x)*(e*(b+2*c*x-sqrt(b^2-4*a*c))/(c*(d+e*x)))^p*(e*(b+2*c*x+sqrt(b^2-4*a*c))/(c*(d+e*x)))^p)",
		"v-form"},
	{2569, "(d+e*x)^(3/2)*(a+b*x+c*x^2)^p",
		"2/5*(d+e*x)^(5/2)*(a+b*x+c*x^2)^p*AppellF1(5/2,-p,-p,7/2,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))/(e*(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))^p*(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))^p)",
		"u-form"},
	{2572, "(a+b*x+c*x^2)^p/(d+e*x)^(3/2)",
		"-2*(a+b*x+c*x^2)^p*AppellF1(-1/2,-p,-p,1/2,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))/(e*(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))^p*(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))^p*sqrt(d+e*x))",
		"u-form"},
	{2573, "(a+b*x+c*x^2)^p/(d+e*x)^(2*p)",
		"(d+e*x)^(1-2*p)*(a+b*x+c*x^2)^p*AppellF1(1-2*p,-p,-p,2-2*p,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))/(e*(1-2*p)*(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))^p*(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))^p)",
		"u-form"},
	{2574, "(d+e*x)^(-1-2*p)*(a+b*x+c*x^2)^p",
		"-1/2*(a+b*x+c*x^2)^p*AppellF1(-2*p,-p,-p,1-2*p,2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))),2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))/(e*p*(d+e*x)^(2*p)*(1-2*c*(d+e*x)/(2*c*d-e*(b-sqrt(b^2-4*a*c))))^p*(1-2*c*(d+e*x)/(2*c*d-e*(b+sqrt(b^2-4*a*c))))^p)",
		"u-form"},
	{2485, "(a+b*x+c*x^2)^(4/3)/(d+e*x)",
		"3*(a+b*x+c*x^2)^(4/3)*AppellF1(-8/3,-4/3,-4/3,-5/3,1/2*(2*c*d-e*(b-sqrt(b^2-4*a*c)))/(c*(d+e*x)),1/2*(2*d-e*(b+sqrt(b^2-4*a*c))/c)/(d+e*x))/(2^(1/3)*e*(e*(b+2*c*x-sqrt(b^2-4*a*c))/(c*(d+e*x)))^(4/3)*(e*(b+2*c*x+sqrt(b^2-4*a*c))/(c*(d+e*x)))^(4/3))",
		"v-form"},
	{2486, "(a+b*x+c*x^2)^(4/3)/(d+e*x)^2",
		"12/5*2^(2/3)*(a+b*x+c*x^2)^(4/3)*AppellF1(-5/3,-4/3,-4/3,-2/3,1/2*(2*c*d-e*(b-sqrt(b^2-4*a*c)))/(c*(d+e*x)),1/2*(2*d-e*(b+sqrt(b^2-4*a*c))/c)/(d+e*x))/(e*(d+e*x)*(e*(b+2*c*x-sqrt(b^2-4*a*c))/(c*(d+e*x)))^(4/3)*(e*(b+2*c*x+sqrt(b^2-4*a*c))/(c*(d+e*x)))^(4/3))",
		"v-form"},
	{2487, "(a+b*x+c*x^2)^(4/3)/(d+e*x)^3",
		"6*2^(2/3)*(a+b*x+c*x^2)^(4/3)*AppellF1(-2/3,-4/3,-4/3,1/3,1/2*(2*c*d-e*(b-sqrt(b^2-4*a*c)))/(c*(d+e*x)),1/2*(2*d-e*(b+sqrt(b^2-4*a*c))/c)/(d+e*x))/(e*(d+e*x)^2*(e*(b+2*c*x-sqrt(b^2-4*a*c))/(c*(d+e*x)))^(4/3)*(e*(b+2*c*x+sqrt(b^2-4*a*c))/(c*(d+e*x)))^(4/3))",
		"v-form"},
	{2492, "1/((d+e*x)*(a+b*x+c*x^2)^(7/3))",
		"-3/224*AppellF1(14/3,7/3,7/3,17/3,1/2*(2*c*d-e*(b-sqrt(b^2-4*a*c)))/(c*(d+e*x)),1/2*(2*d-e*(b+sqrt(b^2-4*a*c))/c)/(d+e*x))*(e*(b+2*c*x-sqrt(b^2-4*a*c))/(c*(d+e*x)))^(7/3)*(e*(b+2*c*x+sqrt(b^2-4*a*c))/(c*(d+e*x)))^(7/3)/(2^(2/3)*e*(a+b*x+c*x^2)^(7/3))",
		"v-form"},
}

func lqCandidate(t *testing.T, integrand string) (string, string) {
	t.Helper()
	ans, form, ok := appellF1LinearQuadraticCandidate(mustParseExpr(t, integrand), "x")
	if !ok {
		t.Fatalf("%s: the linear-quadratic builder declined", integrand)
	}
	if !strings.Contains(ans, "AppellF1(") {
		t.Fatalf("%s: answer %q has no AppellF1", integrand, ans)
	}
	// The builder certifies internally; re-check the printed answer independently.
	requireCertified(t, integrand, ans)
	return ans, form
}

// Every RUBI row of the family: the builder answers in the expected form, the answer is certified,
// and RubiResultEquivalent agrees with RUBI's own answer (which itself must satisfy the certificate).
func TestAppellF1LinearQuadratic_RubiRowsBuilderAndEquivalence(t *testing.T) {
	for _, tc := range lqRubi {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			ans, form := lqCandidate(t, tc.integrand)
			if form != tc.form {
				t.Errorf("%s: built by %s, want %s", tc.integrand, form, tc.form)
			}
			requireCertified(t, tc.integrand, tc.rubi)
			if !RubiResultEquivalent(tc.integrand, "x", ans, tc.rubi) {
				t.Errorf("RubiResultEquivalent rejected %q against RUBI row %d", ans, tc.line)
			}
		})
	}
}

// Variations over the family: nonpositive integer m (V-form), positive and half-integer m (U-form),
// symbolic m = -2p, 2p, p, an unrelated symbolic m = q, rational and negative rational p, renamed
// parameters, numeric coefficients, a negative leading coefficient, and the b = 0 and a = 0 quadratics.
func TestAppellF1LinearQuadratic_BuilderAcrossTheFamily(t *testing.T) {
	cases := []struct{ integrand, form string }{
		// integer m <= -1: the U-form's s = m+1 is a pole of Lemma A, so the inversion v = 1/u
		{"(a+b*x+c*x^2)^p/(d+e*x)^4", "v-form"},
		{"(k+l*x+m*x^2)^q/(r+s*x)^2", "v-form"},
		{"(a+b*x+c*x^2)^(1/3)/(d+e*x)", "v-form"},
		{"(a+b*x+c*x^2)^(-1/3)/(d+e*x)^2", "v-form"},
		{"(a+b*x+c*x^2)^(4/3)/(d+e*x)^2", "v-form"},
		{"(a+b*x+c*x^2)^(4/3)/(d+e*x)^3", "v-form"},
		{"1/((d+e*x)*(a+b*x+c*x^2)^(7/3))", "v-form"},
		{"(a+b*x+c*x^2)^p/(1+3*x)", "v-form"},
		// m not a nonpositive integer: the U-form
		{"(d+e*x)^2*(a+b*x+c*x^2)^p", "u-form"},
		{"(d+e*x)*(a+b*x+c*x^2)^p", "u-form"},
		{"(d+e*x)^(1/2)*(a+b*x+c*x^2)^p", "u-form"},
		{"(a+b*x+c*x^2)^p/(d+e*x)^(1/2)", "u-form"},
		{"(d+e*x)^m*(a+b*x+c*x^2)^p", "u-form"},
		{"(d+e*x)^(2*p)*(a+b*x+c*x^2)^p", "u-form"},
		{"(d+e*x)^(p+1/2)*(a+b*x+c*x^2)^p", "u-form"},
		{"(a+b*x+c*x^2)^(1/3)*sqrt(d+e*x)", "u-form"},
		// b = 0 and a = 0 quadratics (a+c*x^2, b*x+c*x^2), numeric and negative coefficients
		{"(a+c*x^2)^p/(d+e*x)", "v-form"},
		{"(a+c*x^2)^p/(d+e*x)^2", "v-form"},
		{"(d+e*x)^(-1-2*p)*(a+c*x^2)^p", "u-form"},
		{"(b*x+c*x^2)^p/(d+e*x)^2", "v-form"},
		{"a*(2+x+3*x^2)^p/(1+2*x)^2", "v-form"},
		{"a*(2-x-3*x^2)^p/(1+2*x)", "v-form"},
		{"(5+3*x^2)^(1/3)/(2+3*x)", "v-form"},
		{"(1+x+x^2)^(1/3)/(2+3*x)", "v-form"},
		{"(a-b*x-c*x^2)^p/(d-e*x)^2", "v-form"},
		// a constant factor
		{"3*k*(a+b*x+c*x^2)^p/(d+e*x)", "v-form"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			_, form := lqCandidate(t, tc.integrand)
			if form != tc.form {
				t.Errorf("%s: built by %s, want %s", tc.integrand, form, tc.form)
			}
		})
	}
}

// The exponent arithmetic behind s = m+1 and s_v = -m-2p-1 and the admissibility test of Lemma A.
func TestAppellF1LinearQuadratic_ExponentForms(t *testing.T) {
	parse := func(s string) expForm {
		t.Helper()
		f, ok := parseExpForm(mustParseExpr(t, s))
		if !ok {
			t.Fatalf("parseExpForm(%q) failed", s)
		}
		return f
	}
	// same: the printed form of f, parsed back, equals want (printing spells -2*p as (-2)*p).
	same := func(f expForm, want string) bool {
		back, ok := parseExpForm(mustParseExpr(t, formatExpr(f.expr())))
		if !ok {
			t.Fatalf("printed form %q does not parse back", formatExpr(f.expr()))
		}
		d := back.plus(parse(want).neg())
		return d.isZero()
	}
	one := parse("1")
	if f := parse("-1-2*p").plus(one); !same(f, "-2*p") {
		t.Errorf("(-1-2p)+1 = %q, want -2*p", formatExpr(f.expr()))
	}
	// s_v = -m-2p-1 for m = -2: 2-2p-1 = 1-2p; for m = -1-2p it is 0 (inadmissible).
	sv := func(m, p string) expForm {
		return parse(m).neg().plus(parse(p).scaled(parse("-2").c)).plusConst(parse("-1").c)
	}
	if f := sv("-2", "p"); !same(f, "1-2*p") {
		t.Errorf("s_v(m=-2) = %q, want 1 - 2*p", formatExpr(f.expr()))
	}
	if !sv("-1-2*p", "p").isNonpositiveInteger() {
		t.Errorf("s_v(m=-1-2p) must be 0, a nonpositive integer")
	}
	if !sv("-2*p", "p").isNonpositiveInteger() {
		t.Errorf("s_v(m=-2p) = -1 must be a nonpositive integer")
	}
	// A symbolic s is never a nonpositive integer; rational ones are classified exactly.
	for s, want := range map[string]bool{"p": false, "-2*p": false, "0": true, "-3": true, "-1/2": false, "5/2": false, "2": false} {
		if got := parse(s).isNonpositiveInteger(); got != want {
			t.Errorf("isNonpositiveInteger(%q) = %v, want %v", s, got, want)
		}
	}
	if f := parse("(1+2*p)/3"); !same(f, "1/3+2/3*p") {
		t.Errorf("(1+2p)/3 = %q", formatExpr(f.expr()))
	}
}

// What the matcher must decline: a rational integer p (a rational integrand), two different linear or
// quadratic bases, a cubic, a missing linear or quadratic factor, and c*x^2. A bare power of x is
// ADMITTED as the linear factor with d = 0 (Ferratica-uzrxh: the compressed image of the
// affine descent, 1/(u^2*(K1+K2*u+K3*u^2)^(7/3)), arrives that way).
func TestAppellF1LinearQuadratic_MatcherDeclines(t *testing.T) {
	if in, ok := matchLinearQuadraticIntegrand(mustParseExpr(t, "(a+b*x+c*x^2)^p/x"), "x"); !ok || in == nil {
		t.Errorf("a bare power of x must be admitted as the linear factor with d = 0")
	}
	for _, integrand := range []string{
		"(a+b*x+c*x^2)^2/(d+e*x)",           // integer p: rational function
		"(a+b*x+c*x^2)/(d+e*x)",             // p = 1
		"(a+b*x+c*x^2)^(-2)/(d+e*x)",        // p = -2
		"(a+b*x+c*x^2)^p/((d+e*x)*(f+g*x))", // two linear bases
		"(a+b*x+c*x^2)^p*(f+g*x+h*x^2)^q/(d+e*x)",
		"(a+b*x+c*x^2)^p/(d+e*x+f*x^3)",
		"x*(a+b*x+c*x^2)^p/(d+e*x)",
		"(a+b*x+c*x^2)^p",
		"(d+e*x)^m",
		"(c*x^2)^p/(d+e*x)",
		"(a+b*x+c*x^2)^p/(d+e*x)+1",
		"(a+b*x+c*x^2)^p*sin(x)/(d+e*x)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			if in, ok := matchLinearQuadraticIntegrand(mustParseExpr(t, integrand), "x"); ok {
				t.Errorf("%s: matched %+v, want a decline", integrand, in)
			}
		})
	}
}

// The numeric guard: a quadratic divisible by d+e*x has A = 0 (the integrand is a binomial product),
// and D = 0 makes it a perfect square; both families are declined, not answered with a division by 0.
// The first is RUBI rows 2103/2105 (a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2 = (d+e*x)*(a*e+c*d*x)).
func TestAppellF1LinearQuadratic_DegenerateFamiliesAreDeclined(t *testing.T) {
	for _, integrand := range []string{
		"(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p/(d+e*x)^p",
		"(d+e*x)^(-5-2*p)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p",
		"(1+2*x+x^2)^(1/3)/(d+e*x)",
		"(a+2*sqrt(a)*sqrt(c)*x+c*x^2)^(1/3)/(d+e*x)",
		"(x*(1+x))^(1/3)/(x+1)^2",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			if ans, form, ok := appellF1LinearQuadraticCandidate(mustParseExpr(t, integrand), "x"); ok {
				t.Errorf("%s: answered %q (%s), want a decline", integrand, ans, form)
			}
		})
	}
}

// A wrong answer must not be shipped: corrupt the V-form's locally constant denominator (replace the
// principal power by a constant power of the root, the Lemma B mistake) and check the certificate
// refutes it. This is the control that the certificate is the decisive acceptance gate.
func TestAppellF1LinearQuadratic_CertificateRefutesTamperedAnswer(t *testing.T) {
	const integrand = "(a+b*x+c*x^2)^p/(d+e*x)"
	ans, _ := lqCandidate(t, integrand)
	// 1/2*answer is a different function: derivative differs from the integrand by a factor 2.
	tampered := "(1/2)*(" + ans + ")"
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x"); ver.Certifies() {
		t.Fatalf("the certificate accepted a tampered answer: %q", tampered)
	}
	// Dropping the Lemma B denominator changes the derivative as well.
	noPrefactor := strings.Replace(ans, "(1 - ", "(1 + ", 1)
	if noPrefactor == ans {
		t.Fatalf("test setup: no (1 - ...) factor found in %q", ans)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, noPrefactor, "x"); ver.Certifies() {
		t.Fatalf("the certificate accepted a wrong prefactor: %q", noPrefactor)
	}
}

// End to end through IntegrateStringWithParams (the RUBI harness's entry): the route is reached only
// after the exact pipeline declines, so each case costs the pipeline's decline time (seconds).
func TestAppellF1LinearQuadratic_IntegrateStringWithParams(t *testing.T) {
	if testing.Short() {
		t.Skip("each case runs the whole exact pipeline before the post-failure fallback")
	}
	cases := []struct {
		integrand string
		params    []string
	}{
		{"(a+b*x+c*x^2)^p/(d+e*x)^2", []string{"a", "b", "c", "d", "e", "p"}},
		{"(d+e*x)^(-1-2*p)*(a+c*x^2)^p", []string{"a", "c", "d", "e", "p"}},
		{"(a+b*x+c*x^2)^p/(d+e*x)^(3/2)", []string{"a", "b", "c", "d", "e", "p"}},
		{"(a+b*x+c*x^2)^(4/3)/(d+e*x)", []string{"a", "b", "c", "d", "e"}},
		{"(k+l*x+m*x^2)^q/(r+s*x)", []string{"k", "l", "m", "q", "r", "s"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams error: %v", err)
			}
			if !strings.Contains(got, "AppellF1(") {
				t.Fatalf("expected an AppellF1 antiderivative, got %q", got)
			}
			requireCertified(t, tc.integrand, got)
		})
	}
}

// The outcome is a certified special function, never a non-elementarity proof, and names this route.
func TestAppellF1LinearQuadratic_OutcomeCertificate(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the whole exact pipeline before the post-failure fallback")
	}
	for _, tc := range []struct{ integrand, form string }{
		{"(a+b*x+c*x^2)^p/(d+e*x)^2", "V-form"},
		{"(a+b*x+c*x^2)^p/(d+e*x)^(1/2)", "U-form"},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions())
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr: %v %v", outcome, err)
			}
			if outcome.Status != IntegrationStatusSuccess || outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("status/semantics = %s/%s, want success/certified_special_function", outcome.Status, outcome.Semantics)
			}
			c := outcome.Certificate
			if c == nil || c.Engine != "service-postcore-special-function" || c.Method != "appell-f1-linear-quadratic" || !c.Verified {
				t.Fatalf("certificate = %+v", c)
			}
			if c.Verification == nil || !c.Verification.Valid || c.Verification.IsSkipped() {
				t.Fatalf("certificate verification = %+v", c.Verification)
			}
			for _, want := range []string{"NOT a proof that no elementary antiderivative exists", "eq 16.13.1", "Thm 1", tc.form} {
				if !strings.Contains(c.Reason, want) {
					t.Errorf("certificate reason lacks %q: %q", want, c.Reason)
				}
			}
		})
	}
}

// Elementary members of the family are found by the earlier routes; the F1 fallback must never
// preempt them (it runs only after every other route has failed). p = 1 is rational, 1/2 and
// 3/2 over a linear factor are genus 0.
func TestAppellF1LinearQuadratic_ElementaryMembersAreNotPreempted(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the whole exact pipeline")
	}
	for _, integrand := range []string{
		"(a+b*x+c*x^2)/(d+e*x)",
		"(1+x+x^2)/(2+3*x)^2",
		"sqrt(a+b*x+c*x^2)/(d+e*x)",
		"sqrt(1+x+x^2)/(2+3*x)",
		"1/((d+e*x)*sqrt(a+b*x+c*x^2))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if strings.Contains(got, "AppellF1(") || strings.Contains(got, "Hypergeometric") {
				t.Fatalf("elementary integral %q was preempted by a special-function answer: %q", integrand, got)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("elementary integral %q reported non-elementary: %q (%v)", integrand, got, time.Since(start))
			}
		})
	}
}
