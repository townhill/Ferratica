package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
)

// requireCertifiedSpecialAnswer integrates through the public pipeline and requires the given certificate
// method, an AppellF1 answer that the harness certifies (equal strings would short-circuit, so "0" is passed as
// the reference), and a rejected 1% tampering.
func requireCertifiedSpecialAnswer(t *testing.T, integrand string, params []string, method string) string {
	t.Helper()
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	// method "": any route (the reduction runs last, so an older route may answer a variation first).
	if out.Certificate == nil || (method != "" && out.Certificate.Method != method) {
		t.Fatalf("%s: method %+v, want %s (answer %q)", integrand, out.Certificate, method, out.Formatted)
	}
	got := out.Formatted
	if !out.Certificate.Verified || !strings.Contains(got, "AppellF1(") {
		t.Fatalf("%s: expected a certified Appell F1 answer, got %q", integrand, got)
	}
	if !RubiResultEquivalent(integrand, "x", got, "0") || RubiResultEquivalent(integrand, "x", "(101/100)*("+got+")", "0") {
		t.Fatalf("%s: harness certificate or tamper check failed: %s", integrand, got)
	}
	return got
}

// RUBI 1.2.2.2 rows 1109-1113, 1.2.2.4 rows 224-227 and 1.2.3.2 rows 251-255: the trinomial route with a
// SYMBOLIC exponent of x (Ferratica-fywtx). They were "Undecided" because the reader took rational
// exponents of x only. The variations change the unit ((d*x)^m, x^m, an affine exponent, two factors whose
// parameters do not cancel), the degree and the exponent of the trinomial.
func TestAppellF1TrinomialSymbolicExponentOfX(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		rubi      string
	}{
		{"(d*x)^m*(a+b*x^2+c*x^4)^(1/2)", []string{"a", "b", "c", "d", "m"},
			"(d*x)^(1+m)*AppellF1(1/2*(1+m),-1/2,-1/2,1/2*(3+m),-2*c*x^2/(b-sqrt(b^2-4*a*c)),-2*c*x^2/(b+sqrt(b^2-4*a*c)))*sqrt(a+b*x^2+c*x^4)/(d*(1+m)*sqrt(1+2*c*x^2/(b-sqrt(b^2-4*a*c)))*sqrt(1+2*c*x^2/(b+sqrt(b^2-4*a*c))))"},
		{"(d*x)^m/(a+b*x^2+c*x^4)^(3/2)", []string{"a", "b", "c", "d", "m"}, ""},
		{"(d*x)^m*(a+b*x^3+c*x^6)^p", []string{"a", "b", "c", "d", "m", "p"},
			"(d*x)^(1+m)*(a+b*x^3+c*x^6)^p*AppellF1(1/3*(1+m),-p,-p,1/3*(4+m),-2*c*x^3/(b-sqrt(b^2-4*a*c)),-2*c*x^3/(b+sqrt(b^2-4*a*c)))/(d*(1+m)*(1+2*c*x^3/(b-sqrt(b^2-4*a*c)))^p*(1+2*c*x^3/(b+sqrt(b^2-4*a*c)))^p)"},
		{"(f*x)^m*(d+e*x^2)/(a+b*x^2+c*x^4)^(1/2)", []string{"a", "b", "c", "d", "e", "f", "m"}, ""},
		{"x^(2*m-1)*(a+b*x^2+c*x^4)^(1/3)", []string{"a", "b", "c", "m"}, ""},
		{"x^m*(3*x)^q*(1+x^4+2*x^8)^(-1/2)", []string{"m", "q"}, ""},
		{"x^(m+1)*(2-x^2)*(a+b*x^5+c*x^10)^(2/3)", []string{"a", "b", "c", "m"}, ""},
	} {
		got := requireCertifiedSpecialAnswer(t, tc.integrand, tc.params, "appell-f1-trinomial")
		if tc.rubi != "" && !RubiResultEquivalent(tc.integrand, "x", got, tc.rubi) {
			t.Fatalf("%s: differs from RUBI's answer: %s", tc.integrand, got)
		}
	}
	// Parameters that cancel leave a rational exponent, which is the rational route's (unchanged) answer.
	if in, ok := matchTrinomialIntegrand(mustParseForTest(t, "x^m*x^(1/3-m)*(a+b*x^2+c*x^4)^(1/2)"), "x"); !ok || in.hasSymbolicXExponent() {
		t.Fatalf("cancelling parameters must leave a rational exponent of x (ok=%v)", ok)
	}
}

// RUBI 1.1.1.4 rows 122, 138-140, 143, 144, 1.2.2.3 rows 180, 186, 187, 1.2.2.4 row 399 and 1.2.3.4 row 146:
// surplus factors with integer exponents reduced exactly to sums of Appell F1 products
// (integrate_appell_integer_factor_reduction.go). Rows 138 and 139 ran past ten minutes in the exact core; the
// polynomial-cofactor certificate now decides them first (TestPowerImagePolynomialCofactorCertificate).
func TestAppellF1IntegerFactorReduction(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		rubi      string
	}{
		{"x^m*(e+f*x)^n/((a+b*x)*(c+d*x))", []string{"a", "b", "c", "d", "e", "f", "m", "n"},
			"b*x^(1+m)*(e+f*x)^n*AppellF1(1+m,-n,1,2+m,-f*x/e,-b*x/a)/(a*(b*c-a*d)*(1+m)*(1+f*x/e)^n)-d*x^(1+m)*(e+f*x)^n*AppellF1(1+m,-n,1,2+m,-f*x/e,-d*x/c)/(c*(b*c-a*d)*(1+m)*(1+f*x/e)^n)"},
		{"(a+b*x)^m*(c+d*x)^n*(e+f*x)^p*(g+h*x)^2", []string{"a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"}, ""},
		{"(a+b*x)^m*(A+B*x)*(c+d*x)^n*(e+f*x)^(-m-n)", []string{"A", "B", "a", "b", "c", "d", "e", "f", "m", "n"}, ""},
		{"(a+b*x^4)^p/(c+e*x^2)^2", []string{"a", "b", "c", "e", "p"},
			"x*(a+b*x^4)^p*AppellF1(1/4,-p,2,5/4,-b*x^4/a,e^2*x^4/c^2)/(c^2*(1+b*x^4/a)^p)-2/3*e*x^3*(a+b*x^4)^p*AppellF1(3/4,-p,2,7/4,-b*x^4/a,e^2*x^4/c^2)/(c^3*(1+b*x^4/a)^p)+1/5*e^2*x^5*(a+b*x^4)^p*AppellF1(5/4,-p,2,9/4,-b*x^4/a,e^2*x^4/c^2)/(c^4*(1+b*x^4/a)^p)"},
		{"(1+b*x^4)^p/(1-x^2)^3", []string{"b", "p"},
			"x*AppellF1(1/4,3,-p,5/4,x^4,-b*x^4)+x^3*AppellF1(3/4,3,-p,7/4,x^4,-b*x^4)+3/5*x^5*AppellF1(5/4,3,-p,9/4,x^4,-b*x^4)+1/7*x^7*AppellF1(7/4,3,-p,11/4,x^4,-b*x^4)"},
		{"(f*x)^m*(d+e*x^2)^q/(a+b*x^2+c*x^4)", []string{"a", "b", "c", "d", "e", "f", "m", "q"}, ""},
		{"x*(d+e*x^n)^q/(a+b*x^n+c*x^(2*n))", []string{"a", "b", "c", "d", "e", "n", "q"}, ""},
		// Variations: a double pole in the partial fractions, a numeric
		// exponent with a quadratic cofactor, and a quadratic pole beside three linear bases.
		{"x^m*(e+f*x)^n/((a+b*x)^2*(c+d*x))", []string{"a", "b", "c", "d", "e", "f", "m", "n"}, ""},
		{"(1+2*x)^(1/3)*(3-x)^n*(5+x)^p*(7+3*x)^2", []string{"n", "p"}, ""},
		{"x^m*(1+x)^n/(2+3*x+5*x^2)", []string{"m", "n"}, ""},
	} {
		method := "appell-f1-integer-factor-reduction"
		if tc.rubi == "" {
			method = ""
		}
		got := requireCertifiedSpecialAnswer(t, tc.integrand, tc.params, method)
		if tc.rubi != "" && !RubiResultEquivalent(tc.integrand, "x", got, tc.rubi) {
			t.Fatalf("%s: differs from RUBI's answer: %s", tc.integrand, got)
		}
	}
	// Four bases with non-integer exponents are Lauricella F_D, not F1: declined, never answered.
	if got, ok := appellF1IntegerFactorReductionCandidate(mustParseForTest(t, "(1+x)^m*(2+x)^n*(3+x)^p*(4+x)^q"), "x"); ok {
		t.Fatalf("four non-integer bases must be declined, got %q", got)
	}
	// A product the direct builders already read is not this route's.
	if got, ok := appellF1IntegerFactorReductionCandidate(mustParseForTest(t, "(1+x)^m*(2+x)^n*(3+x)^2"), "x"); ok {
		t.Fatalf("an unreduced product must be declined, got %q", got)
	}
}

// The polynomial-cofactor certificate (power_image_polynomial_cofactor_certificate.go): proofs for the RUBI
// rows and variations, and NO proof for integrands that are derivatives, built as D(y*t)/t*t with y = Pi*P,
// including the case delta = -S of step 3 (S an integer).
func TestPowerImagePolynomialCofactorCertificate(t *testing.T) {
	read := func(s string) *pwcImage {
		t.Helper()
		parsed := mustParseForTest(t, s)
		r, ok := pwcRead(parsed, "x", extractSymbolicParams(parsed, "x"))
		if !ok {
			t.Fatalf("%s: not read as a power image", s)
		}
		return r
	}
	for _, s := range []string{
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*(g+h*x)^3",
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*(g+h*x)",
		"(a+b*x)^m*(A+B*x)*(c+d*x)^n*(e1+f*x)^(-m-n)",
		"(a+b*x)^m*(A+B*x)*(c+d*x)^n*(e1+f*x)^(-1-m-n)",
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p",
		"(a+b*x+c*x^2)^(1/2)*x^(-3-2*m)",
		"(a+b*x)^m*(c+d*x)^n*(1-x)^(1/2)*(1+x)^(1/2)*(A+B*x+C*x^2)",
	} {
		if !read(s).provedPolynomialCofactor() {
			t.Errorf("%s: expected a proof", s)
		}
	}
	// W = sum_j (1+m_j)*DB_j*prod_(h != j) B_h for B = (a+b*x, c+d*x, e1+f*x): G = W is D(Pi*t)/t.
	w := func(m3 string) string {
		return "((1+m)*b*(c+d*x)*(e1+f*x)+(1+n)*d*(a+b*x)*(e1+f*x)+(1+" + m3 + ")*f*(a+b*x)*(c+d*x))"
	}
	pi := "(a+b*x)*(c+d*x)*(e1+f*x)"
	for _, s := range []string{
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^p*" + w("p"),
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^(-m-n-4)*" + w("(-m-n-4)"),
		// y = Pi*x^2 with S = -5 = -deg(y): the leading terms cancel, deg(G) < deg(y) - 1.
		"(a+b*x)^m*(c+d*x)^n*(e1+f*x)^(-m-n-5)*(2*x*" + pi + "+x^2*" + w("(-m-n-5)") + ")",
		// One base: x*(a+b*x)^m is elementary, and so is D(x*(a+b*x)^(m+1)*(c+d*x)^(n+1))/... with two.
		"x*(a+b*x)^m",
		"(a+b*x)^m*(c+d*x)^n*((a+b*x)*(c+d*x)+x*((1+m)*b*(c+d*x)+(1+n)*d*(a+b*x)))",
	} {
		parsed := mustParseForTest(t, s)
		if r, ok := pwcRead(parsed, "x", extractSymbolicParams(parsed, "x")); ok && r.provedPolynomialCofactor() {
			t.Errorf("%s: an elementary integrand was certified", s)
		}
	}
}

// RUBI 1.1.3 rows 3051, 3059 and 4.1.2.2 row 1047 through their power images, and the two "Unintegrable" sine
// rows (4.1.2.2 row 1520, 4.1.4.2 row 33) as PROVED verdicts; all five ran past the harness timeout in the
// exact core, or returned no answer after two minutes (integrate_power_image_substitution.go).
func TestPowerImageSubstitutionPreCore(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		method    string
	}{
		{"x^m*sqrt(a+c/x+b*sqrt(d/x))", []string{"a", "b", "c", "d", "m"}, "power-image-substitution-root"},
		{"x^m/sqrt(a+c/x+b*sqrt(d/x))", []string{"a", "b", "c", "d", "m"}, "power-image-substitution-root"},
		{"x^(m/2)*(1+2/x+3*sqrt(5/x))^(1/3)", []string{"m"}, "power-image-substitution-root"},
		{"(g*cos(e+f*x))^p*(c+d*sin(e+f*x))^n/(a+a*sin(e+f*x))^4", []string{"a", "c", "d", "e", "f", "g", "n", "p"}, "power-image-substitution-sine"},
		{"cos(2*x)^p*(3+sin(2*x))^n", []string{"n", "p"}, "power-image-substitution-sine"},
		{"(g*cos(e+f*x))^p*(c+d*sin(e+f*x))^n/(a-a*sin(e+f*x))", []string{"a", "c", "d", "e", "f", "g", "n", "p"}, "power-image-substitution-sine"},
	} {
		requireCertifiedSpecialAnswer(t, tc.integrand, tc.params, tc.method)
	}
	out, err := IntegrateExpr("cos(e+f*x)^2*(a+b*sin(e+f*x))^m*(c+d*sin(e+f*x))^n", "x",
		&IntegrateOptions{Params: []string{"a", "b", "c", "d", "e", "f", "m", "n"}, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil || out.Status != IntegrationStatusNonElementary || out.Certificate == nil ||
		out.Certificate.Method != "power-image-substitution-sine" {
		t.Fatalf("four non-integer bases in sin: expected the proved verdict, got %+v (%v)", out, err)
	}
	// Elementary members are not decided here: an integer power of cos times one power of an affine form in sin.
	for _, s := range []string{"cos(e+f*x)^3*(a+b*sin(e+f*x))^m", "x^2*sqrt(a+c/x+b*sqrt(d/x))"} {
		parsed := mustParseForTest(t, s)
		params := extractSymbolicParams(parsed, "x")
		for _, read := range []func(expr ast.Expr, variable string) (*powerImageChart, bool){pisSineChart, pisRootChart} {
			if chart, ok := read(parsed, "x"); ok && powerImageCertifiedNonElementary(chart.image, chart.uVar, params) {
				t.Errorf("%s: an elementary integrand was certified non-elementary through %s", s, chart.name)
			}
		}
	}
}
