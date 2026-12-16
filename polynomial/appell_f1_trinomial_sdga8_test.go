package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-sdga8: the AppellF1 post-core fallback answers C*x^m*P(x)*(a+b*L^n+c*L^(2n))^p,
// L = x or d+e*x, by the root split of the trinomial over K(sqrt(b^2-4ac)) and Lemma A
// (integrate_appell_trinomial.go). RUBI batch 08 logged 51 such rows (1.2.2.2, 1.2.2.4, 1.2.3.2) as
// SKIP non-elementary: the verdict was right, the special-function antiderivative was missing.

// trinomialCandidate runs the candidate on integrand and requires a certified AppellF1 answer.
func trinomialCandidate(t *testing.T, integrand string) string {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%s: parse error %v", integrand, errs)
	}
	ans, ok := appellF1TrinomialCandidate(parsed, "x")
	if !ok || strings.TrimSpace(ans) == "" {
		t.Fatalf("%s: trinomial candidate declined", integrand)
	}
	if !strings.Contains(ans, "AppellF1(") {
		t.Fatalf("%s: answer has no AppellF1 term: %q", integrand, ans)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, ans, "x"); !ver.Certifies() {
		t.Fatalf("%s: answer %q not certified: %s", integrand, ans, ver.Details)
	}
	return ans
}

// RUBI rows of the three suites, one per (family, exponent) shape, against RUBI's own answers.
func TestAppellF1TrinomialSdga8_RubiRowsMatchRubi(t *testing.T) {
	const (
		x1 = "-2*c*x^2/(b-sqrt(b^2-4*a*c))"
		y1 = "-2*c*x^2/(b+sqrt(b^2-4*a*c))"
		s1 = "sqrt(1+2*c*x^2/(b-sqrt(b^2-4*a*c)))*sqrt(1+2*c*x^2/(b+sqrt(b^2-4*a*c)))"
		x3 = "-2*c*x^3/(b-sqrt(b^2-4*a*c))"
		y3 = "-2*c*x^3/(b+sqrt(b^2-4*a*c))"
		s3 = "sqrt(1+2*c*x^3/(b-sqrt(b^2-4*a*c)))*sqrt(1+2*c*x^3/(b+sqrt(b^2-4*a*c)))"
		u3 = "-2*c*(d+e*x)^3/(b-sqrt(b^2-4*a*c))"
		v3 = "-2*c*(d+e*x)^3/(b+sqrt(b^2-4*a*c))"
		w3 = "sqrt(1+2*c*(d+e*x)^3/(b-sqrt(b^2-4*a*c)))*sqrt(1+2*c*(d+e*x)^3/(b+sqrt(b^2-4*a*c)))"
	)
	for _, tc := range []struct{ integrand, rubi string }{
		// 1.2.2.2 (d*x)^(m/2)*(a+b*x^2+c*x^4)^(p/2)
		{"(d*x)^(3/2)*sqrt(a+b*x^2+c*x^4)", "2/5*(d*x)^(5/2)*AppellF1(5/4,-1/2,-1/2,9/4," + x1 + "," + y1 + ")*sqrt(a+b*x^2+c*x^4)/(d*" + s1 + ")"},
		{"sqrt(a+b*x^2+c*x^4)/(d*x)^(1/2)", "2*AppellF1(1/4,-1/2,-1/2,5/4," + x1 + "," + y1 + ")*sqrt(d*x)*sqrt(a+b*x^2+c*x^4)/(d*" + s1 + ")"},
		{"(a+b*x^2+c*x^4)^(3/2)/(d*x)^(3/2)", "-2*a*AppellF1(-1/4,-3/2,-3/2,3/4," + x1 + "," + y1 + ")*sqrt(a+b*x^2+c*x^4)/(d*sqrt(d*x)*" + s1 + ")"},
		{"(d*x)^(1/2)/sqrt(a+b*x^2+c*x^4)", "2/3*(d*x)^(3/2)*AppellF1(3/4,1/2,1/2,7/4," + x1 + "," + y1 + ")*" + s1 + "/(d*sqrt(a+b*x^2+c*x^4))"},
		{"1/((d*x)^(3/2)*(a+b*x^2+c*x^4)^(3/2))", "-2*AppellF1(-1/4,3/2,3/2,3/4," + x1 + "," + y1 + ")*" + s1 + "/(a*d*sqrt(d*x)*sqrt(a+b*x^2+c*x^4))"},
		// 1.2.2.4 (f*x)^(m/2)*(d+e*x^2)*(a+b*x^2+c*x^4)^(p/2): two Lemma A pieces
		{"(f*x)^(3/2)*(d+e*x^2)*sqrt(a+b*x^2+c*x^4)", "2/5*d*(f*x)^(5/2)*AppellF1(5/4,-1/2,-1/2,9/4," + x1 + "," + y1 + ")*sqrt(a+b*x^2+c*x^4)/(f*" + s1 + ")+2/9*e*(f*x)^(9/2)*AppellF1(9/4,-1/2,-1/2,13/4," + x1 + "," + y1 + ")*sqrt(a+b*x^2+c*x^4)/(f^3*" + s1 + ")"},
		{"(d+e*x^2)/((f*x)^(3/2)*(a+b*x^2+c*x^4)^(3/2))", "-2*d*AppellF1(-1/4,3/2,3/2,3/4," + x1 + "," + y1 + ")*" + s1 + "/(a*f*sqrt(f*x)*sqrt(a+b*x^2+c*x^4))+2/3*e*(f*x)^(3/2)*AppellF1(3/4,3/2,3/2,7/4," + x1 + "," + y1 + ")*" + s1 + "/(a*f^3*sqrt(a+b*x^2+c*x^4))"},
		// 1.2.3.2 x^m*(a+b*x^3+c*x^6)^(p/2), 1/(x^k*(...)^(p/2))
		{"x^3*sqrt(a+b*x^3+c*x^6)", "1/4*x^4*AppellF1(4/3,-1/2,-1/2,7/3," + x3 + "," + y3 + ")*sqrt(a+b*x^3+c*x^6)/(" + s3 + ")"},
		{"(a+b*x^3+c*x^6)^(3/2)", "a*x*AppellF1(1/3,-3/2,-3/2,4/3," + x3 + "," + y3 + ")*sqrt(a+b*x^3+c*x^6)/(" + s3 + ")"},
		{"1/(x^3*sqrt(a+b*x^3+c*x^6))", "-1/2*AppellF1(-2/3,1/2,1/2,1/3," + x3 + "," + y3 + ")*" + s3 + "/(x^2*sqrt(a+b*x^3+c*x^6))"},
		{"x/(a+b*x^3+c*x^6)^(3/2)", "1/2*x^2*AppellF1(2/3,3/2,3/2,5/3," + x3 + "," + y3 + ")*" + s3 + "/(a*sqrt(a+b*x^3+c*x^6))"},
		// the affine shift u = d+e*x: an elementary atanh piece and two Lemma A pieces
		{"x^2/sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)", "1/3*atanh(1/2*(b+2*c*(d+e*x)^3)/(sqrt(c)*sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)))/(e^3*sqrt(c))+d^2*(d+e*x)*AppellF1(1/3,1/2,1/2,4/3," + u3 + "," + v3 + ")*" + w3 + "/(e^3*sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6))-d*(d+e*x)^2*AppellF1(2/3,1/2,1/2,5/3," + u3 + "," + v3 + ")*" + w3 + "/(e^3*sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6))"},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			ans := trinomialCandidate(t, tc.integrand)
			if !RubiResultEquivalent(tc.integrand, "x", ans, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.integrand, ans, tc.rubi)
			}
		})
	}
}

// Variations across the family (CLAUDE.md §6): n = 2, 3, 4; integer, fractional and negative x
// powers; p = +-1/2, +-3/2, 1/3, -2/3 and a symbolic p; numeric trinomials with complex roots, rational
// roots and a negative constant term; scaled powers (c*x)^r; polynomial cofactors; the shift with
// several numerators and a numeric line.
func TestAppellF1TrinomialSdga8_BuilderAcrossTheFamily(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(a+b*x^2+c*x^4)",
		"x^2/sqrt(a+b*x^2+c*x^4)",
		"(a+b*x^2+c*x^4)^(1/3)/x^2",
		"x^(1/2)*(a+b*x^2+c*x^4)^(-2/3)",
		"x^4*(a+b*x^2+c*x^4)^p",
		"(a+b*x^2+c*x^4)^p/x^4",
		"x^4*(a+b*x^3+c*x^6)^p",
		"(a+b*x^3+c*x^6)^p/x^6",
		"x^(2/3)*sqrt(a+b*x^4+c*x^8)",
		"x*(a+b*x^4+c*x^8)^(-3/2)",
		"sqrt(1+x^2+x^4)",
		"x^(1/2)/sqrt(2+3*x^2+x^4)",
		"x^(3/2)*(-1+x^2+2*x^4)^(3/2)",
		"(3-x^3+x^6)^(-1/2)",
		"(2*x)^(1/2)*sqrt(5+x^2+x^4)",
		"(d*x)^(1/3)*sqrt(a+b*x^2+c*x^4)",
		"(f*x)^(1/2)*(d+e*x^2)^2/sqrt(a+b*x^2+c*x^4)",
		"x*(d+e*x^3)/sqrt(a+b*x^3+c*x^6)",
		"1/sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)",
		"x/sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)",
		"(a+b*(d+e*x)^2+c*(d+e*x)^4)^(3/2)",
		"x^3*sqrt(1+(1+2*x)^2+3*(1+2*x)^4)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			trinomialCandidate(t, integrand)
		})
	}
}

// A piece whose s = (nu+1)/n is an integer is pulled back by w = L^n and integrated by the full
// pipeline: (1+x)*sqrt(1+x^2+x^4) has the Lemma A piece sqrt(T) and the elementary piece x*sqrt(T).
func TestAppellF1TrinomialSdga8_MixedElementaryPiece(t *testing.T) {
	for _, integrand := range []string{
		"(1+x)*sqrt(1+x^2+x^4)",
		"(x+x^2)/sqrt(a+b*x^3+c*x^6)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			ans := trinomialCandidate(t, integrand)
			if strings.Count(ans, "AppellF1(") != 1 {
				t.Fatalf("%s: want exactly one AppellF1 piece next to the elementary one, got %q", integrand, ans)
			}
		})
	}
}

// Pulled-back pieces with s <= 0 and s >= 2, a negative and a zero shift, and cofactors whose
// expansion cancels a coefficient: a cancelled coefficient is no piece (no 0*... term, no spurious
// log term), so the AppellF1 count is that of the genuine Lemma A pieces.
func TestAppellF1TrinomialSdga8_PullbacksShiftsAndCancellations(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		f1        int
	}{
		{"(1+x)/(x*sqrt(a+b*x^2+c*x^4))", 1},
		{"(1+x^3)*sqrt(a+b*x^2+c*x^4)", 1},
		{"1/sqrt(a+b*(1-x)^3+c*(1-x)^6)", 1},
		{"x/sqrt(a+b*(e*x)^3+c*(e*x)^6)", 1},
		{"x*(1+x)/sqrt(a+b*(d*x)^3+c*(d*x)^6)", 1}, // u = d*x: u (s = 2/3) and u^2 (s = 1, a log)
		{"(f+g*x)*(f-g*x)/sqrt(a+b*x^2+c*x^4)", 2},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			ans := trinomialCandidate(t, tc.integrand)
			if got := strings.Count(ans, "AppellF1("); got != tc.f1 {
				t.Fatalf("%s: want %d AppellF1 pieces, got %d in %q", tc.integrand, tc.f1, got, ans)
			}
			if strings.Contains(ans, "(0*") || strings.HasPrefix(ans, "0*") || strings.Contains(ans, " 0*") {
				t.Fatalf("%s: a cancelled coefficient survived: %q", tc.integrand, ans)
			}
		})
	}
	// (f+g*x)*(f-g*x) = f^2 - g^2*x^2 has no odd piece: no pulled-back log term.
	if ans := trinomialCandidate(t, "(f+g*x)*(f-g*x)/sqrt(a+b*x^2+c*x^4)"); strings.Contains(ans, "log(") {
		t.Fatalf("a cancelled odd piece was integrated: %q", ans)
	}
}

// The inner integration of a pulled-back piece is used only as evidence (route_inner_evidence.go):
// with no answer, an unverified one, or a wrong one, an s <= 0 piece makes the route decline, an
// s >= 1 piece falls back to Lemma A, and a wrong "verified" formula is refused by the certificate.
func TestAppellF1TrinomialSdga8_InnerIntegrationEvidence(t *testing.T) {
	saved := innerIntegrateExprFn
	defer func() { innerIntegrateExprFn = saved }()
	candidate := func(integrand string) (string, bool) {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse error %v", integrand, errs)
		}
		return appellF1TrinomialCandidate(parsed, "x")
	}
	for _, stub := range []struct {
		name string
		out  *IntegrationOutcome
	}{
		{"no answer", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: "Non-elementary integral"}},
		{"unverified", &IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: "log(w)"}},
	} {
		out := stub.out
		innerIntegrateExprFn = func(e, v string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
			return out, nil
		}
		if ans, ok := candidate("(1+x)/(x*sqrt(a+b*x^2+c*x^4))"); ok {
			t.Fatalf("%s: an s = 0 piece without inner evidence shipped %q", stub.name, ans)
		}
		ans, ok := candidate("(1+x^3)*sqrt(a+b*x^2+c*x^4)")
		if !ok || strings.Count(ans, "AppellF1(") != 2 {
			t.Fatalf("%s: the s = 2 piece should fall back to Lemma A, got %q (ok=%v)", stub.name, ans, ok)
		}
		if ver := verifyHypergeometricAnswerByComplexAD("(1+x^3)*sqrt(a+b*x^2+c*x^4)", ans, "x"); !ver.Certifies() {
			t.Fatalf("%s: Lemma A fallback answer not certified: %q", stub.name, ans)
		}
	}
	innerIntegrateExprFn = func(e, v string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
		return &IntegrationOutcome{Expr: e, Variable: v, Status: IntegrationStatusSuccess, Formatted: "w",
			Certificate: &IntegrationCertificate{Verified: true, Verification: newVerified("stub")}}, nil
	}
	for _, integrand := range []string{"(1+x)/(x*sqrt(a+b*x^2+c*x^4))", "(1+x^3)*sqrt(a+b*x^2+c*x^4)"} {
		if ans, ok := candidate(integrand); ok {
			t.Fatalf("%s: a wrong inner formula shipped: %q", integrand, ans)
		}
	}
}

// The certificate is what ships: a tampered copy, or a wrong Lemma B prefactor, is refuted.
func TestAppellF1TrinomialSdga8_CertificateRefutesTamperedAnswer(t *testing.T) {
	for _, integrand := range []string{"(d*x)^(3/2)*sqrt(a+b*x^2+c*x^4)", "x^2/sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)"} {
		ans := trinomialCandidate(t, integrand)
		if ver := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+ans+")", "x"); ver.Certifies() {
			t.Fatalf("%s: an 11/10 copy was certified", integrand)
		}
		wrong := strings.Replace(ans, "sqrt(1 + ", "sqrt(1 - ", 1)
		if wrong == ans {
			t.Fatalf("test setup: no sqrt(1 + ...) factor in %q", ans)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(integrand, wrong, "x"); ver.Certifies() {
			t.Fatalf("%s: a wrong prefactor was certified: %q", integrand, wrong)
		}
	}
}

// Shapes outside the chart are "not handled": binomials (b, a or c absent), a perfect square
// (D = 0), a rational integrand (integer p), the quadratic (n = 1), an all-elementary integrand
// (every s an integer), non-polynomial cofactors, two trinomials, a fractional power under a shift,
// exponent groups other than {0, n, 2n}, and an integer s <= 0 with a symbolic p.
func TestAppellF1TrinomialSdga8_Declines(t *testing.T) {
	for _, integrand := range []string{
		"x^(1/2)*sqrt(a+c*x^4)",
		"x^(1/2)*sqrt(b*x^2+c*x^4)",
		"x^(1/2)*sqrt(a+b*x^2)",
		"x^(1/2)*sqrt(1+2*x^2+x^4)",
		"x^(1/2)*(a+b*x^2+c*x^4)^2",
		"x^(1/2)/(a+b*x^2+c*x^4)",
		"x^(1/2)*sqrt(a+b*x+c*x^2)",
		"x*sqrt(a+b*x^2+c*x^4)",
		"x^2*sqrt(a+b*x^3+c*x^6)",
		"1/(x^4*sqrt(a+b*x^3+c*x^6))",
		"x^(1/2)*sqrt(a+b*x^2+c*x^4)/(1+x)",
		"sqrt(a+b*x^2+c*x^4)*sqrt(1+x^2+x^4)",
		"sqrt(x)/sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)",
		"x^(1/2)*sqrt(a+b*x^2+c*x^5)",
		"(a+b*x^3+c*x^6)^p/x^4",
		"exp(x)*sqrt(a+b*x^2+c*x^4)",
		// every true piece has an integer s once the expansion cancels (a zero u^0 piece has s = 1/2)
		"(d+e*x)^3*sqrt(a+b*(d+e*x)^2+c*(d+e*x)^4)",
		// a symbolic perfect square, D = 4*a*c - 4*a*c
		"x^(1/2)*sqrt(a+2*sqrt(a*c)*x^2+c*x^4)",
		// a cofactor power above the cap, and more parameters than the certificate binds
		"(1+x)^9*x^(1/2)*sqrt(a+b*x^2+c*x^4)",
		"f*g*h*k*m*q*x^(1/2)*sqrt(a+b*x^2+c*x^4)",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse error %v", integrand, errs)
		}
		if ans, ok := appellF1TrinomialCandidate(parsed, "x"); ok {
			t.Errorf("%s: trinomial candidate should decline, got %q", integrand, ans)
		}
	}
}

// A cofactor whose symbolic expansion exceeds maxTrinomialAppellCofactorTerms is declined while it is
// being expanded, not after: (a+b*x)^8*(c+d*x)^8*(f+g*x)^4 has 405 distinct monomials.
func TestAppellF1TrinomialSdga8_ExpansionCapDeclinesQuickly(t *testing.T) {
	const integrand = "(a+b*x)^8*(c+d*x)^8*(f+g*x)^4*sqrt(1+x^2+2*x^4)"
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse error %v", errs)
	}
	start := time.Now()
	if ans, ok := appellF1TrinomialCandidate(parsed, "x"); ok {
		t.Fatalf("expansion above the term cap answered: %q", ans)
	}
	if elapsed := time.Since(start); elapsed > 20*time.Second {
		t.Fatalf("the capped expansion took %v", elapsed)
	}
}

// End to end through IntegrateStringWithParams (the RUBI harness's entry): the route is reached only
// after the exact pipeline declines, so each case costs the pipeline's decline time (seconds).
func TestAppellF1TrinomialSdga8_IntegrateStringWithParams(t *testing.T) {
	if testing.Short() {
		t.Skip("each case runs the whole exact pipeline before the post-failure fallback")
	}
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"(d*x)^(1/2)*sqrt(a+b*x^2+c*x^4)", []string{"a", "b", "c", "d"}},
		{"(d+e*x^2)/((f*x)^(1/2)*sqrt(a+b*x^2+c*x^4))", []string{"a", "b", "c", "d", "e", "f"}},
		{"1/(x^2*sqrt(a+b*x^3+c*x^6))", []string{"a", "b", "c"}},
		{"x^2/sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)", []string{"a", "b", "c", "d", "e"}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams error: %v", err)
			}
			if !strings.Contains(got, "AppellF1(") {
				t.Fatalf("expected an AppellF1 antiderivative, got %q (%v)", got, time.Since(start))
			}
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, got, "x"); !ver.Certifies() {
				t.Fatalf("%s: shipped answer %q not certified: %s", tc.integrand, got, ver.Details)
			}
		})
	}
}

// The outcome is a certified special function, never a non-elementarity proof, and names this route.
func TestAppellF1TrinomialSdga8_OutcomeCertificate(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the whole exact pipeline before the post-failure fallback")
	}
	outcome, err := IntegrateExpr("x^3*sqrt(a+b*x^3+c*x^6)", "x", DefaultIntegrateOptions())
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr: %v %v", outcome, err)
	}
	if outcome.Status != IntegrationStatusSuccess || outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
		t.Fatalf("status/semantics = %s/%s, want success/certified_special_function", outcome.Status, outcome.Semantics)
	}
	c := outcome.Certificate
	if c == nil || c.Engine != "service-postcore-special-function" || c.Method != "appell-f1-trinomial" || !c.Verified {
		t.Fatalf("certificate = %+v", c)
	}
	if c.Verification == nil || !c.Verification.Valid || c.Verification.IsSkipped() {
		t.Fatalf("certificate verification = %+v", c.Verification)
	}
	for _, want := range []string{"NOT a proof that no elementary antiderivative exists", "eq 16.13.1", "Thm 1", "4*a*c"} {
		if !strings.Contains(c.Reason, want) {
			t.Errorf("certificate reason lacks %q: %q", want, c.Reason)
		}
	}
}

// Elementary members of the family (s an integer: the pullback w = x^n is a quadratic radical) are
// found by the earlier routes; the F1 fallback never preempts them.
func TestAppellF1TrinomialSdga8_ElementaryMembersAreNotPreempted(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the whole exact pipeline")
	}
	for _, integrand := range []string{
		"x*sqrt(a+b*x^2+c*x^4)",
		"x^2/sqrt(1+x^3+x^6)",
		"x^5*sqrt(1+x^3+x^6)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c"})
			if err != nil {
				t.Fatalf("IntegrateStringWithParams error: %v", err)
			}
			if strings.Contains(got, "AppellF1(") || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("elementary integral %q: got %q", integrand, got)
			}
		})
	}
}
