package polynomial

import (
	"strings"
	"testing"
)

// RUBI 1.1.1.3 rows 3169-3178: C*(a+b*x)^m*(c+d*x)^n*(e+f*x)^p, three distinct linear bases on a
// curve of positive genus. Row 3169 hung the batch-03 run for over 14 minutes: the parameter affine
// descent re-descended its own image without end (TestParameterAffineDescentTerminates). With the
// descent bounded the rows fell through to "Undecided"; the three-linear Appell F1 candidate now
// answers them, certified by complex AD, and a 1% tampering is rejected (Ferratica-cetwy).
func TestAppellF1ThreeLinearRubiFamily(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	rows := []struct{ integrand, rubi string }{
		{"(a+b*x)^(4/3)/((e+f*x)*sqrt(c+d*x))", "3/7*(a+b*x)^(7/3)*AppellF1(7/3,1/2,1,10/3,-d*(a+b*x)/(b*c-a*d),-f*(a+b*x)/(b*e-a*f))*sqrt(b*(c+d*x)/(b*c-a*d))/((b*e-a*f)*sqrt(c+d*x))"},
		{"(c+d*x)^(2/5)*(e+f*x)^(3/5)/sqrt(a+b*x)", "2*(c+d*x)^(2/5)*(e+f*x)^(3/5)*AppellF1(1/2,-2/5,-3/5,3/2,-d*(a+b*x)/(b*c-a*d),-f*(a+b*x)/(b*e-a*f))*sqrt(a+b*x)/(b*(b*(c+d*x)/(b*c-a*d))^(2/5)*(b*(e+f*x)/(b*e-a*f))^(3/5))"},
		{"(a+b*x)^(1/2)*(c+d*x)^(1/3)/(e+f*x)", "2/3*(a+b*x)^(3/2)*(c+d*x)^(1/3)*AppellF1(3/2,-1/3,1,5/2,-d*(a+b*x)/(b*c-a*d),-f*(a+b*x)/(b*e-a*f))/((b*e-a*f)*(b*(c+d*x)/(b*c-a*d))^(1/3))"},
		{"(a+b*x)^(1/3)*(c+d*x)^(1/2)/(e+f*x)", "3/4*(a+b*x)^(4/3)*AppellF1(4/3,-1/2,1,7/3,-d*(a+b*x)/(b*c-a*d),-f*(a+b*x)/(b*e-a*f))*sqrt(c+d*x)/((b*e-a*f)*sqrt(b*(c+d*x)/(b*c-a*d)))"},
		{"(a+b*x)^(1/2)*(c+d*x)^(1/3)*(e+f*x)^(1/4)", "2/3*(a+b*x)^(3/2)*(c+d*x)^(1/3)*(e+f*x)^(1/4)*AppellF1(3/2,-1/3,-1/4,5/2,-d*(a+b*x)/(b*c-a*d),-f*(a+b*x)/(b*e-a*f))/(b*(b*(c+d*x)/(b*c-a*d))^(1/3)*(b*(e+f*x)/(b*e-a*f))^(1/4))"},
		{"(a+b*x)^(1/3)*(c+d*x)^(1/2)*(e+f*x)^(1/4)", "3/4*(a+b*x)^(4/3)*(e+f*x)^(1/4)*AppellF1(4/3,-1/2,-1/4,7/3,-d*(a+b*x)/(b*c-a*d),-f*(a+b*x)/(b*e-a*f))*sqrt(c+d*x)/(b*(b*(e+f*x)/(b*e-a*f))^(1/4)*sqrt(b*(c+d*x)/(b*c-a*d)))"},
	}
	answers := make([]string, len(rows))
	for i, row := range rows {
		answers[i] = requireThreeLinearAppellAnswer(t, row.integrand, params)
		if !RubiResultEquivalent(row.integrand, "x", answers[i], row.rubi) {
			t.Fatalf("%s: harness comparison failed: %s", row.integrand, answers[i])
		}
	}
	// Row 3169 is RUBI's answer term for term: the integer exponent -1 makes the prefactor of e+f*x
	// the constant b/(b*e-a*f), and the b of dx = du/b cancels against it.
	if got := answers[0]; strings.Contains(got, "*b*AppellF1") || !strings.Contains(got, "AppellF1(7/3,") {
		t.Fatalf("row 3169 not in RUBI's form: %s", got)
	}
}

// Variations of the family: numeric coefficients (a rational b folds into the constant), integer
// exponents of either sign on a non-chosen base (their prefactor is the exact constant
// ((b*c-a*d)/b)^k), and a symbolic exponent. The pipeline answers the symbolic row by an earlier
// route, so the candidate is checked on it directly; its certificate is the same complex-AD check.
func TestAppellF1ThreeLinearVariations(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"(2*x+5)^(3/4)*(x-1)^(1/3)*(4-3*x)^(1/2)", nil},
		{"(a+b*x)^(2/3)/((e+f*x)^2*sqrt(c+d*x))", []string{"a", "b", "c", "d", "e", "f"}},
		{"(a+b*x)^(1/3)*(c+d*x)^2*sqrt(e+f*x)", []string{"a", "b", "c", "d", "e", "f"}},
	} {
		requireThreeLinearAppellAnswer(t, tc.integrand, tc.params)
	}
	symbolic := "(a+b*x)^m*sqrt(c+d*x)/(g+h*x)"
	got, ok := appellF1ThreeLinearCandidate(mustParseForTest(t, symbolic), "x")
	if !ok || !strings.Contains(got, "AppellF1(") {
		t.Fatalf("%s: expected a certified Appell F1 answer, got %q", symbolic, got)
	}
	if !RubiResultEquivalent(symbolic, "x", got, "0") || RubiResultEquivalent(symbolic, "x", "(101/100)*("+got+")", "0") {
		t.Fatalf("%s: harness certificate or tamper check failed: %s", symbolic, got)
	}
}

// requireThreeLinearAppellAnswer integrates through the public pipeline and requires the
// three-linear Appell F1 certificate, a harness certificate, and a rejected 1% tampering.
func requireThreeLinearAppellAnswer(t *testing.T, integrand string, params []string) string {
	t.Helper()
	out, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if out.Certificate == nil || out.Certificate.Method != "appell-f1-three-linear" {
		t.Fatalf("%s: expected the three-linear Appell F1 route, got %q (%+v)", integrand, out.Formatted, out.Certificate)
	}
	if out.Semantics != IntegrationSemanticCertifiedSpecialFunction || !out.Certificate.Verified {
		t.Fatalf("%s: semantics %q verified=%v", integrand, out.Semantics, out.Certificate.Verified)
	}
	got := out.Formatted
	if !RubiResultEquivalent(integrand, "x", got, "0") {
		t.Fatalf("%s: answer not certified by the harness: %s", integrand, got)
	}
	if RubiResultEquivalent(integrand, "x", "(101/100)*("+got+")", "0") {
		t.Fatalf("%s: tampered answer must not certify", integrand)
	}
	return got
}

// The matcher takes exactly three distinct linear bases with some non-integer exponent, merges a
// repeated base, and declines everything else; proportional bases (b*c-a*d = 0) are declined by
// the degeneracy guard.
func TestAppellF1ThreeLinearMatcher(t *testing.T) {
	for _, in := range []string{
		"(a+b*x)^(1/3)*(c+d*x)^(1/2)",                       // two bases
		"(a+b*x)^(1/3)*(c+d*x)^(1/2)*(e+f*x)^(1/4)/(g+h*x)", // four bases
		"(a+b*x)^2/((c+d*x)*(e+f*x))",                       // rational
		"sqrt(a+b*x+c*x^2)*(d+e*x)*(f+g*x)^(1/3)",           // a quadratic base
		"exp(x)*(a+b*x)^(1/3)*(c+d*x)^(1/2)/(e+f*x)",        // transcendental
	} {
		if _, ok := matchThreeLinearIntegrand(mustParseForTest(t, in), "x"); ok {
			t.Fatalf("%s: expected the matcher to decline", in)
		}
	}
	m, ok := matchThreeLinearIntegrand(mustParseForTest(t, "(a+b*x)^(1/3)*(a+b*x)*sqrt(c+d*x)/(e+f*x)"), "x")
	if !ok {
		t.Fatal("repeated base: expected a match")
	}
	if c, isConst := m.exps[0].constant(); !isConst || c.RatString() != "4/3" {
		t.Fatalf("repeated base: exponent %v, want 4/3", m.exps[0].expr())
	}
	if i, ok := m.chooseBase(); !ok || i != 0 {
		t.Fatalf("u must be the first non-integer base, got %d", i)
	}
	// A bare power of x is a linear base with a = 0.
	if _, ok := matchThreeLinearIntegrand(mustParseForTest(t, "x^(1/3)*sqrt(c+d*x)/(e+f*x)"), "x"); !ok {
		t.Fatal("bare x: expected a match")
	}
	if res, ok := appellF1ThreeLinearCandidate(mustParseForTest(t, "(1+x)^(1/3)*(2+2*x)^(1/2)/(3+x)"), "x"); ok {
		t.Fatalf("proportional bases must be declined, got %s", res)
	}
}

// The affine descent terminates: it never runs on its own image, and it compresses radicands only
// under the shift that makes the parametric linear factor the monomial u. Before, for
// (a+b*x)^(4/3)/((g+h*x)*sqrt(c+d*x)) it chose x = (a/b)*u (one compressed radicand, the pole
// g+(a*h/b)*u still parametric), and the image's last-resort descent did the same again with
// fresh parameters at every level (Ferratica-cetwy).
func TestParameterAffineDescentTerminates(t *testing.T) {
	for _, in := range []string{
		"(a+b*x)^(4/3)/((g+h*x)*sqrt(c+d*x))",
		"(a+b*x)^(1/3)*sqrt(c+d*x)/(g+h*x)",
		"(a+b*x)^(1/2)*(c+d*x)^(1/3)/(g+h*x)^2",
	} {
		expr := mustParseForTest(t, in)
		rads, ok := collectAffineDescentRadicands(expr, "x")
		if !ok || len(rads) != 2 {
			t.Fatalf("%s: radicands ok=%v n=%d", in, ok, len(rads))
		}
		linear := collectAffineDescentLinearFactors(expr, "x", false)
		if len(linear) != 1 {
			t.Fatalf("%s: linear factors %d", in, len(linear))
		}
		cand, ok := chooseAffineDescent(rads, linear, "u")
		if !ok {
			t.Fatalf("%s: expected the shift candidate", in)
		}
		if cand.lambda.String() != "1 / h" || cand.mu.String() != "-g / h" || cand.nCompress != 2 {
			t.Fatalf("%s: candidate lambda=%v mu=%v nCompress=%d, want the shift x = (u-g)/h with both radicands compressed",
				in, cand.lambda, cand.mu, cand.nCompress)
		}
	}
	// Without a parametric linear factor nothing may be compressed, and two parametric linear
	// radicands have no common rationalizing substitution: no candidate.
	expr := mustParseForTest(t, "(a+b*x)^(1/3)*sqrt(c+d*x)")
	rads, ok := collectAffineDescentRadicands(expr, "x")
	if !ok {
		t.Fatal("radicands")
	}
	if cand, ok := chooseAffineDescent(rads, nil, "u"); ok {
		t.Fatalf("expected no candidate, got lambda=%v mu=%v", cand.lambda, cand.mu)
	}
	// A descent image is never descended again: the fourth-root family row is answered by the
	// route at the top level and declined when marked as an image.
	row := mustParseForTest(t, "(2+f*x)^(1/2)*(12-3*f^2*x^2)^(1/4)")
	opts := DefaultIntegrateOptions()
	opts.Params = []string{"f"}
	if _, ok := tryIntegrateParameterAffineDescent(row, "x", opts); !ok {
		t.Fatal("the fourth-root row must be answered at the top level")
	}
	image := DefaultIntegrateOptions()
	image.Params = []string{"f"}
	image.affineDescentImage = true
	if res, ok := tryIntegrateParameterAffineDescent(row, "x", image); ok {
		t.Fatalf("a descent image must not be descended again, got %s", res)
	}
}
