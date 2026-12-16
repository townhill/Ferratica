package polynomial

import (
	"math/big"
	"sort"
	"strings"
	"testing"

	"ferratica/ast"
)

// Tests of the RootOf generator (Ferratica-mjcof): validation of the call, the branch
// selector, irreducibility over Q(x), the field builder's generator and derivation, and the exact
// answer certificate.

func rootOfCallForTest(t *testing.T, text string) *ast.CallExpr {
	t.Helper()
	c, ok := mustParse(t, text).(*ast.CallExpr)
	if !ok || !isRootOfCall(c) {
		t.Fatalf("%s does not parse to a RootOf call", text)
	}
	return c
}

func TestRootOfGeneratorRejectsInvalidCalls(t *testing.T) {
	cases := []struct {
		name, call, want string
	}{
		{"three roots in the interval", "RootOf(y^3-y-x,y,0,-2,2)", "has 3 distinct real roots in (-2, 2)"},
		{"no root in the interval", "RootOf(y^3-y-x,y,0,2,3)", "has no real root in (2, 3)"},
		{"singular point", "RootOf(y^2-x,y,0,-1,1)", "is a multiple root"},
		{"branch point of a cubic", "RootOf(y^3-x,y,0,-1,1)", "is a multiple root"},
		{"reducible without a selector", "RootOf(y^2-x^2,y)", "y^2-x^2 is reducible over Q(x): y^2-x^2 = (y+x)*(y-x)"},
		{"reducible quartic without a selector", "RootOf(y^4-x^2,y)", "is reducible over Q(x)"},
		{"no bound symbol in P", "RootOf(x,y)", "does not involve the bound symbol y"},
		{"zero polynomial", "RootOf(0,y)", "the polynomial is zero"},
		{"bound symbol is the variable", "RootOf(y^5+y-x,x)", "must differ from the integration variable x"},
		{"bound symbol is not a symbol", "RootOf(y^5+y-x,2)", "must be the bound symbol"},
		{"reserved bound symbol", "RootOf(pi^2-x,pi)", "reserved constant name"},
		{"parameter in P", "RootOf(y^5+y-a*x,y)", "the symbol a is not allowed here"},
		{"transcendental function in P", "RootOf(y^2-exp(x),y)", "exp(...) is not a polynomial"},
		{"nested RootOf", "RootOf(y^2-RootOf(z^3-x,z),y)", "RootOf(...) is not a polynomial"},
		{"fractional exponent", "RootOf(y^(1/2)-x,y)", "is not a natural number"},
		{"division by a polynomial", "RootOf(y-1/x,y)", "which is not a rational number"},
		{"algebraic number", "RootOf(y^2-2,y,0,1,2)", "algebraic-number generators are not supported"},
		{"wrong argument count", "RootOf(y^5+y-x,y,0)", "got 3 argument(s)"},
		{"empty interval", "RootOf(y^3-y-x,y,0,1,-1)", "is empty: a branch selector needs a < b"},
		{"endpoint is a root", "RootOf(y^3-y-x,y,0,1,2)", "the endpoint 1 of the isolating interval is itself a root"},
		{"leading coefficient vanishes", "RootOf(x*y^2-1,y,0,-1,1)", "the leading coefficient of the polynomial in y vanishes at x = 0"},
		{"symbolic selector", "RootOf(y^5+y-x,y,0,-1/2,b)", "needs rational numbers x0, a, b"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := parseRootOfGenerator(rootOfCallForTest(t, tc.call), "x")
			if err == nil {
				t.Fatalf("%s was accepted, want an error containing %q", tc.call, tc.want)
			}
			if !strings.Contains(err.Error(), tc.want) || !strings.HasPrefix(err.Error(), "RootOf: ") {
				t.Fatalf("%s: error %q does not contain %q", tc.call, err.Error(), tc.want)
			}
		})
	}
}

func TestRootOfGeneratorMinimalPolynomialAndSelector(t *testing.T) {
	cases := []struct {
		name, call  string
		wantMinimal string // minimal polynomial over Q(x), normalized
		wantValue   string // the rational function, for a generator of degree 1
		wantNote    string
		wantArgText string
	}{
		{name: "irreducible quintic", call: "RootOf(y^5+y-x,y)", wantMinimal: "y^5+y-x", wantArgText: "y^5+y-x,y"},
		{name: "quintic with selector", call: "RootOf(y^5+y-x,y,0,-1/2,1/2)", wantMinimal: "y^5+y-x", wantArgText: "y^5+y-x,y,0,-1/2,1/2"},
		{name: "cubic, lower branch", call: "RootOf(y^3-y-x,y,0,-3/2,-1/2)", wantMinimal: "y^3-y-x", wantArgText: "y^3-y-x,y,0,-3/2,-1/2"},
		{name: "cubic, upper branch", call: "RootOf(y^3-y-x,y,0,1/2,3/2)", wantMinimal: "y^3-y-x", wantArgText: "y^3-y-x,y,0,1/2,3/2"},
		{name: "irreducible over Q(x) but not absolutely", call: "RootOf(y^2-2*x^2,y)", wantMinimal: "y^2-2*x^2"},
		{name: "rational scaling", call: "RootOf(2*y^2-2*x,y)", wantMinimal: "y^2-x"},
		{name: "content removed", call: "RootOf(x*y^2-x^2,y)", wantMinimal: "y^2-x", wantNote: "removed the content x"},
		{name: "reducible, selector on y-x", call: "RootOf(y^2-x^2,y,1,1/2,3/2)", wantMinimal: "y-x", wantValue: "x",
			wantNote: "the selector point lies on the irreducible factor y-x"},
		{name: "reducible, selector on y+x", call: "RootOf(y^2-x^2,y,1,-3/2,-1/2)", wantMinimal: "y+x", wantValue: "-x",
			wantNote: "the selector point lies on the irreducible factor y+x"},
		{name: "reducible cubic, selector on y^2-x", call: "RootOf(y^3-y^2-x*y+x,y,4,3/2,5/2)", wantMinimal: "y^2-x",
			wantNote: "the selector point lies on the irreducible factor y^2-x"},
		{name: "reducible cubic, selector on y-1", call: "RootOf(y^3-y^2-x*y+x,y,4,1/2,3/2)", wantMinimal: "y-1", wantValue: "1"},
		{name: "linear", call: "RootOf(2*y-x,y)", wantMinimal: "y-1/2*x", wantValue: "(1/2)*x"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			gen, err := parseRootOfGenerator(rootOfCallForTest(t, tc.call), "x")
			if err != nil {
				t.Fatalf("%s: %v", tc.call, err)
			}
			if got := gen.minimal.format("x", gen.bound); got != tc.wantMinimal {
				t.Errorf("%s: minimal polynomial %q, want %q", tc.call, got, tc.wantMinimal)
			}
			if tc.wantValue != "" {
				if !gen.isRational() {
					t.Fatalf("%s: want a rational generator", tc.call)
				}
				want := mustBuildRationalForRootOfTest(t, tc.wantValue)
				if !gen.rationalValue().Sub(want).Simplify().IsZero() {
					t.Errorf("%s: value %s, want %s", tc.call, gen.rationalValue(), tc.wantValue)
				}
			} else if gen.isRational() {
				t.Errorf("%s: unexpectedly rational", tc.call)
			}
			if tc.wantNote != "" && !strings.Contains(strings.Join(gen.notes, "\n"), tc.wantNote) {
				t.Errorf("%s: notes %q do not contain %q", tc.call, gen.notes, tc.wantNote)
			}
			if tc.wantArgText != "" && gen.argText != tc.wantArgText {
				t.Errorf("%s: argText %q, want %q", tc.call, gen.argText, tc.wantArgText)
			}
		})
	}
}

func mustBuildRationalForRootOfTest(t *testing.T, text string) *RationalFunc {
	t.Helper()
	rf, err := NewFieldBuilder("x").Build(mustParse(t, text))
	if err != nil {
		t.Fatalf("build %s: %v", text, err)
	}
	return rf
}

func TestRootOfBoundSymbolIsNotAParameter(t *testing.T) {
	cases := map[string][]string{
		"RootOf(y^5+y-x,y)":               {},
		"a*RootOf(y^5+y-x,y)":             {"a"},
		"RootOf(y^5+y-x,y,0,-1/2,1/2)*b":  {"b"},
		"RootOf(z^2-x,z)+RootOf(w^3-x,w)": {},
	}
	for expr, want := range cases {
		got := extractSymbolicParams(mustParse(t, expr), "x")
		sort.Strings(got)
		if strings.Join(got, ",") != strings.Join(want, ",") {
			t.Errorf("%s: parameters %v, want %v", expr, got, want)
		}
	}
}

func TestRootOfFieldBuilderGenerator(t *testing.T) {
	t.Run("equal generators share one extension", func(t *testing.T) {
		fb := NewFieldBuilder("x")
		if _, err := fb.Build(mustParse(t, "RootOf(y^5+y-x,y) + RootOf(z^5+z-x,z) + RootOf(2*y^5+2*y-2*x,y)")); err != nil {
			t.Fatal(err)
		}
		if got := len(fb.rootOfGeneratorVars()); got != 1 || len(fb.Field.Extensions) != 1 {
			t.Fatalf("want one RootOf generator, got %d of %d extensions", got, len(fb.Field.Extensions))
		}
		if err := fb.rootOfOnlyGeneratorError(); err != nil {
			t.Fatal(err)
		}
	})
	t.Run("two branches are refused", func(t *testing.T) {
		_, err := NewFieldBuilder("x").Build(mustParse(t, "RootOf(y^5+y-x,y) + RootOf(y^5+y-x,y,0,-1/2,1/2)"))
		if err == nil || !strings.Contains(err.Error(), "cannot share the field with another algebraic generator") {
			t.Fatalf("want the tower error, got %v", err)
		}
	})
	// A RootOf generator of y^2 - x is an unspecified root of y^2 = x, not the principal sqrt(x): the
	// radical-reuse searches must not identify the two.
	for _, expr := range []string{"RootOf(y^2-x,y)*sqrt(x)", "sqrt(x)*RootOf(y^2-x,y)", "RootOf(y^2-x,y)*x^(1/4)"} {
		t.Run("not merged with a radical: "+expr, func(t *testing.T) {
			fb := NewFieldBuilder("x")
			_, err := fb.Build(mustParse(t, expr))
			if err == nil {
				if len(fb.Field.Extensions) < 2 {
					t.Fatalf("%s: the radical was merged into the RootOf generator", expr)
				}
				err = fb.rootOfOnlyGeneratorError()
			}
			if err == nil {
				t.Fatalf("%s: want an error", expr)
			}
		})
	}
	t.Run("derivation is -P_x/P_y", func(t *testing.T) {
		fb := NewFieldBuilder("x")
		y, err := fb.Build(mustParse(t, "RootOf(y^3-y-x,y,0,1/2,3/2)"))
		if err != nil {
			t.Fatal(err)
		}
		fb.Field.SyncDerivationFromExtensions()
		dy := fb.Field.DerivOp.DerivRationalFunc(y)
		// Dy*(3y^2 - 1) = 1 in Q(x)[y]/(y^3 - y - x).
		one := NewRationalConst(big.NewRat(1, 1))
		three := NewRationalConst(big.NewRat(3, 1))
		check := dy.Mul(three.Mul(y).Mul(y).Sub(one)).Sub(one)
		if cert := CertifyZeroInField(check, fb.Field); cert.Status != ZeroInFieldZero {
			t.Fatalf("Dy*(3y^2-1) - 1 is not certified zero: %s", cert.Reason)
		}
	})
}

func TestDifferentiateStringRootOf(t *testing.T) {
	cases := map[string]string{
		"RootOf(y^5+y-x,y)":           "1/(5*RootOf(y^5 + y - x, y)^4 + 1)",
		"RootOf(y^3-y-x,y,0,1/2,3/2)": "1/(3*RootOf(y^3 - y - x, y, 0, 1/2, 3/2)^2 - 1)",
	}
	for expr, want := range cases {
		got, err := DifferentiateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if got != want {
			t.Errorf("d/dx %s = %q, want %q", expr, got, want)
		}
	}
}

// The numeric and complex-AD verifiers cannot evaluate RootOf: on a correct or a wrong answer they
// must decline (skip or inconclusive), never certify and never refute. The exact verifiers certify the
// correct answer only, and the wrong one is inconclusive, not refuted.
func TestRootOfAnswerVerifiers(t *testing.T) {
	const integrand = "RootOf(y^5+y-x,y)"
	correct := "(-1/3)*RootOf(y^5 + y - x, y)^2 + (5/6)*x*RootOf(y^5 + y - x, y)"
	wrong := "(-1/3)*RootOf(y^5 + y - x, y)^2 + (7/6)*x*RootOf(y^5 + y - x, y)"
	for _, ans := range []string{correct, wrong} {
		if v := verifyHypergeometricAnswerByComplexAD(integrand, ans, "x"); v.Certifies() || v.Refuted() {
			t.Errorf("complex AD decided %q: %s", ans, v.Details)
		}
		if refuted, detail := preExactIndependentRefutationLimits(integrand, ans, "x", nil, preExactVetoLimits); refuted {
			t.Errorf("pre-exact refuter refuted %q: %s", ans, detail)
		}
		if v := verifyRenderedAnswerNumeric(integrand, ans, "x"); v != renderedDecline {
			t.Errorf("rendered numeric verifier returned %v on %q, want Decline", v, ans)
		}
	}
	if v := verifyRootOfAnswerExactly(mustParse(t, integrand), correct, "x", nil); !v.Certifies() {
		t.Errorf("exact RootOf certificate rejected the correct answer: %s", v.Details)
	}
	if v := VerifyByDifferentiation(integrand, correct, "x"); !v.Certifies() {
		t.Errorf("VerifyByDifferentiation rejected the correct answer: %s", v.Details)
	}
	if v := verifyRootOfAnswerExactly(mustParse(t, integrand), wrong, "x", nil); v.Certifies() || v.Refuted() {
		t.Errorf("exact RootOf certificate decided the wrong answer: %s", v.Details)
	}
	if v := VerifyByDifferentiation(integrand, wrong, "x"); v.Certifies() {
		t.Errorf("VerifyByDifferentiation certified the wrong answer: %s", v.Details)
	}
	// A renamed bound symbol is the same generator; another branch, or no branch, is not.
	branch := "RootOf(y^3-y-x,y,0,1/2,3/2)"
	same := "(1/4)*RootOf(z^3 - z - x, z, 0, 1/2, 3/2)^2 + (3/4)*x*RootOf(z^3 - z - x, z, 0, 1/2, 3/2)"
	other := "(1/4)*RootOf(y^3 - y - x, y, 0, -3/2, -1/2)^2 + (3/4)*x*RootOf(y^3 - y - x, y, 0, -3/2, -1/2)"
	unselected := "(1/4)*RootOf(y^3 - y - x, y)^2 + (3/4)*x*RootOf(y^3 - y - x, y)"
	if v := verifyRootOfAnswerExactly(mustParse(t, branch), same, "x", nil); !v.Certifies() {
		t.Errorf("renamed bound symbol not certified: %s", v.Details)
	}
	for _, ans := range []string{other, unselected} {
		if v := verifyRootOfAnswerExactly(mustParse(t, branch), ans, "x", nil); v.Certifies() || v.Refuted() {
			t.Errorf("an answer on another branch was decided: %s / %s", ans, v.Details)
		}
		if v := VerifyByDifferentiation(branch, ans, "x"); v.Certifies() {
			t.Errorf("VerifyByDifferentiation certified an answer on another branch: %s", ans)
		}
	}
}

// End-to-end through IntegrateString: every printed answer is the exact text, and it re-parses to the
// integrand's generator and differentiates back to the integrand exactly.
func TestIntegrateStringRootOf(t *testing.T) {
	cases := []struct {
		expr, want string
	}{
		{"RootOf(y^5+y-x,y)", "(-1/3)*RootOf(y^5 + y - x, y)^2 + (5/6)*x*RootOf(y^5 + y - x, y)"},
		{"RootOf(y^5+y-x,y,0,-1/2,1/2)", "(-1/3)*RootOf(y^5 + y - x, y, 0, -1/2, 1/2)^2 + (5/6)*x*RootOf(y^5 + y - x, y, 0, -1/2, 1/2)"},
		{"RootOf(y^3-y-x,y,0,-3/2,-1/2)", "(1/4)*RootOf(y^3 - y - x, y, 0, -3/2, -1/2)^2 + (3/4)*x*RootOf(y^3 - y - x, y, 0, -3/2, -1/2)"},
		{"RootOf(y^3-y-x,y,0,1/2,3/2)", "(1/4)*RootOf(y^3 - y - x, y, 0, 1/2, 3/2)^2 + (3/4)*x*RootOf(y^3 - y - x, y, 0, 1/2, 3/2)"},
		{"x*RootOf(y^5+y-x,y)", "(-16/231)*RootOf(y^5 + y - x, y)^3 + (-4/77)*x*RootOf(y^5 + y - x, y)^2 + (5/11)*x^2*RootOf(y^5 + y - x, y)"},
		{"1/RootOf(y^5+y-x,y)", "(5/4)*RootOf(y^5 + y - x, y)^4 + log(RootOf(y^5 + y - x, y))"},
		{"RootOf(y^2-2*x^2,y)", "(1/2)*x*RootOf(y^2 - 2*x^2, y)"},
		{"RootOf(y^2-x,y)", "(2/3)*x*RootOf(y^2 - x, y)"},
		{"RootOf(y^4-x,y)/x", "4*RootOf(y^4 - x, y)"},
		{"a*RootOf(y^5+y-x,y)", "(-1/3)*a*RootOf(y^5 + y - x, y)^2 + (5/6)*x*a*RootOf(y^5 + y - x, y)"},
		{"RootOf(y^2-x^2,y,1,1/2,3/2)", "(1/2)*x^2"},
		{"RootOf(2*y-x,y)", "(1/4)*x^2"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if got != tc.want {
				t.Fatalf("∫ %s dx = %q, want %q", tc.expr, got, tc.want)
			}
			if !strings.Contains(got, "RootOf") {
				return
			}
			params := extractSymbolicParams(mustParse(t, tc.expr), "x")
			if v := verifyRootOfAnswerExactly(mustParse(t, tc.expr), got, "x", params); !v.Certifies() {
				t.Fatalf("the printed answer %q is not certified when read back: %s", got, v.Details)
			}
		})
	}
}

func TestIntegrateStringRootOfRejections(t *testing.T) {
	cases := []struct {
		expr, want string
	}{
		{"RootOf(y^3-y-x,y,0,-2,2)", "has 3 distinct real roots in (-2, 2)"},
		{"RootOf(y^3-y-x,y,0,2,3)", "has no real root in (2, 3)"},
		{"RootOf(y^2-x,y,0,-1,1)", "is a multiple root"},
		{"RootOf(y^2-x^2,y)", "y^2-x^2 = (y+x)*(y-x)"},
		{"RootOf(x,y)", "does not involve the bound symbol y"},
		{"y*RootOf(y^5+y-x,y)", "the bound symbol y of RootOf also occurs outside it"},
		{"exp(x)*RootOf(y^2-x,y)", "may contain only rational functions of x and that generator"},
		{"RootOf(y^2-x,y)*sqrt(x)", "cannot share the field with another algebraic generator"},
		{"RootOf(y^5+y-x,y,0,-1/2,1/2)+RootOf(y^5+y-x,y)", "cannot share the field with another algebraic generator"},
		{"RootOf(y^5+y-a*x,y)", "the symbol a is not allowed here"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err == nil {
				t.Fatalf("%s: want an error containing %q, got the answer %q", tc.expr, tc.want, got)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("%s: error %q does not contain %q", tc.expr, err.Error(), tc.want)
			}
		})
	}
}

// Non-elementary verdicts come only from the algebraic core's certificates; a declined elementary
// integral must never read as non-elementary.
func TestIntegrateExprRootOfVerdicts(t *testing.T) {
	// ∫ y dx and ∫ dx/y on y^2 = x^3 + 1: a nonzero first/second-kind class on a genus-1 curve.
	for _, expr := range []string{"RootOf(y^2-x^3-1,y)", "1/RootOf(y^2-x^3-1,y)"} {
		outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if outcome.Formatted != nonElementaryIntegralSentinel || outcome.Status == IntegrationStatusSuccess ||
			outcome.Status == IntegrationStatusUnsupported || outcome.Certificate == nil ||
			!strings.HasPrefix(outcome.Certificate.Reason, "certified non-elementary") {
			t.Errorf("%s: status %v, semantics %v, text %q: want the core's certified non-elementary verdict",
				expr, outcome.Status, outcome.Semantics, outcome.Formatted)
		}
	}
	// ∫ y/x dx with y^5 + y = x is elementary (x = y^5 + y gives ∫ (5 - 4/(y^4+1)) dy): never called
	// non-elementary. It is answered since Ferratica-10zte
	// (TestIntegrateStringRootOfWithNumericConstants).
	outcome, err := IntegrateExpr("RootOf(y^5+y-x,y)/x", "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatal(err)
	}
	if outcome.Status == IntegrationStatusNonElementary || outcome.Formatted == nonElementaryIntegralSentinel {
		t.Fatalf("an elementary integral was reported non-elementary: %q", outcome.Formatted)
	}
}
