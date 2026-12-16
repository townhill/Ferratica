package polynomial

import (
	"strings"
	"testing"
)

// Tests of algebraic numbers beside a RootOf generator (Ferratica-10zte). The core integrated
// y/x on y^5 + y = x and y/(x^2+1) on y^2 = x correctly, but the printed answers carry (-1)^(1/4),
// sqrt(-1) or sqrt(2), and reading them back refused every second algebraic generator, so both
// integrals were Undecided. Numeric constants are now admitted when P is absolutely irreducible
// (Trager Ch.3 Thm 3.4 p.259, Lemma 3.2 p.258; builder_rootof.go header), and only then.

// rootOfBuildOrIsolationError builds expr and returns the build error, else the isolation error.
func rootOfBuildOrIsolationError(t *testing.T, expr string, params ...string) (*FieldBuilder, error) {
	t.Helper()
	fb := NewFieldBuilderWithParams("x", params)
	if _, err := fb.Build(mustParse(t, expr)); err != nil {
		return fb, err
	}
	return fb, fb.rootOfAlgebraicIsolationError()
}

func TestRootOfBesideNumericConstants(t *testing.T) {
	// P absolutely irreducible: a numeric constant may come before or after the generator, as a tower
	// generator (sqrt(2), (-1)^(1/4), 2^(1/3)) or as a member of Const(K) (the imaginary unit).
	admitted := []struct {
		expr      string
		constants int
	}{
		{"sqrt(2)*RootOf(y^5+y-x,y)", 1},
		{"RootOf(y^5+y-x,y)*sqrt(2)", 1},
		{"RootOf(y^5+y-x,y)*(-1)^(1/4) + sqrt(-1)", 1}, // sqrt(-1) is ((-1)^(1/4))^2
		{"RootOf(y^2-x,y)*sqrt(-1)", 1},
		{"2^(1/3)*RootOf(y^3-x,y) + sqrt(3)", 2},
		{"RootOf(y^2-x^3-1,y,2,2,4)*sqrt(5)", 1},
	}
	for _, tc := range admitted {
		t.Run("admitted: "+tc.expr, func(t *testing.T) {
			fb, err := rootOfBuildOrIsolationError(t, tc.expr)
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if got := fb.rootOfCompanionConstantVars(); len(got) != tc.constants {
				t.Fatalf("%s: constants %v, want %d", tc.expr, got, tc.constants)
			}
		})
	}

	// P irreducible over Q(x) but split over a number field: y^2 - 2x^2 = (y - sqrt(2)x)(y + sqrt(2)x),
	// y^2 + x^2 = (y - ix)(y + ix), y^4 - 2x^4 over Q(2^(1/4), i). A constant before the generator is
	// refused by buildRootOf, one after it by the isolation check, both naming the certificate.
	for _, expr := range []string{
		"sqrt(2)*RootOf(y^2-2*x^2,y)",
		"RootOf(y^2-2*x^2,y)*sqrt(2)",
		"RootOf(y^2+x^2,y)*sqrt(-1)",
		"sqrt(-1)*RootOf(y^2+x^2,y)",
		"RootOf(y^4-2*x^4,y)*sqrt(3)",
		"RootOf(y^2-2*x^2,y,1,1,2)*sqrt(7)",
	} {
		t.Run("not absolutely irreducible: "+expr, func(t *testing.T) {
			_, err := rootOfBuildOrIsolationError(t, expr)
			if err == nil || !strings.Contains(err.Error(), "absolutely irreducible") {
				t.Fatalf("%s: want the absolute-irreducibility refusal, got %v", expr, err)
			}
		})
	}

	// The memoized certificate is keyed on P as spelled, so a refusal quotes the caller's own bound
	// name even after the same curve was refused under another name.
	if _, err := rootOfBuildOrIsolationError(t, "sqrt(2)*RootOf(y^2-2*x^2,y)"); err == nil {
		t.Fatalf("sqrt(2)*RootOf(y^2-2*x^2,y): want a refusal")
	}
	if _, err := rootOfBuildOrIsolationError(t, "sqrt(2)*RootOf(z^2-2*x^2,z)"); err == nil ||
		!strings.Contains(err.Error(), "z^2") || strings.Contains(err.Error(), "y^2") {
		t.Fatalf("sqrt(2)*RootOf(z^2-2*x^2,z): want a refusal quoting z only, got %v", err)
	}

	// Without constants such a P is still a field over Q(x) and is accepted as before.
	if _, err := rootOfBuildOrIsolationError(t, "RootOf(y^2-2*x^2,y)/x"); err != nil {
		t.Fatalf("RootOf(y^2-2*x^2,y)/x alone: %v", err)
	}

	// An algebraic generator that is not a numeric constant is still refused, whatever P is.
	refused := []struct {
		expr   string
		params []string
	}{
		{"RootOf(y^2-x,y)*sqrt(x)", nil},
		{"sqrt(x+1)*RootOf(y^5+y-x,y)", nil},
		{"RootOf(y^5+y-x,y)*(x^2+1)^(1/3)", nil},
		{"RootOf(y^5+y-x,y)*sqrt(a)", []string{"a"}},
		{"RootOf(y^5+y-x,y)*RootOf(y^3+y-x,y)", nil},
	}
	for _, tc := range refused {
		t.Run("not a constant: "+tc.expr, func(t *testing.T) {
			_, err := rootOfBuildOrIsolationError(t, tc.expr, tc.params...)
			if err == nil || !strings.Contains(err.Error(), "cannot share the field with another algebraic generator") {
				t.Fatalf("%s: want the tower refusal, got %v", tc.expr, err)
			}
		})
	}
}

// The read-back certificate accepts the core's answers with algebraic constants, and only exact ones.
func TestRootOfAnswerWithNumericConstantsCertified(t *testing.T) {
	const quintic = "RootOf(y^5+y-x,y)/x"
	logs := " + (-1)^(1/4)*log(RootOf(y^5 + y - x, y) - (-1)^(1/4)) + (-((-1)^(1/4)))*log(RootOf(y^5 + y - x, y) - (-((-1)^(1/4))))" +
		" + sqrt(-1)*(-1)^(1/4)*log(RootOf(y^5 + y - x, y) - sqrt(-1)*(-1)^(1/4)) + (-sqrt(-1))*(-1)^(1/4)*log(RootOf(y^5 + y - x, y) - (-sqrt(-1))*(-1)^(1/4))"
	const quadratic = "RootOf(y^2-x,y)/(x^2+1)"
	quadraticAnswer := "1/(2*sqrt(2))*log((RootOf(y^2 - x, y)^2 - sqrt(2)*RootOf(y^2 - x, y) + 1)/(RootOf(y^2 - x, y)^2 + sqrt(2)*RootOf(y^2 - x, y) + 1))" +
		" + sqrt(2)/2*arctan(sqrt(2)*RootOf(y^2 - x, y) - 1) + sqrt(2)/2*arctan(sqrt(2)*RootOf(y^2 - x, y) + 1)"
	certified := []struct{ integrand, answer string }{
		{quintic, "5*RootOf(y^5 + y - x, y)" + logs},
		{quadratic, quadraticAnswer},
		// The same answer plus a constant times sqrt(3): still an antiderivative.
		{quadratic, quadraticAnswer + " + 7*sqrt(3)"},
	}
	for _, tc := range certified {
		v := verifyRootOfAnswerExactly(mustParse(t, tc.integrand), tc.answer, "x", nil)
		if !v.Certifies() {
			t.Errorf("∫ %s: the correct answer %q was not certified: %s", tc.integrand, tc.answer, v.Details)
			continue
		}
		if !strings.Contains(v.Details, "absolutely irreducible") {
			t.Errorf("∫ %s: the certificate does not name the absolute-irreducibility proof: %s", tc.integrand, v.Details)
		}
	}
	// Wrong answers: a wrong rational part, two dropped log terms, a wrong constant, one arctan with
	// the wrong argument. None is certified, and none is refuted (the check only proves zeros).
	wrong := []struct{ integrand, answer string }{
		{quintic, "4*RootOf(y^5 + y - x, y)" + logs},
		{quintic, "5*RootOf(y^5 + y - x, y)" + strings.SplitN(logs, " + sqrt(-1)", 2)[0]},
		{quadratic, strings.Replace(quadraticAnswer, "1/(2*sqrt(2))", "1/(2*sqrt(3))", 1)},
		{quadratic, strings.Replace(quadraticAnswer, "arctan(sqrt(2)*RootOf(y^2 - x, y) - 1)", "arctan(-sqrt(2)*RootOf(y^2 - x, y) - 1)", 1)},
	}
	for _, tc := range wrong {
		v := verifyRootOfAnswerExactly(mustParse(t, tc.integrand), tc.answer, "x", nil)
		if v.Certifies() || v.Refuted() {
			t.Errorf("∫ %s: the wrong answer %q was decided: %s", tc.integrand, tc.answer, v.Details)
		}
	}
	// A correct identity on a curve that splits over the constant's field is not certified: the
	// read-back refuses to build it (y = ±sqrt(2)*x would make Q(sqrt(2))(x)[y]/(P) a product).
	v := verifyRootOfAnswerExactly(mustParse(t, "RootOf(y^2-2*x^2,y)"), "(1/2)*x*RootOf(y^2 - 2*x^2, y) + sqrt(2)", "x", nil)
	if v.Certifies() || v.Refuted() {
		t.Errorf("an answer beside sqrt(2) on y^2 = 2x^2 was decided: %s", v.Details)
	}
}

// End to end: the two integrals of the bead and the family around them (curves of other degrees and
// genera, a selected branch, constants of degree 2, 3 and 4) are answered, and every printed answer
// reads back and differentiates to the integrand exactly.
func TestIntegrateStringRootOfWithNumericConstants(t *testing.T) {
	cases := []struct {
		expr, want string
	}{
		{"RootOf(y^5+y-x,y)/x", "5*RootOf(y^5 + y - x, y) + (-1)^(1/4)*log(RootOf(y^5 + y - x, y) - (-1)^(1/4)) + (-((-1)^(1/4)))*log(RootOf(y^5 + y - x, y) - (-((-1)^(1/4)))) + sqrt(-1)*(-1)^(1/4)*log(RootOf(y^5 + y - x, y) - sqrt(-1)*(-1)^(1/4)) + (-sqrt(-1))*(-1)^(1/4)*log(RootOf(y^5 + y - x, y) - (-sqrt(-1))*(-1)^(1/4))"},
		{"RootOf(y^2-x,y)/(x^2+1)", "1/(2*sqrt(2))*log((RootOf(y^2 - x, y)^2 - sqrt(2)*RootOf(y^2 - x, y) + 1)/(RootOf(y^2 - x, y)^2 + sqrt(2)*RootOf(y^2 - x, y) + 1)) + sqrt(2)/2*arctan(sqrt(2)*RootOf(y^2 - x, y) - 1) + sqrt(2)/2*arctan(sqrt(2)*RootOf(y^2 - x, y) + 1)"},
		{"RootOf(y^5+y-x,y,0,-1/2,1/2)/x", ""},
		{"RootOf(y^3-x,y)/(x-1)", ""},
		{"RootOf(y^2-x,y)/(x^2-2)", ""},
		{"RootOf(y^2-x,y)/(x^2+x+1)", ""},
		{"sqrt(2)*RootOf(y^5+y-x,y)", "(-1/3)*sqrt(2)*RootOf(y^5 + y - x, y)^2 + (5/6)*x*sqrt(2)*RootOf(y^5 + y - x, y)"},
		// Answers without constants are unchanged.
		{"RootOf(y^3+y-x,y)/x", "3*RootOf(y^3 + y - x, y) - 2*arctan(RootOf(y^3 + y - x, y))"},
		{"RootOf(y^5+y-x,y)^2/x", "(5/2)*RootOf(y^5 + y - x, y)^2 - 2*arctan(RootOf(y^5 + y - x, y)^2)"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if outcome.Status != IntegrationStatusSuccess || outcome.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("∫ %s dx: status %v, semantics %v, text %q, reason %q: want a certified answer",
					tc.expr, outcome.Status, outcome.Semantics, outcome.Formatted, rootOfOutcomeReason(outcome))
			}
			if tc.want != "" && outcome.Formatted != tc.want {
				t.Fatalf("∫ %s dx = %q, want %q", tc.expr, outcome.Formatted, tc.want)
			}
			if !strings.Contains(outcome.Formatted, "RootOf") {
				t.Fatalf("∫ %s dx = %q does not name the generator", tc.expr, outcome.Formatted)
			}
			if v := verifyRootOfAnswerExactly(mustParse(t, tc.expr), outcome.Formatted, "x", nil); !v.Certifies() {
				t.Fatalf("the printed answer %q is not certified when read back: %s", outcome.Formatted, v.Details)
			}
		})
	}
}

func rootOfOutcomeReason(outcome *IntegrationOutcome) string {
	if outcome == nil || outcome.Certificate == nil {
		return ""
	}
	return outcome.Certificate.Reason
}

// A definite integral of a RootOf expression is refused with the reason, not as a "symbolic
// parameter" (the bound symbol of RootOf is not one).
func TestDefiniteIntegrateRootOfIsRefusedWithItsReason(t *testing.T) {
	for _, tc := range []struct{ expr, lower, upper string }{
		{"RootOf(y^2-x,y)", "0", "1"},
		{"RootOf(y^5+y-x,y,0,-1/2,1/2)/x", "1", "2"},
		{"x", "0", "RootOf(y^3-y-2,y)"},
	} {
		_, err := DefiniteIntegrateString(tc.expr, "x", tc.lower, tc.upper)
		if err == nil {
			t.Fatalf("∫_%s^%s %s dx: want an error", tc.lower, tc.upper, tc.expr)
		}
		if !strings.Contains(err.Error(), "definite integration of a RootOf expression is not supported yet") ||
			strings.Contains(err.Error(), "symbolic parameters") {
			t.Fatalf("∫_%s^%s %s dx: error %q does not give the RootOf reason", tc.lower, tc.upper, tc.expr, err)
		}
	}
}
