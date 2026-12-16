package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Tests for Ferratica-vaztl: an inverse sine hides sqrt(1-w^2); see
// radical_branch_transport_inverse_sine.go.

func vaztlCorrect(v cdVerdict, n int, err error) bool {
	return err == nil && v.checked*3 >= 2*n && v.worst <= 1e-8
}

// vaztlCorrectOnRealAxis and vaztlCorrectOffAxis use the production evaluators on both parameter bindings.
func vaztlCorrectOnRealAxis(answer, integrand string) bool {
	params := radicalTransportParams("x")
	for _, b := range radicalTransportBindings(params) {
		v, err := verifyByComplexADAtRealAxis(answer, integrand, "x", b, radicalRealAxisSamples)
		if !vaztlCorrect(v, len(radicalRealAxisSamples), err) {
			return false
		}
	}
	return true
}

func vaztlCorrectOffAxis(answer, integrand string) bool {
	params := radicalTransportParams("x")
	for _, b := range radicalTransportBindings(params) {
		v, err := verifyByComplexADAt(answer, integrand, "x", b, radicalTransportSamples)
		if !vaztlCorrect(v, len(radicalTransportSamples), err) {
			return false
		}
	}
	return true
}

func vaztlIntegrate(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", nil)
	if err != nil || out == nil {
		t.Fatalf("IntegrateExpr(%s): out=%v err=%v", expr, out, err)
	}
	return out
}

func vaztlDeclined(o *IntegrationOutcome) bool {
	return o.Formatted == UndecidedIntegralText && o.Status != IntegrationStatusSuccess && o.Status != IntegrationStatusNonElementary
}

func TestIntegrateBothNegativeLinearRadicandPairsAreRightOnTheRealLine_vaztl(t *testing.T) {
	t.Run("self-check: the shipped wrong answer is refuted", func(t *testing.T) {
		if vaztlCorrectOnRealAxis("arcsin(x)", "1/(sqrt(x-1)*sqrt(-x-1))") {
			t.Fatal("evaluator accepted arcsin(x) for 1/(sqrt(x-1)*sqrt(-x-1)); it cannot be trusted")
		}
	})
	for _, expr := range []string{
		"1/(sqrt(x-1)*sqrt(-x-1))",
		"1/(sqrt(x-2)*sqrt(-x-2))",
		"1/(sqrt(2*x-1)*sqrt(-2*x-1))",
		"1/(sqrt(x-3)*sqrt(-x-1))",
		"2/(sqrt(x-1)*sqrt(-x-1))",
		"-1/(sqrt(x-1)*sqrt(-x-1))",
		"x^2/(sqrt(x-1)*sqrt(-x-1))",
		"(1+x^2)/(sqrt(x-1)*sqrt(-x-1))",
		"sqrt(x-1)/sqrt(-x-1)",
		"x/(sqrt(x-1)*sqrt(-x-1)) + 1/(sqrt(x-1)*sqrt(-x-1))",
		"3/(sqrt(4*x-4)*sqrt(-x-1))",
		"1/(sqrt(5-x)*sqrt(x-7))",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			o := vaztlIntegrate(t, expr)
			a := o.Formatted
			if a == UndecidedIntegralText || isNonElementaryOutputString(a) {
				t.Fatalf("no answer: %q (status %v)", a, o.Status)
			}
			if strings.Contains(a, "arcsin(") || strings.Contains(a, "arccos(") {
				t.Errorf("answer still carries an inverse sine: %s", a)
			}
			if !vaztlCorrectOnRealAxis(a, expr) {
				t.Errorf("answer %s is wrong on the real axis", a)
			}
			if !vaztlCorrectOffAxis(a, expr) {
				t.Errorf("answer %s is wrong off the real axis", a)
			}
		})
	}
}

func TestIntegrateBranchSafeInverseSineControlsUnchanged_vaztl(t *testing.T) {
	for _, tc := range []struct {
		expr        string
		wantArcsin  bool
		wantExactly string
	}{
		{"1/(sqrt(1+x)*sqrt(1-x))", true, "arcsin(x)"},
		{"1/(sqrt(x)*sqrt(1-x))", true, ""},
		{"1/(sqrt(-x)*sqrt(x+1))", true, ""},
		{"sqrt(1-x)/sqrt(1+x)", true, ""},
		{"1/sqrt(1-x^2)", true, "arcsin(x)"},
		{"1/sqrt(4-x^2)", true, "arcsin(x/2)"},
		{"x/sqrt(1-x^2)+1/sqrt(1-x^2)", true, ""},
		{"x/sqrt(x^2-x^4)", false, ""},
		{"1/(sqrt(x-1)*sqrt(-1-x))", false, ""},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			a := vaztlIntegrate(t, tc.expr).Formatted
			if tc.wantArcsin && !strings.Contains(a, "arcsin(") {
				t.Errorf("expected an arcsin answer, got %s", a)
			}
			if tc.wantExactly != "" && a != tc.wantExactly {
				t.Errorf("answer = %q, want %q", a, tc.wantExactly)
			}
			if !vaztlCorrectOnRealAxis(a, tc.expr) || !vaztlCorrectOffAxis(a, tc.expr) {
				t.Errorf("answer %s is not correct on the real axis and off it", a)
			}
		})
	}
}

func TestIntegrateArcsinOverBothNegativePairDoesNotShipWrongAnswer_vaztl(t *testing.T) {
	expr := "arcsin(x)/(sqrt(x-1)*sqrt(-x-1))"
	o := vaztlIntegrate(t, expr)
	if vaztlDeclined(o) {
		return
	}
	if o.Formatted == UndecidedIntegralText || isNonElementaryOutputString(o.Formatted) {
		t.Fatalf("unexpected outcome %q status %v", o.Formatted, o.Status)
	}
	if !vaztlCorrectOnRealAxis(o.Formatted, expr) {
		t.Errorf("answer %s is wrong on the real axis", o.Formatted)
	}
}

func TestTransportExposesInverseSineRadical_vaztl(t *testing.T) {
	for _, tc := range []struct{ answer, integrand string }{
		{"arcsin(x)", "1/(sqrt(x-1)*sqrt(-x-1))"},
		{"(1/2)*arcsin(2*x)", "1/(sqrt(2*x-1)*sqrt(-2*x-1))"},
		{"arccos(x)", "-1/(sqrt(x-1)*sqrt(-x-1))"},
	} {
		out, _, ok := transportAnswerRadicalsToIntegrandDetailed(tc.answer, tc.integrand, "x")
		if !ok {
			t.Errorf("%s for %s: transport declined", tc.answer, tc.integrand)
			continue
		}
		if strings.Contains(out, "arcsin(") || strings.Contains(out, "arccos(") {
			t.Errorf("%s: inverse sine survived: %s", tc.answer, out)
		}
		if !vaztlCorrectOnRealAxis(out, tc.integrand) || !vaztlCorrectOffAxis(out, tc.integrand) {
			t.Errorf("%s: transported %s is not correct", tc.answer, out)
		}
	}
	if out, _, ok := transportAnswerRadicalsToIntegrandDetailed("arcsin(x)", "1/(sqrt(1+x)*sqrt(1-x))", "x"); ok {
		t.Errorf("branch-exact arcsin was rewritten to %s", out)
	}
	// Non-linear site: never rewritten.
	if out, _, ok := transportAnswerRadicalsToIntegrandDetailed("arcsin(x)^2/2", "arcsin(x)/(sqrt(x-1)*sqrt(-x-1))", "x"); ok && !strings.Contains(out, "arcsin(") {
		t.Errorf("non-linear arcsin site was rewritten: %s", out)
	}
}

func TestGuardBranchUnsafeInverseSineAnswer_vaztl(t *testing.T) {
	mk := func(f string) *IntegrationOutcome {
		return &IntegrationOutcome{Formatted: f, Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticProvedElementary}
	}
	bad := "(1/2)*arcsin(x)^2"
	good := "(sqrt(1 - x^2)/(sqrt(x - 1)*sqrt(-x - 1)))*(1/2)*arcsin(x)^2"
	integrand := "arcsin(x)/(sqrt(x-1)*sqrt(-x-1))"
	if vaztlCorrectOnRealAxis(bad, integrand) {
		t.Fatal("evaluator accepted the wrong answer")
	}
	if !vaztlCorrectOnRealAxis(good, integrand) {
		t.Fatal("control answer is not correct on the real axis; pick another control")
	}
	if got := guardBranchUnsafeInverseSineAnswer(integrand, "x", mk(bad), nil); !vaztlDeclined(got) {
		t.Errorf("wrong answer was not withheld: %q status %v", got.Formatted, got.Status)
	}
	if got := guardBranchUnsafeInverseSineAnswer(integrand, "x", mk(good), nil); got.Formatted != good {
		t.Errorf("correct answer was withheld: %q", got.Formatted)
	}
	if got := guardBranchUnsafeInverseSineAnswer("1/(sqrt(1+x)*sqrt(1-x))", "x", mk("arcsin(x)"), nil); got.Formatted != "arcsin(x)" {
		t.Errorf("branch-exact answer was withheld: %q", got.Formatted)
	}
}

func TestInverseSineExactOnRealLineIsKept_vaztl(t *testing.T) {
	integrand := "2*x/(sqrt(1+x^2)*sqrt(1-x^2))"
	if !vaztlCorrectOnRealAxis("arcsin(x^2)", integrand) {
		t.Fatal("arcsin(x^2) should be correct on the real axis for " + integrand)
	}
	if out, _, ok := transportAnswerRadicalsToIntegrandDetailed("arcsin(x^2)", integrand, "x"); ok {
		t.Errorf("real-line-exact arcsin was rewritten to %s", out)
	}
}

func TestInverseSineInexactOnRealLineIsExposed_vaztl(t *testing.T) {
	integrand := "2*x/(sqrt(x^2-1)*sqrt(-1-x^2))"
	if vaztlCorrectOnRealAxis("arcsin(x^2)", integrand) {
		t.Fatal("arcsin(x^2) should be wrong on the real axis for " + integrand)
	}
	out, _, ok := transportAnswerRadicalsToIntegrandDetailed("arcsin(x^2)", integrand, "x")
	if !ok {
		t.Fatal("transport declined")
	}
	if strings.Contains(out, "arcsin(") {
		t.Errorf("arcsin survived: %s", out)
	}
	if !vaztlCorrectOnRealAxis(out, integrand) || !vaztlCorrectOffAxis(out, integrand) {
		t.Errorf("transported %s is not correct", out)
	}
}

func TestRadicandsMergeExactlyOnReals_vaztl(t *testing.T) {
	parse := func(ss ...string) []ast.Expr {
		var out []ast.Expr
		for _, s := range ss {
			e, errs := parser.Parse(s)
			if len(errs) > 0 {
				t.Fatalf("parse %s: %v", s, errs)
			}
			out = append(out, e)
		}
		return out
	}
	for _, tc := range []struct {
		fs     []string
		params []string
		want   bool
	}{
		{[]string{"x-1", "-x-1"}, nil, false},
		{[]string{"1+x", "1-x"}, nil, true},
		{[]string{"1+x^2", "1-x^2"}, nil, true},
		{[]string{"x^2-1", "-1-x^2"}, nil, false},
		{[]string{"x-a", "a-x"}, []string{"a"}, true},
		{[]string{"x-a", "-x-a"}, []string{"a"}, false},
	} {
		if got := radicandsMergeExactlyOnReals(parse(tc.fs...), "x", tc.params); got != tc.want {
			t.Errorf("%v params %v: got %v, want %v", tc.fs, tc.params, got, tc.want)
		}
	}
}
