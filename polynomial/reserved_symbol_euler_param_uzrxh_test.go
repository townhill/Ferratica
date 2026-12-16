package polynomial

import (
	"strings"
	"testing"
)

// A declared parameter named e is aliased for the whole request and renamed back
// (Ferratica-uzrxh): the builder reads a bare e as Euler's number, and every helper that
// recomputes the parameters from the expression drops it, so the RUBI rows below declined although
// the same request with e renamed to f integrates at once. The restored answers must spell e again.
func TestDeclaredEulerParameterIsAliased(t *testing.T) {
	a, ok := newReservedSymbolAliasing("sqrt(d+e*x)*sqrt(a^2+2*a*b*x+b^2*x^2)", "x", []string{"a", "b", "d", "e"})
	if !ok || a == nil {
		t.Fatalf("expected an aliasing for a declared parameter e")
	}
	if a.toAlias["e"] != "ee" || a.toOriginal["ee"] != "e" {
		t.Fatalf("alias maps: %v / %v", a.toAlias, a.toOriginal)
	}
	if strings.Contains(a.expr, "d+e*x") || !strings.Contains(a.expr, "d+ee*x") {
		t.Fatalf("aliased request: %q", a.expr)
	}
	for _, p := range a.params {
		if p == "e" {
			t.Fatalf("declared parameter e survived in the aliased parameter list %v", a.params)
		}
	}
	// Not declared: e stays Euler's number, nothing is aliased.
	if _, ok := newReservedSymbolAliasing("e^x*sin(x)", "x", nil); ok {
		t.Fatalf("an undeclared e must not be aliased")
	}
	if _, ok := newReservedSymbolAliasing("(d+e*x)^2", "x", []string{"d"}); ok {
		t.Fatalf("an undeclared e must not be aliased even beside declared parameters")
	}
}

// End to end: the RUBI 1.2.1.2 rows that only the e -> f renaming answered.
func TestDeclaredEulerParameterRowsIntegrate(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		{"sqrt(d+e*x)*sqrt(a^2+2*a*b*x+b^2*x^2)", []string{"a", "b", "d", "e"}},
		{"1/((d+e*x)^2*(a^2+2*a*b*x+b^2*x^2)^(3/2))", []string{"a", "b", "d", "e"}},
		{"1/(sqrt(d+e*x)*sqrt(d^2-e^2*x^2))", []string{"d", "e"}},
	}
	for _, r := range rows {
		got, err := IntegrateStringWithParams(r.integrand, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.integrand, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: no answer: %s", r.integrand, got)
		}
		if strings.Contains(got, "ee") {
			t.Fatalf("%s: alias leaked into the answer: %s", r.integrand, got)
		}
		if !RubiResultEquivalent(r.integrand, "x", got, "0") {
			t.Fatalf("%s: answer not certified by the harness: %s", r.integrand, got)
		}
	}
}

// The RUBI corpus spells Euler's number e^(...) in 2337 rows and declares every symbol, so a
// declared e is aliased only when the request never uses it as the base of a power whose exponent
// depends on the integration variable (symbolIsVariableExponentBase). The first gate of this bead
// caught TestSpecialFunctionsPhase3_EiApostolRubiRegressions: e^(1/t) and e^t*log(1+t) with
// params [e] came back Undecided, integrated as exp(t*log(e)) for a free constant e.
func TestDeclaredEulerParameterKeepsEulerSpelling(t *testing.T) {
	for _, tc := range []struct {
		integrand, variable string
		params              []string
		aliased             bool
	}{
		{"e^(x^3)*x^2", "x", []string{"e"}, false},
		{"e^(1/t)", "t", []string{"e"}, false},
		{"e^t*log(1+t)", "t", []string{"e"}, false},
		{"1/(e^t*(-1-a+t))", "t", []string{"a", "e"}, false},
		{"e^(a*x)/(d+e*x)", "x", []string{"a", "d", "e"}, false}, // both spellings: Euler, as before
		{"(d+e*x)^3*e^2", "x", []string{"d", "e"}, true},
		{"e^(2*p)*(d+e*x)", "x", []string{"d", "e", "p"}, true},
		{"1/(sqrt(d+e*x)*sqrt(d^2-e^2*x^2))", "x", []string{"d", "e"}, true},
	} {
		a, ok := newReservedSymbolAliasing(tc.integrand, tc.variable, tc.params)
		got := ok && a != nil && a.toAlias["e"] != ""
		if got != tc.aliased {
			t.Fatalf("%s params=%v: aliased=%v, want %v", tc.integrand, tc.params, got, tc.aliased)
		}
	}
	expr := mustParseForTest(t, "e^(a*x)*e^2/(d+e*x)")
	if !symbolIsVariableExponentBase(expr, "e", "x") || symbolIsVariableExponentBase(expr, "e", "y") || symbolIsVariableExponentBase(expr, "d", "x") {
		t.Fatal("symbolIsVariableExponentBase")
	}
	// End to end: Euler's number with e declared, as the Apostol rows declare it.
	got, err := IntegrateStringWithParams("e^(x^3)*x^2", "x", []string{"e"})
	if err != nil || strings.Contains(got, "log(e)") || !strings.Contains(got, "exp(x^3)") {
		t.Fatalf("e^(x^3)*x^2 with e declared: %q (err %v)", got, err)
	}
	got, err = IntegrateStringWithParams("e^(1/t)", "t", []string{"e"})
	if err != nil || !strings.Contains(got, "Ei(") {
		t.Fatalf("e^(1/t) with e declared: %q (err %v)", got, err)
	}
}
