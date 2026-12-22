package polynomial

import (
	"strings"
	"testing"
)

// What the user assumes about a symbol (assume in the shell) holds for the symbol, not for a variable
// of integration with the same name, which is bound.

func withAssumed(t *testing.T, relations ...string) {
	t.Helper()
	ClearAssumptions()
	t.Cleanup(ClearAssumptions)
	for _, r := range relations {
		if _, err := AssumeString(r); err != nil {
			t.Fatalf("assume(%s): %v", r, err)
		}
	}
}

func TestDefiniteIntegralIgnoresAssumptionsAboutItsVariable(t *testing.T) {
	for _, assumed := range []string{"x > 0", "x < 0", "x >= 0", "x != 0"} {
		withAssumed(t, assumed)
		for _, tc := range []struct{ expr, lower, upper, want string }{
			{"abs(x)", "-1", "1", "1"},
			{"sqrt(x^2)", "-1", "2", "5/2"},
			{"abs(x)*x^2", "-2", "1", "17/4"},
			{"x*abs(x)", "-1", "2", "7/3"},
			{"sign(x)", "-1", "2", "1"},
		} {
			report, err := DefiniteIntegrateReport(tc.expr, "x", tc.lower, tc.upper)
			if err != nil || report.Value != tc.want {
				t.Errorf("assume(%s): %s on [%s, %s]: %+v, %v, want %s", assumed, tc.expr, tc.lower, tc.upper, report, err, tc.want)
			}
			if value, err := DefiniteIntegrateString(tc.expr, "x", tc.lower, tc.upper); err == nil && TidyDisplayString(value) != tc.want {
				t.Errorf("assume(%s): DefiniteIntegrateString of %s: %s, want %s", assumed, tc.expr, value, tc.want)
			}
			iterated, err := IteratedIntegrateReport(tc.expr, []IntegrationRange{{"x", tc.lower, tc.upper}, {"y", "0", "1"}})
			if err != nil || iterated.Value != tc.want {
				t.Errorf("assume(%s): iterated %s: %+v, %v, want %s", assumed, tc.expr, iterated, err, tc.want)
			}
		}
	}
}

func TestDefiniteIntegralUsesAssumptionsAboutOtherSymbols(t *testing.T) {
	for _, tc := range []struct{ assumed, expr, variable, lower, upper, value, conditions string }{
		{"", "exp(-a*x)", "x", "0", "oo", "1/a", "a > 0"},
		{"a > 0", "exp(-a*x)", "x", "0", "oo", "1/a", ""},
		{"a < 0", "exp(-a*x)", "x", "0", "oo", "oo", ""},
		{"a < 0", "exp(a*x)", "x", "0", "oo", "-1/a", ""},
		{"", "1/(x+y)", "y", "1", "2", "log(x + 2) - log(x + 1)", "x > -1"},
		{"x > 0", "1/(x+y)", "y", "1", "2", "log(x + 2) - log(x + 1)", ""},
		{"", "x^n", "x", "0", "1", "1/(n + 1)", "n > -1"},
		{"n > 0", "x^n", "x", "0", "1", "1/(n + 1)", ""},
	} {
		if tc.assumed == "" {
			withAssumed(t)
		} else {
			withAssumed(t, tc.assumed)
		}
		report, err := DefiniteIntegrateReport(tc.expr, tc.variable, tc.lower, tc.upper)
		if err != nil {
			t.Errorf("assume(%s): %s: %v", tc.assumed, tc.expr, err)
			continue
		}
		if got := strings.Join(report.Conditions, ", "); TidyDisplayString(report.Value) != tc.value || got != tc.conditions {
			t.Errorf("assume(%s): %s: %s for %q, want %s for %q", tc.assumed, tc.expr, report.Value, got, tc.value, tc.conditions)
		}
		iterated, err := IteratedIntegrateReport(tc.expr, []IntegrationRange{{tc.variable, tc.lower, tc.upper}})
		if err != nil {
			t.Errorf("assume(%s): iterated %s: %v", tc.assumed, tc.expr, err)
			continue
		}
		if got := strings.Join(iterated.Conditions, ", "); TidyDisplayString(iterated.Value) != tc.value || got != tc.conditions {
			t.Errorf("assume(%s): iterated %s: %s for %q, want %s for %q", tc.assumed, tc.expr, iterated.Value, got, tc.value, tc.conditions)
		}
	}
}

// The registry is the same after an integral as before it, also after a decline and a panic.
func TestWithoutAssumptionsRestoresTheRegistry(t *testing.T) {
	withAssumed(t, "x > 0", "a < 0")
	before := AssumptionsString()
	for _, expr := range []string{"abs(x)", "x^x", "x+"} {
		_, _ = DefiniteIntegrateReport(expr, "x", "0", "1")
		if got := AssumptionsString(); got != before {
			t.Fatalf("after %s: %q, want %q", expr, got, before)
		}
	}
	func() {
		defer func() { _ = recover() }()
		withoutAssumptions([]string{"x"}, func() {
			if got := AssumptionsString(); strings.Contains(got, "x:") || !strings.Contains(got, "a:") {
				t.Errorf("while set aside: %q", got)
			}
			panic("stop")
		})
	}()
	if got := AssumptionsString(); got != before {
		t.Errorf("after a panic: %q, want %q", got, before)
	}
}
