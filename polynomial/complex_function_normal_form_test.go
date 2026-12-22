package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-xgoou: log(exp(z)) is z + 2*pi*i*K(z), with a jump on Im z = pi + 2*n*pi.
func TestContinuityAcrossBranchCuts(t *testing.T) {
	for _, c := range []struct{ expr, point, want string }{
		{"log(exp(z))", "pi*i", "false"},
		{"ln(exp(z))", "pi*i", "false"},
		{"log(exp(z))", "3*pi*i", "false"},
		{"log(exp(z))", "1-pi*i", "false"},
		{"2*log(exp(z))+z", "pi*i", "false"},
		{"log(exp(z))", "0", "true"},
		{"log(exp(z))", "2*pi*i", "true"},
		{"log(exp(z))", "3", "true"},
		{"log(exp(z^2))", "1+pi*i", "true"},
		{"sqrt(exp(z))", "pi*i", "false"},
		{"sqrt(z^2)", "i", "false"},
		{"(z^2)^(1/2)", "i", "false"},
		{"(z^2)^(1/2)", "1", "true"},
		{"log(-1-z^2)", "0", "false"},
		{"log(z)+z", "-1", "false"},
		{"z*log(z)", "-1", "false"},
		{"1/log(z)", "-2", "false"},
		{"exp(log(z))", "-1", "true"},
		{"sqrt(z)^2", "-1", "true"},
		{"sqrt(z)*sqrt(z)", "-1", "true"},
		// The jump cancels, or was not proved: no verdict.
		{"log(z)^2", "-1", "undecided"},
		{"log(z)-log(z)", "-1", "undecided"},
		{"(z+1)*log(z)", "-1", "undecided"},
		{"log(z)+sqrt(z)", "-1", "undecided"},
		{"log(sqrt(z^2)/z)", "-1/2", "undecided"},
	} {
		got, err := ContinuityString(c.expr, "z", c.point)
		if err != nil {
			got = "undecided"
			if !strings.Contains(err.Error(), "undecided") {
				t.Errorf("continuous(%s) at %s: %v", c.expr, c.point, err)
			}
		}
		if !strings.HasPrefix(got, c.want) {
			t.Errorf("continuous(%s) at %s = %s, want %s", c.expr, c.point, got, c.want)
		}
		got, err = DifferentiableAtString(c.expr, "z", c.point)
		if c.want != "undecided" && (err != nil || !strings.HasPrefix(got, c.want)) || c.want == "undecided" && err == nil {
			t.Errorf("is_differentiable(%s) at %s = %s, %v, want %s", c.expr, c.point, got, err, c.want)
		}
	}
}

func TestComplexCommandsKeepTheLogExpCut(t *testing.T) {
	for _, at := range []func(string, string, ...string) (string, error){HolomorphicString, AnalyticString} {
		if got, err := at("log(exp(z))", "z", "pi*i"); err != nil || !strings.HasPrefix(got, "false") {
			t.Errorf("holomorphic at pi*i = %s, %v", got, err)
		}
	}
	if got, err := IsConformalString("log(exp(z))", "z", "pi*i"); err != nil || !strings.HasPrefix(got, "false") {
		t.Errorf("conformal at pi*i = %s, %v", got, err)
	}
	if got, err := CRTestString("log(exp(z))", "z"); err == nil {
		t.Errorf("cr_test = %s, want a decline", got)
	}
	if got, err := DomainString("log(exp(z))", "z"); err != nil || got != "C" {
		t.Errorf("domain = %s, %v, want C", got, err)
	}
	if got, err := ContinuityString("log(exp(z))", "z"); err != nil || !strings.Contains(got, "exp(z) not in") {
		t.Errorf("continuity region = %s, %v", got, err)
	}
	for expr, want := range map[string]string{"log(exp(z))": "1", "log(exp(z^2))": "2*z"} {
		if got, err := ComplexDifferentiateString(expr, "z"); err != nil || got != want {
			t.Errorf("complex_diff(%s) = %s, %v, want %s", expr, got, err, want)
		}
	}
}
