package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestReservedCommandHelpText_BlumCommands(t *testing.T) {
	cases := map[string][]string{
		"cfeas":           {"cfeas([polys],[vars])", "help polynomial"},
		"nullstellensatz": {"nullstellensatz([polys],[vars][,max_degree])", "help polynomial"},
		"alpha_theory":    {"alpha_theory(c,z0)", "help roots"},
		"cond_linear":     {"cond_linear(A[, tol[, N]])", "help linear"},
	}
	for name, wants := range cases {
		text, ok := reservedCommandHelpText(name)
		if !ok {
			t.Fatalf("expected help text for %s", name)
		}
		for _, want := range wants {
			if !strings.Contains(text, want) {
				t.Fatalf("help text for %s missing %q: %q", name, want, text)
			}
		}
	}
}

func TestExecuteStandaloneCommandRepl_BlumCommands(t *testing.T) {
	cases := []struct {
		input string
		want  []string
	}{
		{"cfeas([x^2+1],[x])", []string{"status = proved_feasible", "domain = C"}},
		{"rfeas([x^2+1],[x])", []string{"status = proved_infeasible", "domain = R"}},
		{"nullstellensatz([x,x-1],[x])", []string{"status = proved_infeasible", "certificate = ["}},
		{"alpha_theory([1,0,-2],1.4142135623730951)", []string{"status = certified_approximate", "safe = true"}},
		{"certify_root([1,0,-2],1.4142135623730951)", []string{"status = certified_approximate", "safe = true"}},
		{"homotopy_root([1,0,-1],[1,0,-2],1,16,1e-10,12)", []string{"status = certified_approximate", "method = certified_straight_line_homotopy"}},
		{"cond_linear([[1,0],[0,2]])", []string{"status = proved_feasible", "condition = 2"}},
		{"distance_singular([[1,0],[0,2]])", []string{"status = proved_feasible", "distance_singular = 1"}},
		{"mu_norm([1,0,-1],1)", []string{"status = certified_approximate", "mu_norm = "}},
		{"system_condition([x1-1,x2-1],[x1,x2],[1,1])", []string{"status = certified_approximate", "degrees = [1, 1]"}},
		{"root_diagnostics([1,-2,1])", []string{"status = proved_infeasible", "repeated_root = true"}},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("%s was not handled", tc.input)
		}
		for _, want := range tc.want {
			if !strings.Contains(out, want) {
				t.Fatalf("%s output missing %q: %q", tc.input, want, out)
			}
		}
	}
}
