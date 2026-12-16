package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestExecuteStandaloneCommandRepl_ComplexDifferentiationCommands(t *testing.T) {
	tests := []struct {
		input string
		want  string
	}{
		{"complex_diff(log(z), z)", "1/z"},
		{"complex_diff_info(log(1+i*z), z)", "domain = {z in C : {i*y : y >= 1}}"},
		{"complex_diff_info(log((2+i)*z+1), z)", ": t >= 0}"},
		{"cr_test(exp(z), z)", "satisfies = true"},
		{"is_analytic(log(z+1), z)", "{z in C : {x in R : x <= -1}}"},
		{"is_differentiable(abs(z)^2, z, 0)", "differentiable at 0 with f'(0) = 0"},
		{"is_holomorphic(log(z), z)", "C - {x in R : x <= 0}"},
		{"is_holomorphic(abs(z)^2, z, 0)", "not analytic on any region there"},
		{"is_holomorphic(log(z), z, -1)", "false"},
	}
	for _, tt := range tests {
		out, handled, err := executeStandaloneCommandRepl(tt.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: executeStandaloneCommandRepl error: %v", tt.input, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tt.input)
		}
		if !strings.Contains(out, tt.want) {
			t.Fatalf("%s: got %q, want substring %q", tt.input, out, tt.want)
		}
	}
}
