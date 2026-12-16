package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-gfzjs through the REPL dispatch: the sequence commands compare a limit with a
// target by an exact difference test. A sequence converging to sqrt(2)/2 was reported as not
// converging to it because the printed limit is 1 / sqrt(2); a comparison that cannot be decided
// is an error, never "converges = false".
func TestExecuteStandaloneCommandRepl_GfzjsSequenceLimitComparison(t *testing.T) {
	for input, want := range map[string]string{
		// The reproduction from the issue, and other spellings of the same constant.
		"metric_sequence_converges(1/sqrt(2) + 1/n, euclidean, sqrt(2)/2, n)":           "converges = true",
		"metric_sequence_converges(1/sqrt(2) + 1/n, euclidean, 2/sqrt(8), n)":           "converges = true",
		"metric_sequence_converges(1/sqrt(2) + 1/n, euclidean, sqrt(1/2), n)":           "converges = true",
		"metric_sequence_converges((1+1/n)^n, euclidean, e, n)":                         "converges = true",
		"metric_sequence_converges([1/n, 1/sqrt(2)+1/n], euclidean, [0, sqrt(2)/2], n)": "converges = true",
		// Different targets.
		"metric_sequence_converges(1/sqrt(2) + 1/n, euclidean, sqrt(2)/3, n)": "converges = false",
		"metric_sequence_converges(1/sqrt(2) + 1/n, euclidean, 1, n)":         "converges = false",
		"metric_sequence_converges((1+1/n)^n, euclidean, 2, n)":               "converges = false",
		"metric_sequence_converges(n^2, euclidean, 0, n)":                     "converges = false",
		// Mismatched transcendental targets and decimal approximations: certified by enclosures.
		"metric_sequence_converges(pi/2 + 1/n, euclidean, e, n)":                     "converges = false",
		"metric_sequence_converges((1+1/n)^n, euclidean, pi, n)":                     "converges = false",
		"metric_sequence_converges((1+1/n)^n, euclidean, 2.718281828, n)":            "converges = false",
		"metric_sequence_converges(1/sqrt(2)+1/n, euclidean, 0.7071067811865476, n)": "converges = false",
		// The discrete metric: a limit that is never attained, and an abs that cancels.
		"metric_sequence_converges((1/2)^n, discrete, 0, n)":  "converges = false",
		"metric_sequence_converges(sin(1/n), discrete, 0, n)": "converges = false",
		"metric_sequence_converges(abs(n)/n, discrete, 1, n)": "converges = true",
		"eventually_constant(exp(-n), n)":                     "eventually_constant = false",
		"eventually_constant(abs(n), n)":                      "eventually_constant = false",
		"metric_sequence_converges(5, discrete, 7, n)":        "converges = false",
		"metric_sequence_converges(5, discrete, 5, n)":        "converges = true",
		// The issue's remaining rows.
		"sequence_convergence_data(n^2, n)":                "converges = false",
		"sequence_convergence_data(-n, n)":                 "limit = -Infinity",
		"sequence_convergence_data(1/n, n)":                "converges = true",
		"sequence_convergence_data((1+1/n)^n, n)":          "limit = exp(1)",
		"is_null_sequence(sqrt(2)/2 - 1/sqrt(2) + 1/n, n)": "null_sequence = true",
		"eventually_constant(sqrt(2)/2, n, 1/sqrt(2))":     "equals_target = true",
		"eventually_constant(sin(n)^2+cos(n)^2, n)":        "eventually_constant = true",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Errorf("%s returned error: %v", input, err)
			continue
		}
		if !handled {
			t.Errorf("%s was not handled", input)
			continue
		}
		if !strings.Contains(out, want) {
			t.Errorf("%s output %q does not contain %q", input, out, want)
		}
	}

	// Undecided: an error and no verdict.
	for _, input := range []string{
		"metric_sequence_converges(1/n, euclidean, a, n)",
		"metric_sequence_converges(pi/4 + 1/n, euclidean, atan(1), n)",
		// A merge of radicals with negative radicands is not an identity on the principal branches.
		"eventually_constant(sqrt(-2)*sqrt(-3)*n/n, n, sqrt(6))",
		"metric_sequence_converges(sqrt(-2)*sqrt(-3)*n/n, discrete, sqrt(6), n)",
		"eventually_constant(exp(1000)*sqrt(-2)*sqrt(-3), n, exp(1000)*sqrt(6))",
		"metric_sequence_converges(cos(1/n), discrete, 1, n)",
		"metric_sequence_converges(sin(n), euclidean, 0, n)",
		"sequence_convergence_data(sin(n), n)",
		"is_null_sequence(a + 1/n, n)",
		"eventually_constant(floor(1/n), n)",
	} {
		out, _, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err == nil {
			t.Errorf("%s = %q; want an undecided error", input, out)
			continue
		}
		if strings.Contains(out, "converges = false") || strings.Contains(out, "null_sequence = false") || strings.Contains(out, "eventually_constant = false") {
			t.Errorf("%s printed a negative verdict %q alongside its error %v", input, out, err)
		}
	}
}
