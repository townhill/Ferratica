package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-xca8: the symmetric-group commands must be reachable through the REPL
// dispatch, with the rendered output pinned.
func TestSymmetricGroupCommandsThroughREPL(t *testing.T) {
	cases := []struct{ input, want string }{
		{"hook_length_dimension([3,1])", "dim S^[3,1] = 3"},
		{"young_diagram([3,1])", "conjugate = [2,1,1]"},
		// The standard representation of S_4 has character 1 on a transposition.
		{"symmetric_group_character([3,1], [2,1,1])", "chi^[3,1]([2,1,1]) = 1"},
		// Irreducible characters are orthonormal.
		{"symmetric_group_character_inner_product([3,1], [3,1])", "= 1 "},
		{"symmetric_group_character_inner_product([3,1], [2,2])", "= 0 "},
		// dim S_[2,1](C^3) = 8 is the adjoint of sl(3).
		{"schur_functor_dimension([2,1], 3)", "dim S_[2,1](C^3) = 8"},
		// Branching is multiplicity-free over the removable corners.
		{"symmetric_group_branching([3,1])", "[2,1](dim 2) + [3](dim 1)"},
		{"symmetric_group_character_table(4)", "class_sizes:"},
	}
	for _, c := range cases {
		out, handled, err := executeStandaloneCommandRepl(c.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", c.input, err)
		}
		if !handled {
			t.Fatalf("%s: not handled by the REPL dispatch", c.input)
		}
		if !strings.Contains(out, c.want) {
			t.Fatalf("%s\n got: %s\nwant substring: %s", c.input, out, c.want)
		}
	}
}
