package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-ozi7: the compact-group metadata commands must be reachable through the REPL
// dispatch, with the rendered output pinned.
func TestLieCompactGroupCommandsThroughREPL(t *testing.T) {
	cases := []struct{ input, want string }{
		// dim su(3) = 8, |W(A_2)| = 3! = 6, Z(SU(3)) = Z/3.
		{"lie_compact_group_data(A, 2)", "dim K = rank + #roots = 8"},
		{"lie_compact_group_data(A, 2)", "|W| = 6"},
		{"lie_compact_group_data(A, 2)", "center of the simply connected form = P/Q = Z/3"},
		// D4 centre is Z/2 x Z/2, D5 is Z/4 -- the even/odd distinction.
		{"lie_compact_group_data(D, 4)", "P/Q = Z/2 x Z/2"},
		{"lie_compact_group_data(D, 5)", "P/Q = Z/4"},
		{"lie_maximal_torus(A, 2)", "dim T = rank = 2"},
		{"lie_weyl_group_order(B, 3)", "|W| = 48"},
		{"lie_weyl_integral_formula(A, 2)", "(1/6)"},
		{"lie_fundamental_group(SO, 3)", "pi_1(SO(3)) = Z/2"},
		{"lie_fundamental_group(SU, 3)", "pi_1(SU(3)) = trivial"},
		// Half-integer spin does not descend from SU(2) to SO(3).
		{"lie_analytic_integrality(A, 1, adjoint, [1])", "NOT analytically integral for the adjoint form"},
		{"lie_analytic_integrality(A, 1, adjoint, [2])", "IS analytically integral for the adjoint form"},
		// Irreducible characters are orthonormal.
		{"lie_character_orthogonality(A, 2, [1,0], [0,1])", "= 0 "},
		{"lie_character_orthogonality(A, 2, [1,0], [1,0])", "= 1 "},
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
