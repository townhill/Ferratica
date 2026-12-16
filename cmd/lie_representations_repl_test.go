package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-uq9i: the representation constructors must be reachable through the REPL
// dispatch, with the rendered output pinned.
func TestLieRepresentationCommandsThroughREPL(t *testing.T) {
	cases := []struct{ input, want string }{
		{"lie_standard_representation(sl3)", "V[1, 0] dim 3"},
		// Lambda^2 of the sl(4) standard module is the fundamental omega_2, dim C(4,2) = 6.
		{"lie_exterior_power(sl4, 2)", "V[0, 1, 0] dim 6"},
		// Sym^2 of the sl(3) standard module, dim C(4,2) = 6.
		{"lie_symmetric_power(sl3, 2)", "V[2, 0] dim 6"},
		// The sl(3) standard module is NOT self-dual.
		{"lie_dual_representation(sl3, [1,0])", "V[1, 0]* = V[0, 1] dim 3; self_dual = false"},
		// so(7) has a single spin module of dimension 2^3 = 8.
		{"lie_spin_representation(B, 3)", "spin module V[0, 0, 1] dim 8"},
		{"lie_small_rank_isomorphism(B, 2)", "B2 = so(5) ~ C2 = sp(4)"},
		// 3 x 3bar = 8 + 1 for sl(3).
		{"lie_tensor_product(A, 2, [1,0], [0,1])", "V[1, 1](dim 8) + V[0, 0](dim 1); total dim 9"},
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
