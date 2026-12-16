package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-hu6w: the matrix Lie group commands must be reachable through the REPL
// dispatch, not merely present in the polynomial package. Each case pins the rendered answer, so
// a dispatch regression or a formatting change is caught here rather than silently.
func TestLieMatrixGroupCommandsThroughREPL(t *testing.T) {
	cases := []struct{ input, want string }{
		{"lie_group_membership(so, [[0,-1],[1,0]])", "yes: the matrix lies in SO(2)"},
		{"lie_group_membership(so, [[1,0],[0,-1]])", "no: A^T*A = I holds but det = -1, want 1"},
		{"lie_algebra_membership(sl, [[1,0],[0,-1]])", "yes: the matrix lies in the Lie algebra of SL(2)"},
		// The standard antisymmetric basis of so(3).
		{"lie_tangent_algebra(so, 3)", "dim SO(3) = 3; basis: [[0, -1, 0], [1, 0, 0], [0, 0, 0]]; [[0, 0, -1], [0, 0, 0], [1, 0, 0]]; [[0, 0, 0], [0, 0, -1], [0, 1, 0]]"},
		{"lie_matrix_adjoint([[0,-1],[1,0]], [[1,0],[0,-1]])", "[[-1, 0], [0, 1]]"},
		// [e,f] = h in sl(2).
		{"lie_matrix_bracket([[0,1],[0,0]], [[0,0],[1,0]])", "[[1, 0], [0, -1]]"},
		{"lie_matrix_exp_metadata([[0,1],[0,0]])", "X is nilpotent of index 2, so the exponential series terminates and e^X = [[1, 1], [0, 1]] is exact over Q"},
		{"lie_one_parameter_subgroup([[0,1],[-1,0]])", "t -> e^(tX) lies in: GL(2), SL(2), O(2), SO(2), Sp(2)"},
		// Hall Chapter 5 through degree three.
		{"bch_expansion(3)", "1*X + 1*Y + 1/2*[X,Y] + 1/12*[X,[X,Y]] + -1/12*[Y,[X,Y]]"},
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
