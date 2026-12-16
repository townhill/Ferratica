package algebraic

import (
	"testing"
)

// Ferratica-p908u: the parametric torsion and residue-divisor reductions specialize the
// TRANSCENDENTAL generators of the constant field to integers (Trager Ch.6 section 6.3, printed
// pp.283-284). The imaginary unit is algebraic; when a model change re-enters the core with
// field = nil it looks like a parameter, and the order bound substituted i = 2.

func TestParametricImaginaryUnitAmong(t *testing.T) {
	cases := []struct {
		params []string
		want   string
		ok     bool
	}{
		{[]string{"a", "d", "i"}, "i", true},
		{[]string{"I"}, "I", true},
		{[]string{"a", "i_const"}, "i_const", true},
		{[]string{"a", "d"}, "", false},
		{[]string{"ii", "pi", "phi"}, "", false},
	}
	for _, tc := range cases {
		got, ok := parametricImaginaryUnitAmong(tc.params)
		if got != tc.want || ok != tc.ok {
			t.Errorf("parametricImaginaryUnitAmong(%v) = (%q, %v), want (%q, %v)", tc.params, got, ok, tc.want, tc.ok)
		}
	}
}
