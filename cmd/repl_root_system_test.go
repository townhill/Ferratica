package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestExecuteStandaloneCommandRepl_RootSystems(t *testing.T) {
	cases := []struct {
		input string
		want  []string
	}{
		{
			input: "root_system_data(G2)",
			want: []string{
				"root_count = 12",
				"dynkin_bonds = [1-2:triple arrow 2->1]",
				"axioms_verified = true",
			},
		},
		{
			input: "weyl_action(A2, [1,2,1], [1,0])",
			want: []string{
				"steps = [s1:[-1, 0], s2:[-1, -1], s1:[0, -1]]",
				"output_simple_coordinates = [0, -1]",
			},
		},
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
