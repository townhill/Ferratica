package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestExecuteStandaloneCommandRepl_ComplexConformalCommands(t *testing.T) {
	tests := []struct {
		input string
		want  string
	}{
		{"is_conformal(z^2, z, 1+i)", "true (holomorphic at 1+i"},
		{"path_tangent(exp(i*t), t, 0)", "regular = true"},
		{"image_tangent(z^2, exp(i*t), z, t, 0)", "(f∘gamma)'(0) ="},
		{"path_angle(exp(t)+i*(1+3*t), (t+2)+i*t^2, t, t, 0, -1)", "angle = -3*pi/4"},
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
