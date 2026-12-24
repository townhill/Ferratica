package cmd

import (
	"strings"
	"testing"
)

// TestAlgebraCLIDSolveArgumentNotation: y'(t) and y(t) mean y' and y. dsolve "y'(t) = y(t)" y t answered
// t*C1 with status ok, because "(t)" after the prime was read as a factor. The answers are substituted
// into the equations in polynomial/dsolve_argument_notation_test.go.
func TestAlgebraCLIDSolveArgumentNotation(t *testing.T) {
	for _, tc := range []struct {
		args   []string
		result string
	}{
		{[]string{"y'(t) = y(t)", "y", "t"}, "C1*exp(t)"},
		{[]string{"y'(t) = y", "y", "t"}, "C1*exp(t)"},
		{[]string{"y''(t) + y(t) = 0", "y", "t", "--ic", "y(0) = 1", "--ic", "y'(0) = 0"}, "cos(t)"},
		{[]string{"y'''(t) + y'(t) = sin(t)", "y", "t"}, "C1 + C2*cos(t) + C3*sin(t) - 1/2*t*sin(t)"},
		{[]string{"(t^2 - t)*y''(t) - t*y'(t) + y(t) = 0", "y", "t", "--known", "t"}, "t*C1 + (log(t)*t + 1)*C2"},
		{[]string{"y'(t) = a*y(t)", "y", "t", "--assume", "a = 2"}, "C1*exp(2*t)"},
		{[]string{"x'(t) = -y(t)", "y'(t) = x", "t", "--vars", "x,y", "--ic", "x(0) = 1", "--ic", "y(0) = 0"}, "[x(t) = cos(t), y(t) = sin(t)]"},
	} {
		raw, err := runAlgebraText(t, append(append([]string{"dsolve"}, tc.args...), "--output", "json")...)
		if err != nil || !strings.Contains(raw, `"status":"ok"`) || !strings.Contains(raw, `"result":"`+tc.result+`"`) {
			t.Errorf("%v: %s, %v; want %q", tc.args, raw, err, tc.result)
		}
	}
	for _, args := range [][]string{
		{"y'(t) = y(t - 1)", "y", "t"},
		{"y' = y(0)", "y", "t"},
		{"y' = y'(0)", "y", "t"},
		{"y'(t - 1) = y(t)", "y", "t"},
		{"y''(t) = y'(0)", "y", "t", "--known", "t"},
		{"x' = y", "y'(0) = x", "t", "--vars", "x,y"},
	} {
		if got := requireUnsupported(t, append([]string{"dsolve"}, args...)...); !strings.Contains(got.Error, "y is evaluated at something other than t") {
			t.Errorf("%v: reason %q", args, got.Error)
		}
	}
	requireInputError(t, "dsolve", "y'(t = y", "y", "t")
}
