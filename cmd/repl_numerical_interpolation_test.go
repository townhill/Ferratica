package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestParseStandaloneCallRepl_NumericalInterpolation(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{"divided_differences([1,2],[3,4])", "divided_differences"},
		{"lagrange_interp([2,2.75,4],[0.5,0.36363636363636365,0.25])", "lagrange_interp"},
		{"lagrange_interp_eval([2,2.75,4],[0.5,0.36363636363636365,0.25],3)", "lagrange_interp_eval"},
		{"neville_interp([1.0,1.3,1.6,1.9,2.2],[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623],1.5)", "neville_interp"},
		{"newton_interp([0,1,2],[1,3,7])", "newton_interp"},
		{"newton_interp_eval([0,1,2],[1,3,7],1.5)", "newton_interp_eval"},
		{"newton_forward([1.0,1.3,1.6,1.9,2.2],[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623],1.1)", "newton_forward"},
		{"newton_backward([1.0,1.3,1.6,1.9,2.2],[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623],2.0)", "newton_backward"},
		{"hermite_interp([1.3,1.6,1.9],[0.6200860,0.4554022,0.2818186],[-0.5220232,-0.5698959,-0.5811571])", "hermite_interp"},
		{"hermite_interp_eval([1.3,1.6,1.9],[0.6200860,0.4554022,0.2818186],[-0.5220232,-0.5698959,-0.5811571],1.5)", "hermite_interp_eval"},
		{"parametric_lagrange([0,0.25,0.5,0.75,1],[-1,0,1,0,1],[0,1,0.5,0,-1])", "parametric_lagrange"},
		{"parametric_lagrange_eval([0,0.25,0.5,0.75,1],[-1,0,1,0,1],[0,1,0.5,0,-1],0.5)", "parametric_lagrange_eval"},
		{"parametric_hermite_curve([0,0],[1,0],[1,1],[0,1])", "parametric_hermite_curve"},
		{"parametric_hermite_eval([0,0],[1,0],[1,1],[0,1],0.5)", "parametric_hermite_eval"},
		{"bezier_curve([[0,0],[1,0]],[[1,1]],[[0,1]])", "bezier_curve"},
		{"bezier_curve_eval([[0,0],[1,0]],[[1,1]],[[0,1]],0,0.5)", "bezier_curve_eval"},
		{"natural_cubic_spline([1,2,3],[2,3,5])", "natural_cubic_spline"},
		{"natural_cubic_spline_eval([1,2,3],[2,3,5],2.5)", "natural_cubic_spline_eval"},
		{"clamped_cubic_spline([1,2,3],[2,3,5],2,1)", "clamped_cubic_spline"},
		{"clamped_cubic_spline_eval([1,2,3],[2,3,5],2,1,2.5)", "clamped_cubic_spline_eval"},
	}
	for _, tc := range cases {
		name, _, matched, err := parseStandaloneCallRepl(tc.input)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.name, err)
		}
		if !matched {
			t.Fatalf("%s: expected command to match", tc.name)
		}
		if name != tc.name {
			t.Fatalf("%s: got %q", tc.name, name)
		}
	}
}

func TestExecuteStandaloneCommandRepl_NumericalInterpolation(t *testing.T) {
	cases := []struct {
		input  string
		prefix string
		token  string
	}{
		{"divided_differences([1.0,1.3,1.6,1.9,2.2],[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623])", "divided_differences(", "0.0018251"},
		{"lagrange_interp_eval([2,2.75,4],[0.5,0.36363636363636365,0.25],3)", "lagrange_interp_eval(", "0.329545"},
		{"neville_interp([1.0,1.3,1.6,1.9,2.2],[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623],1.5)", "neville_interp(", "0.51182"},
		{"newton_interp([0,1,2],[1,3,7])", "newton_interp(", "x^2 + x + 1"},
		{"newton_interp_eval([0,1,2],[1,3,7],1.5)", "newton_interp_eval(", "4.75"},
		{"newton_forward([1.0,1.3,1.6,1.9,2.2],[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623],1.1)", "newton_forward(", "0.719646"},
		{"hermite_interp_eval([1.3,1.6,1.9],[0.6200860,0.4554022,0.2818186],[-0.5220232,-0.5698959,-0.5811571],1.5)", "hermite_interp_eval(", "0.5118277"},
		{"parametric_lagrange_eval([0,0.25,0.5,0.75,1],[-1,0,1,0,1],[0,1,0.5,0,-1],0.5)", "parametric_lagrange_eval(", "0.5"},
		{"parametric_hermite_eval([0,0],[1,0],[1,1],[0,1],0.5)", "parametric_hermite_eval(", "0.25"},
		{"bezier_curve_eval([[0,0],[1,0]],[[1,1]],[[0,1]],0,0.5)", "bezier_curve_eval(", "0.75"},
		{"natural_cubic_spline_eval([1,2,3],[2,3,5],2.5)", "natural_cubic_spline_eval(", "3.90625"},
		{"clamped_cubic_spline_eval([1,2,3],[2,3,5],2,1,2.5)", "clamped_cubic_spline_eval(", "4.0625"},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 7)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.prefix, err)
		}
		if !handled {
			t.Fatalf("%s: expected command to be handled", tc.prefix)
		}
		if !strings.Contains(out, tc.prefix) || !strings.Contains(out, tc.token) {
			t.Fatalf("%s: unexpected output %q", tc.prefix, out)
		}
	}
}
