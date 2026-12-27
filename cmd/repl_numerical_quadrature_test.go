package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestParseStandaloneCallRepl_NumericalQuadrature(t *testing.T) {
	cases := []struct {
		input string
		name  string
	}{
		{"endpoint_diff3(x*exp(x),2,0.1)", "endpoint_diff3"},
		{"richardson_diff(x*exp(x),2,0.2,2)", "richardson_diff"},
		{"composite_simpson(sin(x),0,pi,18)", "composite_simpson"},
		{"gaussian_quadrature(exp(x)*cos(x),-1,1,3)", "gaussian_quadrature"},
		{"gaussian_double_integral(exp(y/x),0.1,0.5,x^3,x^2,5,5)", "gaussian_double_integral"},
		{"improper_endpoint(exp(x),0,1,1/2,4)", "improper_endpoint"},
		{"improper_infinite(x^(-3/2)*sin(1/x),1,1/2,16)", "improper_infinite"},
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

func TestExecuteStandaloneCommandRepl_NumericalQuadrature(t *testing.T) {
	cases := []struct {
		input  string
		prefix string
		token  string
	}{
		{"endpoint_diff3(x*exp(x),2,0.1)", "endpoint_diff3(", "22.032304866"},
		{"romberg(sin(x),0,pi,6)", "romberg(", "approximation = 2"},
		{"gaussian_quadrature(exp(x)*cos(x),-1,1,3)", "gaussian_quadrature(", "1.933390469"},
		{"gaussian_double_integral(exp(y/x),0.1,0.5,x^3,x^2,5,5)", "gaussian_double_integral(", "0.03330556612"}, // the rule gives 0.0333055661187
		{"improper_endpoint(exp(x),0,1,1/2,4)", "improper_endpoint(", "approximation = 2.92531409"},
		{"improper_infinite(x^(-3/2)*sin(1/x),1,1/2,16)", "improper_infinite(", "approximation = 0.6205366"},
	}
	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText, 11)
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
