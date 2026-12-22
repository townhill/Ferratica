package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The reproducers of the second CLI correctness audit of 2026-12-19 (Ferratica-8w343,
// x6un5, plumu, tssux), run through the REPL and the standalone commands the audit used.

func TestAuditPolesAndGrowthRepl(t *testing.T) {
	want := map[string]string{
		"limit(sinh(x)/x,x,inf)":              "Infinity",
		"limit(cosh(x)/x,x,-inf)":             "-Infinity",
		"limit(x-cosh(x),x,inf)":              "-Infinity",
		"limit(x^2-sinh(x),x,inf)":            "-Infinity",
		"limit(tanh(x),x,inf)":                "1",
		"limit(x*gamma(x),x,0)":               "1",
		"limit((x+1)*gamma(x),x,-1)":          "-1",
		"limit((x+2)*gamma(x),x,-2)":          "1/2",
		"limit(x*digamma(x),x,0)":             "-1",
		"limit(x*coth(x),x,0)":                "1",
		"limit(x*coth(2*x),x,0)":              "1/2",
		"limit(x*csch(3*x),x,0)":              "1/3",
		"limit(x*cosh(x)/sinh(x),x,0)":        "1",
		"series(sinh(x),x,0,5)":               "x + 1/6*x^3 + 1/120*x^5",
		"laurent_series(sinh(x)/x^2,x,0,2,3)": "1/x + 1/6*x + 1/120*x^3",
		"residue(sinh(x)/x^2,x,0)":            "1",
		"pole_order(sinh(x)/x^2,x,0)":         "1",
		"residue(cosh(x)/x^3,x,0)":            "1/2",
		"residue(tanh(x)/x^2,x,0)":            "1",
		"pole_order(tanh(x)/x^2,x,0)":         "1",
		"residue(coth(x),x,0)":                "1",
		"pole_order(coth(x),x,0)":             "1",
		"residue(csch(x),x,0)":                "1",
		"pole_order(csch(x),x,0)":             "1",
		"limit(atan(x),x,inf)":                "pi/2",
		"limit(atan(x),x,-inf)":               "-pi/2",
		"defint(tanh(x),x,-1,1)":              "0",
	}
	for input, value := range want {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if !handled || err != nil {
			t.Errorf("%s: handled %v, %v", input, handled, err)
			continue
		}
		if !strings.HasSuffix(strings.TrimSpace(out), "= "+value) {
			t.Errorf("%s printed %q, want a result of %q", input, out, value)
		}
	}
	// A non-negative integrand with a double pole inside the interval diverges: never a finite value.
	for _, input := range []string{"defint(coth(x)^2,x,-1,1)", "defint(coth(2*x)^2,x,-2,2)", "defint(coth(x-1)^2,x,-2,2)"} {
		out, _, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil || !strings.HasSuffix(strings.TrimSpace(out), "= oo\nNote: the integral diverges.") {
			t.Errorf("%s = %q, %v; want oo and the note", input, out, err)
		}
	}
}

func TestAuditPolesAndGrowthScriptable(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"limit", "sinh(x)/x", "x", "oo", "--output", "json"}, "oo"},
		{[]string{"limit", "x-cosh(x)", "x", "oo", "--output", "json"}, "-oo"},
		{[]string{"limit", "x*gamma(x)", "x", "0", "--output", "json"}, "1"},
		{[]string{"limit", "x*coth(x)", "x", "0", "--output", "json"}, "1"},
		{[]string{"limit", "x*csch(x)", "x", "0", "--output", "json"}, "1"},
		{[]string{"limit", "x*digamma(x)", "x", "0", "--output", "json"}, "-1"},
		{[]string{"series", "sinh(x)", "x", "0", "5", "--output", "json"}, "x + 1/6*x^3 + 1/120*x^5"},
	} {
		run := runAlgebraJSON(t, tc.args...)
		if run.err != nil || run.obj.Status != "ok" || run.obj.Result != tc.want {
			t.Errorf("%v: status %q, result %q, error %q; want %q", tc.args, run.obj.Status, run.obj.Result, run.obj.Error, tc.want)
		}
	}
}
