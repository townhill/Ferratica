package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// report_sunday.md sections 1 and 2 through the REPL and the series subcommand
// (Ferratica-pidcf, Ferratica-utlly).

func TestLaurentAtNonRationalPointsRepl_pidcf(t *testing.T) {
	want := map[string]string{
		"residue(1/(z^2+1),z,i)":                 "(-1/2)*i",
		"residue(1/(z^2+1),z,-i)":                "(1/2)*i",
		"residue(1/(z^2+4),z,2*i)":               "(-1/4)*i",
		"residue(z/(z^2+1),z,i)":                 "1/2",
		"residue(1/(z^2+1)^2,z,i)":               "(-1/4)*i",
		"residue(z^2/(z^2+1)^2,z,i)":             "(-1/4)*i",
		"residue(1/(z^2-2*z+2),z,1+i)":           "(-1/2)*i",
		"residue(1/(z^2-2),z,sqrt(2))":           "1 / (2*sqrt(2))",
		"residue(1/(z^2+z+1),z,(-1+sqrt(-3))/2)": "1/sqrt(-3)",
		"residue(1/(z^3-1),z,exp(2*pi*i/3))":     "(sqrt(3)*i - 1) / 6",
		"residue(1/(z^4+1),z,exp(i*pi/4))":       "(-i - 1) / (4*sqrt(2))",
		"residue(1/(exp(z)-1),z,2*pi*i)":         "1",
		"residue(tan(z),z,pi/2)":                 "-1",
		"residue(1/cos(z),z,pi/2)":               "-1",
		"residue(gamma(z),z,0)":                  "1",
		"residue(gamma(z),z,-1)":                 "-1",
		"residue(gamma(z),z,-2)":                 "1/2",
		"pole_order(1/(z^2+1),z,i)":              "1",
		"pole_order(tan(z),z,pi/2)":              "1",
		"singularity_type(1/(z^2+1),z,i)":        "pole of order 1",
		"residue(sec(x)/(x-pi/2)^2,x,pi/2)":      "-1/6",
		"residue(tan(x)*cos(x-pi/2),x,pi/2)":     "-1",
		"series(sec(x),x,pi/2,0)":                "-1/((x-((1/2)*pi)))",
		"series(1/(z^2+1),z,i,2)":                "-((1/2)*i)/((z-i)) + 1/4 + ((1/8)*i)*(z-i) - 1/16*(z-i)^2",
		"series(1/(exp(x)-1),x,2*pi*i,1)":        "1/((x-((2*pi)*i))) - 1/2 + 1/12*(x-((2*pi)*i))",
		"series(1/(x^2+1),x,oo,3)":               "1/x^2",
		"laurent_series(1/(z^2+1)^2,z,i,2,1)":    "-1/4/(z-i)^2 - ((1/4)*i)/((z-i)) + 3/16 + ((1/8)*i)*(z-i)",
		"principal_part(1/(z^2+1)^2,z,i,2)":      "-1/4/(z-i)^2 - ((1/4)*i)/((z-i))",
		"residue(1/(z-i),z,i)":                   "1",
		"residue(1/(z-1-i),z,1+i)":               "1",
		"residue(1/(z-pi),z,pi)":                 "1",
		"residue(1/(z^2-a^2),z,a)":               "1 / (2*a)",
		"residue(1/(z^2-1),z,-1)":                "-1/2",
		"residue(1/(exp(z)-1),z,0)":              "1",
		"residue(cot(z),z,0)":                    "1",
		"residue(1/z,z,1)":                       "0",
		"residue(1/(1+z^2),z,2)":                 "0",
		"series(1/(1-x),x,1,2)":                  "-1/((x-1))",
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
	for _, input := range []string{"residue(1/z,z,oo)", "residue(1/(z^5-1),z,exp(2*i*pi/5))", "series(exp(1/x),x,oo,2)"} {
		if out, _, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText); err == nil {
			t.Errorf("%s = %q, want a decline", input, out)
		}
	}
}

func TestSeriesAtNonRationalPolesScriptable_pidcf(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"series", "1/(z^2-2)", "z", "sqrt(2)", "2", "--output", "json"}, "(1/2)/sqrt(2)/((z-sqrt(2))) - 1/8 + (1/16)/sqrt(2)*(z-sqrt(2)) - 1/64*(z-sqrt(2))^2"},
		{[]string{"series", "1/(z^2+1)", "z", "i", "2", "--output", "json"}, "-((1/2)*i)/((z-i)) + 1/4 + ((1/8)*i)*(z-i) - 1/16*(z-i)^2"},
		{[]string{"series", "1/(exp(x)-1)", "x", "2*pi*i", "1", "--output", "json"}, "1/((x-((2*pi)*i))) - 1/2 + 1/12*(x-((2*pi)*i))"},
		{[]string{"series", "1/cos(x)", "x", "pi/2", "2", "--output", "json"}, "-1/((x-((1/2)*pi))) - 1/6*(x-((1/2)*pi))"},
		{[]string{"series", "1/(x^2+1)", "x", "oo", "3", "--output", "json"}, "1/x^2"},
		{[]string{"series", "1/(1-x)", "x", "1", "2", "--output", "json"}, "-1/((x-1))"},
		{[]string{"series", "tan(x)", "x", "pi/2", "2", "--output", "json"}, "-1/((x-((1/2)*pi))) + 1/3*(x-((1/2)*pi))"},
		{[]string{"series", "1/sin(x)", "x", "pi", "2", "--output", "json"}, "-1/((x-pi)) - 1/6*(x-pi)"},
		{[]string{"series", "cot(x)", "x", "pi", "2", "--output", "json"}, "1/((x-pi)) - 1/3*(x-pi)"},
	} {
		run := runAlgebraJSON(t, tc.args...)
		if run.err != nil || run.obj.Status != "ok" || run.obj.Result != tc.want {
			t.Errorf("%v: status %q, result %q, error %q; want %q", tc.args, run.obj.Status, run.obj.Result, run.obj.Error, tc.want)
		}
	}
	run := runAlgebraJSON(t, "series", "gamma(x)", "x", "0", "2", "--output", "json")
	if run.err != nil || run.obj.Status != "ok" || !strings.HasPrefix(run.obj.Result, "1/x + Digamma(1) + ") {
		t.Errorf("series gamma(x) x 0 2: status %q, result %q, error %q", run.obj.Status, run.obj.Result, run.obj.Error)
	}
}
