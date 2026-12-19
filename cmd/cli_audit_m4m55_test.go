package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The reproducers of the CLI correctness audit of 2026-12-19 (Ferratica-m4m55), run
// through the commands the audit used.

func TestAuditUndefinedInputScriptable(t *testing.T) {
	for _, args := range [][]string{
		{"simplify", "0/0", "--output", "json"},
		{"simplify", "0*(1/0)", "--output", "json"},
		{"diff", "0/0", "x", "--output", "json"},
		{"limit", "0/0", "x", "0", "--output", "json"},
		{"series", "(x-x)/(x-x)", "x", "0", "3", "--output", "json"},
	} {
		run := runAlgebraJSON(t, args...)
		if run.err == nil || run.obj.Status == "ok" || !strings.Contains(run.obj.Error, "undefined input") {
			t.Errorf("%v: status %q, result %q, error %q", args, run.obj.Status, run.obj.Result, run.obj.Error)
		}
	}
	// integrate: no antiderivative, and nothing verified.
	for _, integrand := range []string{"0/0", "0/(x-x)", "0*(1/0)", "0^(-1)", "0*log(0)"} {
		evalTestFlags(t)
		keepSilenceFlags(t)
		outputSyntaxFlag = "json"
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{integrand, "x"}) })
		got := decodeVerificationJSON(t, out)
		if runErr == nil || got.Status != "error" || got.Verified || got.Answer != "" || !strings.Contains(got.Error, "undefined input") {
			t.Errorf("integrate %q: %s (%v)", integrand, out, runErr)
		}
	}
}

func TestAuditUndefinedInputRepl(t *testing.T) {
	for _, input := range []string{
		"diff(0/0, x)", "limit(0/0, x, 0)", "diff(1/0, x)", "series(0/(x-x), x, 0, 2)", "int(0/0, x, 0, 1)",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if !handled {
			continue // not a standalone command in this build: covered by the polynomial tests
		}
		if err == nil || !strings.Contains(err.Error(), "undefined input") {
			t.Errorf("%s = %q, %v; want an undefined-input error", input, out, err)
		}
	}
	// A well-defined argument still runs.
	if out, _, err := executeStandaloneCommandRepl("diff(x/x, x)", polynomial.OutputSyntaxText); err != nil {
		t.Errorf("diff(x/x, x) = %q, %v", out, err)
	}
}

func TestAuditReplDiffAndLimitKeepTheSign(t *testing.T) {
	out, _, err := executeStandaloneCommandRepl("diff((x^2)^(3/2), x)", polynomial.OutputSyntaxText)
	if err != nil || strings.HasSuffix(strings.TrimSpace(out), "= 3*x^2") {
		t.Errorf("diff((x^2)^(3/2), x): %q, %v; 3*x^2 is wrong for x < 0", out, err)
	}
	for input, want := range map[string]string{
		"limit((x^2)^(3/2)/x^3, x, 0, -)":         "= -1",
		"limit((x^2)^(3/2)/x^3, x, 0, +)":         "= 1",
		"limit((x^2)^(3/2)/x^3, x, 0)":            "= Does not exist",
		"limit((x^2)^(5/2)/x^5, x, 0, -)":         "= -1",
		"limit(((x-1)^2)^(3/2)/(x-1)^3, x, 1, -)": "= -1",
		"limit(sqrt(x^2)/x, x, 0, -)":             "= -1",
	} {
		out, _, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil || !strings.HasSuffix(strings.TrimSpace(out), want) {
			t.Errorf("%s: %q, %v; want ... %s", input, out, err, want)
		}
	}
	run := runAlgebraJSON(t, "limit", "(x^2)^(3/2)/x^3", "x", "0", "--output", "json")
	if run.obj.Result == "1" {
		t.Errorf("limit (x^2)^(3/2)/x^3 at 0 = 1: the one-sided limits are -1 and 1: %s", run.raw)
	}
}

func TestAuditSeriesAndResidueBranches(t *testing.T) {
	out, _, err := executeStandaloneCommandRepl("series(sqrt(x^2), x, -1, 3)", polynomial.OutputSyntaxText)
	if err != nil || !strings.HasSuffix(strings.TrimSpace(out), "= 1 - (x + 1)") {
		t.Errorf("series(sqrt(x^2), x, -1, 3): %q, %v", out, err)
	}
	for _, input := range []string{
		"series(sqrt(x^2), x, 0, 4)", "series(sqrt((x-1)^2), x, 1, 3)", "series(sqrt((x+2)^2), x, -2, 3)",
		"series((x^2)^(3/2), x, 0, 4)", "laurent_series(1/sqrt(z^2), z, 0, 2, 2)", "residue(1/sqrt(z^2), z, 0)",
		"pole_order(1/sqrt(z^2), z, 0)", "residue(1/sqrt((z-1)^2), z, 1)",
	} {
		if out, _, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText); err == nil {
			t.Errorf("%s = %q, want no expansion", input, out)
		}
	}
	for input, want := range map[string]string{
		"series(sqrt(x^2), x, 1, 3)": "= 1 + (x - 1)",
		"series(sqrt(x^4), x, 0, 4)": "= x^2",
		"residue(1/z, z, 0)":         "= 1",
	} {
		out, _, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil || !strings.HasSuffix(strings.TrimSpace(out), want) {
			t.Errorf("%s: %q, %v; want ... %s", input, out, err, want)
		}
	}
	run := runAlgebraJSON(t, "series", "sqrt(x^2)", "x", "0", "3", "--output", "json")
	if run.obj.Status == "ok" {
		t.Errorf("series sqrt(x^2) at 0: %s", run.raw)
	}
}

func TestAuditSolveInverseTrigEndpoints(t *testing.T) {
	for equation, want := range map[string]string{
		"asin(x)=pi/2": "[1]", "asin(x)=-pi/2": "[-1]", "acos(x)=0": "[1]", "acos(x)=pi": "[-1]",
		"atan(x)=pi/2": "[]", "arctan(x)=-pi/2": "[]", "atan(2*x)=pi/2": "[]",
		"tan(x)=i": "[]", "tan(x)=-i": "[]", "tan(2*x)=i": "[]",
		"sqrt(x)=x-2": "[4]", "(x^2-1)/(x-1)=2": "[]",
	} {
		obj := runAlgebraOK(t, "solve", equation, "x", "--output", "json")
		if strings.ReplaceAll(obj.Result, " ", "") != want {
			t.Errorf("solve %q = %s, want %s", equation, obj.Result, want)
		}
	}
}
