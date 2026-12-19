package cmd

import (
	"strings"
	"testing"
)

// The variable of integration is checked once, by validateIntegrationVariable, for `integrate expr var`,
// `integrate "int(expr, var)"` and the REPL's int(...) (integration_variable.go).

func TestValidateIntegrationVariable(t *testing.T) {
	valid := []string{"x", "t", "x1", "x_1", "_", "_x", "$", "$x", "α", "θ", "xα", "E", "Pi", "PI", "EulerGamma",
		"eulergamma", "sin", "exp", "log", "Ei", "int", "inf", "pi2", "e1", "ii", "In"}
	for _, name := range valid {
		if err := validateIntegrationVariable(name); err != nil {
			t.Errorf("validateIntegrationVariable(%q) = %v, want nil", name, err)
		}
	}
	invalid := map[string]string{
		"1x":   "not a single identifier",
		"":     "not a single identifier",
		" x":   "not a single identifier",
		"x ":   "not a single identifier",
		"x y":  "not a single identifier",
		"x+1":  "not a single identifier",
		"x*y":  "not a single identifier",
		"2":    "not a single identifier",
		"2i":   "not a single identifier",
		"f(x)": "not a single identifier",
		"x.y":  "not a single identifier",
		"e":    "e is Euler's number",
		"i":    "i is the imaginary unit",
		"I":    "I is the imaginary unit",
		"pi":   "pi is the constant pi",
		"π":    "π is the constant pi",
	}
	for name, why := range invalid {
		err := validateIntegrationVariable(name)
		if err == nil {
			t.Errorf("validateIntegrationVariable(%q) = nil, want an error", name)
			continue
		}
		if msg := err.Error(); !strings.Contains(msg, "invalid variable of integration") || !strings.Contains(msg, why) {
			t.Errorf("validateIntegrationVariable(%q) = %q, want it to name the variable and say %q", name, msg, why)
		}
	}
}

// TestValidateIntegrationVariableAcceptsStudioNames: Ferratica Studio sends any name matching
// ^[A-Za-z][A-Za-z0-9_]*$ of at most 64 characters except e, i, I and pi, and every one must stay valid.
// All names of one and two characters are checked, and long ones built from every character.
func TestValidateIntegrationVariableAcceptsStudioNames(t *testing.T) {
	const letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
	const rest = letters + "0123456789_"
	excluded := map[string]bool{"e": true, "i": true, "I": true, "pi": true}
	check := func(name string) {
		if excluded[name] {
			return
		}
		if err := validateIntegrationVariable(name); err != nil {
			t.Errorf("Studio name %q rejected: %v", name, err)
		}
	}
	for _, a := range letters {
		check(string(a))
		for _, b := range rest {
			check(string(a) + string(b))
		}
	}
	for i, a := range letters {
		name := string(a) + strings.Repeat(string(rest[i%len(rest)]), 62) + string(rest[(i*7)%len(rest)])
		if len(name) != 64 {
			t.Fatalf("built a name of %d characters", len(name))
		}
		check(name)
	}
}

func TestParseIntegralArgsChecksTheVariable(t *testing.T) {
	cases := []struct {
		args              []string
		wantExpr, wantVar string
		wantErr           string
	}{
		{[]string{"x^2", "x"}, "x^2", "x", ""},
		{[]string{"int(x*sin(x), x)"}, "x*sin(x)", "x", ""},
		{[]string{"int( x^2 , y )"}, "x^2", "y", ""},
		{[]string{"int(polylog(2,x), x)"}, "polylog(2,x)", "x", ""},
		{[]string{"int($x^2, $x)"}, "$x^2", "$x", ""},
		{[]string{"x*exp(x)"}, "x*exp(x)", "x", ""},
		// Before the check these were read as integrands in x: the whole text int(x, 1x).
		{[]string{"int(x, 1x)"}, "x", "1x", `invalid variable of integration "1x"`},
		{[]string{"int(pi^2, pi)"}, "pi^2", "pi", `"pi": pi is the constant pi`},
		{[]string{"int(x, x y)"}, "x", "x y", `invalid variable of integration "x y"`},
		{[]string{"int(x, )"}, "x", "", `invalid variable of integration ""`},
		{[]string{"x", "1x"}, "x", "1x", `invalid variable of integration "1x"`},
		{[]string{"e^2", "e"}, "e^2", "e", `"e": e is Euler's number`},
	}
	for _, tc := range cases {
		expr, varName, err := parseIntegralArgs(tc.args)
		if expr != tc.wantExpr || varName != tc.wantVar {
			t.Errorf("parseIntegralArgs(%q) = (%q, %q), want (%q, %q)", tc.args, expr, varName, tc.wantExpr, tc.wantVar)
		}
		if (err == nil) != (tc.wantErr == "") || (err != nil && !strings.Contains(err.Error(), tc.wantErr)) {
			t.Errorf("parseIntegralArgs(%q): error %v, want %q", tc.args, err, tc.wantErr)
		}
	}
}

func TestParseIntegralArgsReplChecksTheVariable(t *testing.T) {
	for _, input := range []string{"int(x^2, x)", "int(x^2, $x)", "int(α^2, α)", "int(x^2, x, 0, 1)", "int(x^2, t, trace)"} {
		if _, err := parseIntegralArgsRepl(input); err != nil {
			t.Errorf("parseIntegralArgsRepl(%q) = %v, want nil", input, err)
		}
	}
	for input, want := range map[string]string{
		"int(x, 1x)":               `invalid variable of integration "1x"`,
		"int(pi^2, pi)":            `"pi": pi is the constant pi`,
		"int(x, e)":                `"e": e is Euler's number`,
		"int(x, I, 0, 1)":          `"I": I is the imaginary unit`,
		"int(x, π)":                `"π": π is the constant pi`,
		"int(x, )":                 `invalid variable of integration ""`,
		"int(x, x+1, 0, 1, steps)": `invalid variable of integration "x+1"`,
	} {
		if _, err := parseIntegralArgsRepl(input); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("parseIntegralArgsRepl(%q) = %v, want an error containing %q", input, err, want)
		}
	}
}

// TestIntegrateLaTeXTypesetsPi: --output latex writes pi as \pi, in the integrand and in the answer.
func TestIntegrateLaTeXTypesetsPi(t *testing.T) {
	evalTestFlags(t)
	outputSyntaxFlag = "latex"
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"sin(x^2)", "x"}) })
	if runErr != nil {
		t.Fatal(runErr)
	}
	want := `$\int \sin\left(x^{2}\right)\,dx = \frac{1}{\sqrt{\frac{2}{\pi}}} \cdot \operatorname{FresnelS}\left(\sqrt{\frac{2}{\pi}} \cdot x\right)$` + "\n"
	if out != want {
		t.Errorf("integrate sin(x^2) x --output latex:\n got %q\nwant %q", out, want)
	}
	out = captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"cos(pi*x)", "x"}) })
	if runErr != nil {
		t.Fatal(runErr)
	}
	if !strings.Contains(out, `\cos\left(\pi \cdot x\right)\,dx`) || strings.Contains(out, "{pi}") || strings.Contains(out, " pi ") {
		t.Errorf("integrate cos(pi*x) x --output latex: %q does not typeset pi", out)
	}
}
