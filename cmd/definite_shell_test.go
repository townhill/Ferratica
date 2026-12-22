package cmd

import (
	"encoding/json"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// int(f, x, a, b) and defint(f, x, a, b) of the REPL and of call answer what the defint subcommand
// answers.

func TestReplDefiniteIntegrals(t *testing.T) {
	polynomial.ClearAssumptions()
	for input, want := range map[string]string{
		"int(x^2, x, 0, 1)":                   "∫_{0}^{1} x^2 dx = 1/3\n\n",
		"int(log(x), x, 0, 1)":                "∫_{0}^{1} log(x) dx = -1\n\n",
		"int(x*exp(-x), x, 0, infinity)":      "∫_{0}^{infinity} x*exp(-x) dx = 1\n\n",
		"int(exp(-x^2), x, -oo, oo)":          "∫_{-oo}^{oo} exp(-x^2) dx = sqrt(pi)\n\n",
		"int(1/(x+y), y, 1, 2)":               "∫_{1}^{2} 1/(x+y) dy = log(x + 2) - log(x + 1)\nNote: this holds for x > -1.\n\n",
		"int(1/x, x, 0, 1)":                   "∫_{0}^{1} 1/x dx = oo\nNote: the integral diverges.\n\n",
		"int(1/x, x, -1, 1)":                  "∫_{-1}^{1} 1/x dx = undefined\nNote: the integral diverges, and not to oo or -oo.\n\n",
		"int(x^x, x, 0, 1)":                   "Error: definite integration unsupported for this integrand: no antiderivative was found\n\n",
		"defint(log(x), x, 0, 1)":             "defint(log(x), x, 0, 1) = -1\n\n",
		"defint(1/(x+y), y, 1, 2)":            "defint(1/(x+y), y, 1, 2) = log(x + 2) - log(x + 1)\nNote: this holds for x > -1.\n\n",
		"iterated_integral(1/(x+y), y, 1, 2)": "iterated_integral(1/(x+y), y, 1, 2) = log(x + 2) - log(x + 1)\nNote: this holds for x > -1.\n\n",
	} {
		if got := runReplInputs(t, input); got != want {
			t.Errorf("%s:\n got %q\nwant %q", input, got, want)
		}
	}
}

func TestReplDefiniteIntegralsLaTeX(t *testing.T) {
	polynomial.ClearAssumptions()
	for input, want := range map[string]string{
		"int(1/x, x, 0, 1)":                   "$\\int_{0}^{1} \\frac{1}{x}\\,dx = \\infty$\n% Note: the integral diverges.",
		"int(exp(-x), x, 0, oo)":              "$\\int_{0}^{\\infty} e^{-x}\\,dx = 1$",
		"int(exp(x), x, -oo, 0)":              "$\\int_{-\\infty}^{0} e^{x}\\,dx = 1$",
		"int(1/(x+y), y, 1, 2)":               "\n% Note: this holds for x > -1.",
		"defint(1/x, x, 0, 1)":                "defint(1/x, x, 0, 1) = $\\infty$\n% Note: the integral diverges.",
		"defint(1/x, x, -1, 1)":               "defint(1/x, x, -1, 1) = $\\text{undefined}$\n% Note: the integral diverges, and not to oo or -oo.",
		"iterated_integral(1/(x+y), y, 1, 2)": "\n% Note: this holds for x > -1.",
	} {
		if got := runReplInputs(t, "output latex", input); !strings.Contains(got, want) {
			t.Errorf("%s: %q does not contain %q", input, got, want)
		}
	}
	if got := runReplInputs(t, "output png", "int(x, x, 0, 1)"); !strings.Contains(got, "png output is not supported") {
		t.Errorf("png: %q", got)
	}
}

// The variable of integration is bound: an assumption about it does not apply. One about another
// symbol does.
func TestReplDefiniteIntegralsUnderAssumptions(t *testing.T) {
	polynomial.ClearAssumptions()
	t.Cleanup(polynomial.ClearAssumptions)
	got := runReplInputs(t, "assume(x > 0)", "assume(a < 0)", "int(abs(x), x, -1, 1)", "defint(sqrt(x^2), x, -1, 2)",
		"iterated_integral(abs(x), x, -1, 1)", "int(1/(x+y), y, 1, 2)", "int(exp(-a*x), x, 0, oo)", "assumptions()")
	for _, want := range []string{
		"∫_{-1}^{1} abs(x) dx = 1\n\n", "defint(sqrt(x^2), x, -1, 2) = 5/2\n", "iterated_integral(abs(x), x, -1, 1) = 1\n",
		"dy = log(x + 2) - log(x + 1)\n\n", "exp(-a*x) dx = oo\nNote: the integral diverges.\n", "x: real, positive", "a: real, negative",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("no %q in %q", want, got)
		}
	}
}

func TestReplDefiniteTraceShowsThePieces(t *testing.T) {
	polynomial.ClearAssumptions()
	for input, wants := range map[string][]string{
		"int(1/(x+y), y, 1, 2, trace)": {"Symbolic Definite Integral Trace", "not by endpoint subtraction", "Pieces Between Singular Points", "→ (1, 2)", "→ log(x+y)", "→ x > -1", "Exact definite value found."},
		"int(1/x, x, 0, 1, trace)":     {"Pieces Between Singular Points", "→ (0, 1)", "The integral diverges.", "= oo"},
		"int(x^x, x, 0, 1, trace)":     {"no antiderivative was found", "→ unsupported", "Error: "},
		"int(x^2, x, 0, 1, steps)":     {"PROBLEM", "∫_{0}^{1} x^2 dx = 1/3"},
	} {
		got := runReplInputs(t, input)
		for _, want := range wants {
			if !strings.Contains(got, want) {
				t.Errorf("%s: no %q in %s", input, want, got)
			}
		}
		if strings.Count(got, "[Result]") > 1 {
			t.Errorf("%s prints the result twice: %s", input, got)
		}
	}
	if got := runReplInputs(t, "int(1/x, x, 0, 1, trace)"); strings.Contains(got, "Exact definite value found.") {
		t.Errorf("a divergent integral has no value: %s", got)
	}
}

func TestCatalogueDefiniteIntegrals(t *testing.T) {
	registerCatalogue()
	polynomial.ClearAssumptions()
	type output struct {
		Status              string         `json:"status"`
		Error               string         `json:"error"`
		Result              string         `json:"result"`
		ResultLaTeX         string         `json:"result_latex"`
		Value               any            `json:"value"`
		NumericValue        *evalValueJSON `json:"numeric_value"`
		Conditions          []string       `json:"conditions"`
		CondLaTeX           []string       `json:"conditions_latex"`
		Convergence         string         `json:"convergence"`
		Method              string         `json:"method"`
		Antiderivative      string         `json:"antiderivative"`
		AntiderivativeLaTeX string         `json:"antiderivative_latex"`
	}
	call := func(text string) (out output) {
		run := runAlgebraJSON(t, "call", "--output", "json", text)
		if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
			t.Fatal(err)
		}
		return out
	}
	for _, name := range []string{"int", "defint"} {
		if out := call(name + "(log(x), x, 0, 1)"); out.Status != "ok" || out.Result != "-1" || out.Value != "-1" || out.ResultLaTeX != "-1" ||
			out.NumericValue == nil || out.Convergence != "convergent" || out.Method != "ftc_limits" || out.Antiderivative == "" || out.AntiderivativeLaTeX == "" {
			t.Errorf("%s, improper: %+v", name, out)
		}
		if out := call(name + "(1/(x+y), y, 1, 2)"); out.Status != "ok" || strings.Join(out.Conditions, ", ") != "x > -1" || len(out.CondLaTeX) != 1 || out.NumericValue != nil {
			t.Errorf("%s, with a parameter: %+v", name, out)
		}
		if out := call(name + "(1/x, x, 0, 1)"); out.Status != "ok" || out.Result != "oo" || out.Convergence != "divergent" || out.NumericValue != nil {
			t.Errorf("%s, divergent: %+v", name, out)
		}
		if out := call(name + "(x^x, x, 0, 1)"); out.Status != "unsupported" || out.Result != "" || !strings.Contains(out.Error, "no antiderivative was found") {
			t.Errorf("%s, declined: %+v", name, out)
		}
		if out := call(name + "(x+, x, 0, 1)"); out.Status != "error" {
			t.Errorf("%s, unreadable: %+v", name, out)
		}
	}
	for _, text := range []string{"defint(x, x, 0)", "defint(x, x, 0, 1, trce)", "defint(x, 2, 0, 1)"} {
		if out := call(text); out.Status != "error" {
			t.Errorf("%s: %+v", text, out)
		}
	}
}
