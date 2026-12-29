package cmd

import (
	"encoding/json"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// `integrate --output json`: "answer_latex" (the antiderivative in LaTeX, from the answer already
// computed) and "stopped_at_time_limit" (a search stopped at --time-limit, as opposed to one that ran
// to its end without a verdict).

// latexStoppedJSONObject is the part of the object these tests read, with the raw keys to tell an
// absent field from an empty one.
type latexStoppedJSONObject struct {
	Status             string `json:"status"`
	Answer             string `json:"answer"`
	AnswerLaTeX        string `json:"answer_latex"`
	StoppedAtTimeLimit bool   `json:"stopped_at_time_limit"`
	keys               map[string]json.RawMessage
}

// runIntegrateJSON runs `integrate --output json` on expr with the given limit and decodes the object.
func runIntegrateJSON(t *testing.T, expr string, limit time.Duration) (latexStoppedJSONObject, string, error) {
	t.Helper()
	outputSyntaxFlag, timeLimitFlag = "json", limit
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{expr, "x"}) })
	var got latexStoppedJSONObject
	if err := json.Unmarshal([]byte(out), &got); err != nil {
		t.Fatalf("%s: not JSON: %v\n%s", expr, err, out)
	}
	if err := json.Unmarshal([]byte(out), &got.keys); err != nil {
		t.Fatalf("%s: not a JSON object: %v\n%s", expr, err, out)
	}
	return got, out, runErr
}

// TestIntegrateJSONAnswerLaTeX: an antiderivative carries "answer_latex", which is the answer text
// typeset (so the right-hand side of the --output latex equation), with no integral sign and no
// delimiters.
func TestIntegrateJSONAnswerLaTeX(t *testing.T) {
	evalTestFlags(t)
	for _, tc := range []struct{ expr, want string }{
		{"1/x", `\log\left(x\right)`},
		{"x*exp(x)", `(x - 1) \cdot e^{x}`},
		{"x^2", `\frac{1}{3} \cdot x^{3}`},
		{"cos(x)", `\sin\left(x\right)`},
		{"1/(x^2+1)", `\arctan\left(x\right)`},
	} {
		got, out, err := runIntegrateJSON(t, tc.expr, 0)
		if err != nil || got.Status != "antiderivative" {
			t.Errorf("%s: unexpected object (%v): %s", tc.expr, err, out)
			continue
		}
		if got.AnswerLaTeX != tc.want {
			t.Errorf("%s: answer_latex = %q, want %q", tc.expr, got.AnswerLaTeX, tc.want)
		}
		if got.AnswerLaTeX != polynomial.AnswerLaTeX(got.Answer) {
			t.Errorf("%s: answer_latex %q is not the answer %q typeset", tc.expr, got.AnswerLaTeX, got.Answer)
		}
		if strings.Contains(got.AnswerLaTeX, `\int`) || strings.Contains(got.AnswerLaTeX, "$") {
			t.Errorf("%s: answer_latex is not the antiderivative alone: %q", tc.expr, got.AnswerLaTeX)
		}
	}
}

// TestIntegrateJSONAnswerLaTeXMatchesLaTeXOutput: the field is what --output latex prints after "= ",
// for elementary, special-function and unverified-shape answers alike. That holds for answers the
// two notations write alike, as these are; TestIntegrateJSONAnswerLaTeXNotation has the others.
func TestIntegrateJSONAnswerLaTeXMatchesLaTeXOutput(t *testing.T) {
	evalTestFlags(t)
	for _, expr := range []string{"x*exp(x)", "1/(x^3+1)", "exp(-x^2)", "sin(x)/x", "sqrt(x^2+1)", "x^a*(1-x)^b"} {
		got, out, err := runIntegrateJSON(t, expr, 0)
		if err != nil || got.Status != "antiderivative" || got.AnswerLaTeX == "" {
			t.Errorf("%s: unexpected object (%v): %s", expr, err, out)
			continue
		}
		outputSyntaxFlag = "latex"
		var runErr error
		equation := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{expr, "x"}) })
		if runErr != nil {
			t.Errorf("%s: --output latex failed: %v", expr, runErr)
			continue
		}
		line := strings.SplitN(equation, "\n", 2)[0]
		prefix := `$\int ` + polynomial.FormatExpressionInlineLaTeX(expr) + `\,dx = `
		if !strings.HasPrefix(line, prefix) || !strings.HasSuffix(line, "$") {
			t.Errorf("%s: unexpected --output latex line %q", expr, line)
			continue
		}
		if rhs := strings.TrimSuffix(strings.TrimPrefix(line, prefix), "$"); rhs != got.AnswerLaTeX {
			t.Errorf("%s: answer_latex %q differs from the --output latex right-hand side %q", expr, got.AnswerLaTeX, rhs)
		}
	}
}

// TestIntegrateJSONAnswerLaTeXNotation: "answer_latex" is written in the notation of the algebra
// subcommands' *_latex fields (polynomial.AnswerLaTeX), so an absolute value, a cube root and a sum
// over roots look the same whichever command produced them. The text output of --output latex
// keeps its own form.
func TestIntegrateJSONAnswerLaTeXNotation(t *testing.T) {
	evalTestFlags(t)
	for _, tc := range []struct{ expr, want string }{
		{"abs(x)", `\frac{1}{2} \cdot x \cdot \left|x\right|`},
		{"x^(1/3)", `\frac{3}{4} \cdot x \cdot \sqrt[3]{x}`},
		{"1/(x^5-x+1)", `\sum_{z \,:\, -2869 \cdot z^{5} - 160 \cdot z^{3} + 80 \cdot z^{2} - 15 \cdot z + 1 = 0} z \cdot \log\left((-4 \cdot z + 1) \cdot x + 5 \cdot z\right)`},
	} {
		got, out, err := runIntegrateJSON(t, tc.expr, 0)
		if err != nil || got.Status != "antiderivative" {
			t.Errorf("%s: unexpected object (%v): %s", tc.expr, err, out)
			continue
		}
		if got.AnswerLaTeX != tc.want {
			t.Errorf("%s: answer_latex\n got %s\nwant %s", tc.expr, got.AnswerLaTeX, tc.want)
		}
	}
}

// TestIntegrateJSONNoAnswerLaTeXWithoutAntiderivative: an undecided integral, a proved non-elementary
// one, a stopped search and an error have no "answer_latex".
func TestIntegrateJSONNoAnswerLaTeXWithoutAntiderivative(t *testing.T) {
	evalTestFlags(t)
	keepSilenceFlags(t)
	for _, tc := range []struct {
		expr   string
		limit  time.Duration
		status string
	}{
		{"x^x*(log(x^2)/2+1)", 0, "undecided"}, // elementary only where log(x^2) = 2*log(x)
		{"exp(x^2)*log(x)", 0, "non_elementary"},
		{"exp(x)/(x^2+1)^(1/3)", 0, ""}, // whatever the verdict, never an antiderivative
		{"x*exp(x)", time.Nanosecond, "undecided"},
		{"nosuchfunction(x)", 0, "error"},
	} {
		got, out, _ := runIntegrateJSON(t, tc.expr, tc.limit)
		if got.Status == "antiderivative" || (tc.status != "" && got.Status != tc.status) {
			t.Errorf("%s: status %q, want %q: %s", tc.expr, got.Status, tc.status, out)
			continue
		}
		if _, ok := got.keys["answer_latex"]; ok {
			t.Errorf("%s: status %q has answer_latex: %s", tc.expr, got.Status, out)
		}
	}
}

// TestIntegrateJSONStoppedAtTimeLimit: the flag is true exactly for a search stopped at the limit. A
// search that ran to its end is false whatever its status, in particular when it is undecided too,
// which is the case the flag separates from a stopped one.
func TestIntegrateJSONStoppedAtTimeLimit(t *testing.T) {
	evalTestFlags(t)
	keepSilenceFlags(t)
	for _, tc := range []struct {
		expr    string
		limit   time.Duration
		status  string
		stopped bool
	}{
		{"x*exp(x)", time.Nanosecond, "undecided", true},
		{"x^x*(log(x^2)/2+1)", time.Nanosecond, "undecided", true},
		{"x^x*(log(x^2)/2+1)", 0, "undecided", false},
		{"x^x*(log(x^2)/2+1)", time.Hour, "undecided", false},
		{"exp(x^2)*log(x)", time.Hour, "non_elementary", false},
		{"x*exp(x)", 0, "antiderivative", false},
		{"x*exp(x)", time.Hour, "antiderivative", false},
		{"nosuchfunction(x)", 0, "error", false},
	} {
		got, out, _ := runIntegrateJSON(t, tc.expr, tc.limit)
		if _, ok := got.keys["stopped_at_time_limit"]; !ok {
			t.Errorf("%s (limit %v): the object has no stopped_at_time_limit: %s", tc.expr, tc.limit, out)
		}
		if got.Status != tc.status || got.StoppedAtTimeLimit != tc.stopped {
			t.Errorf("%s (limit %v): status %q stopped %v, want %q %v: %s", tc.expr, tc.limit, got.Status, got.StoppedAtTimeLimit, tc.status, tc.stopped, out)
		}
	}
}

// TestIntegrateJSONInvalidVariableHasStoppedFlag: the error object of an invalid variable, printed
// before any search, has the flag too, and it is false.
func TestIntegrateJSONInvalidVariableHasStoppedFlag(t *testing.T) {
	evalTestFlags(t)
	keepSilenceFlags(t)
	outputSyntaxFlag = "json"
	out := captureStdoutRepl(t, func() { _ = integrateCmd.RunE(integrateCmd, []string{"x^2", "2"}) })
	var keys map[string]json.RawMessage
	if err := json.Unmarshal([]byte(out), &keys); err != nil {
		t.Fatalf("not a JSON object: %v\n%s", err, out)
	}
	if string(keys["status"]) != `"error"` || string(keys["stopped_at_time_limit"]) != "false" {
		t.Errorf("unexpected error object: %s", out)
	}
	if _, ok := keys["answer_latex"]; ok {
		t.Errorf("an error object has answer_latex: %s", out)
	}
}
