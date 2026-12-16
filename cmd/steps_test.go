package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The steps argument of int(...) (Ferratica-2tlmv).
func TestParseIntegralArgsReplSteps2tlmv(t *testing.T) {
	for _, tc := range []struct {
		input        string
		bounds       bool
		lower, upper string
	}{
		{"int(x^2, x, steps)", false, "", ""},
		{"int(sin(x)/x, x, STEPS)", false, "", ""},
		{"int(x^2, x, 0, 1, steps)", true, "0", "1"},
		{"int(exp(t), t, -1, 2, Steps)", true, "-1", "2"},
	} {
		req, err := parseIntegralArgsRepl(tc.input)
		if err != nil {
			t.Fatalf("%s: %v", tc.input, err)
		}
		if !req.EnableSteps || req.EnableTrace || req.HasBounds != tc.bounds || req.Lower != tc.lower || req.Upper != tc.upper {
			t.Fatalf("%s: %+v", tc.input, req)
		}
	}
	for _, input := range []string{"int(x, x, foo)", "int(x, x, 0, 1, foo)"} {
		_, err := parseIntegralArgsRepl(input)
		if err == nil || !strings.Contains(err.Error(), "steps") {
			t.Fatalf("%s: error %v should name the steps argument", input, err)
		}
	}
	req, err := parseIntegralArgsRepl("int(x, x, trace)")
	if err != nil || !req.EnableTrace || req.EnableSteps {
		t.Fatalf("trace: %+v, %v", req, err)
	}
}

// The steps report's ship answer is reused only for a text answer without a trace.
func TestStepsShipAnswerReuse2tlmv(t *testing.T) {
	rep := &polynomial.StepsReport{ShipText: "(1/3)*x^3"}
	if got, ok := stepsShipAnswer(rep, polynomial.OutputSyntaxText, false); !ok || got != rep.ShipText {
		t.Fatalf("text: %q %v", got, ok)
	}
	for _, tc := range []struct {
		rep    *polynomial.StepsReport
		syntax polynomial.OutputSyntax
		trace  bool
	}{
		{nil, polynomial.OutputSyntaxText, false},
		{rep, polynomial.OutputSyntaxText, true},
		{rep, polynomial.OutputSyntaxLaTeX, false},
		{rep, polynomial.OutputSyntaxPNG, false},
	} {
		if _, ok := stepsShipAnswer(tc.rep, tc.syntax, tc.trace); ok {
			t.Fatalf("reused for %+v", tc)
		}
	}
}
