package cmd

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func anyList(list []string) any {
	if len(list) == 0 {
		return nil
	}
	return list
}

// transformAnswer is the JSON of call.
func transformAnswer(call string) *algebraJSON {
	out := &algebraJSON{Status: "ok"}
	if err := evaluateCatalogue(call, out); err != nil {
		out.Status, out.Error = "unsupported", err.Error()
		if errors.As(err, new(errAlgebraInput)) {
			out.Status = "error"
		}
	}
	return out
}

func TestTransformCallsReportConditionsAndNotes(t *testing.T) {
	for _, row := range []struct {
		call, result string
		conditions   []string
		note         string
	}{
		{"laplace(t^n,t,s)", "gamma(n + 1)/s^(n + 1)", []string{"n > -1", "s > 0"}, ""},
		{"ilaplace(exp(-a*sqrt(s))/s,s,t)", "erfc(a/(2*sqrt(t)))", []string{"a > 0"}, ""},
		{"fourier(1/(1+t^2),t,w)", "pi*exp(-abs(w))", nil, ""},
		{"fourier(sin(t)/t,t,w)", "(1/2)*pi*(sign(w + 1) - sign(w - 1))", nil, "L^2"},
		{"inverse_fourier(sech(w),w,t)", "(1/2)*sech((1/2)*pi*t)", nil, ""},
		{"mellin(1/(1+x),x,s)", "pi/sin(pi*s)", []string{"s > 0", "s < 1"}, ""},
		{"inverse_mellin(gamma(s),s,x)", "exp(-x)", []string{"s > 0"}, ""},
	} {
		out := transformAnswer(row.call)
		if out.Status != "ok" || out.Result != row.result || fmt.Sprint(out.Conditions) != fmt.Sprint(anyList(row.conditions)) {
			t.Errorf("%s: %s %q %v %s", row.call, out.Status, out.Result, out.Conditions, out.Error)
		}
		if (row.note == "") != (out.Note == "") || !strings.Contains(out.Note, row.note) {
			t.Errorf("%s: note %q", row.call, out.Note)
		}
		text, handled, err := executeStandaloneCommandRepl(row.call, polynomial.OutputSyntaxText)
		if !handled || err != nil || !strings.Contains(text, " = "+row.result) {
			t.Errorf("%s in the shell: %q, %v", row.call, text, err)
		}
		for _, c := range row.conditions {
			if !strings.Contains(text, c) {
				t.Errorf("%s in the shell does not state %s: %q", row.call, c, text)
			}
		}
	}
}

func TestTransformMissIsUnsupported(t *testing.T) {
	for call, status := range map[string]string{
		"fourier(tan(t),t,w)":           "unsupported",
		"inverse_fourier(log(w),w,t)":   "unsupported",
		"ifourier(tan(w),w,t)":          "unsupported",
		"laplace(cos(t)/t,t,s)":         "unsupported",
		"inverse_laplace(sqrt(s),s,t)":  "unsupported",
		"mellin(exp(x),x,s)":            "unsupported",
		"inverse_mellin(gamma(s)^2,s)":  "unsupported",
		"fourier(1/t+w,t,w)":            "error",
		"mellin(exp(-x),x,s,t)":         "error",
		"inverse_fourier(1/w,w,t,nope)": "error",
	} {
		if out := transformAnswer(call); out.Status != status {
			t.Errorf("%s: status %s (%s), want %s", call, out.Status, out.Error, status)
		}
	}
}
