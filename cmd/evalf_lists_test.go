package cmd

import (
	"slices"
	"strings"
	"testing"
)

// The value of operations on lists holds where their conditions do, and where every part of the input has a
// value: at the other points it must not be printed as certain.
func TestEvalfListsAtEachPoint(t *testing.T) {
	points := writeEvalPoints(t, `[{"x":0},{"x":2},{"x":1}]`)
	for in, want := range map[string][]string{
		"det(inverse([[x,0],[0,1/x]]))": {"error", "1.00e+00", "1.00e+00"},
		"rank([[x]])":                   {"0.0", "1.00e+00", "1.00e+00"},
		"rank([[x,1],[1,x]])":           {"2.00e+00", "2.00e+00", "1.00e+00"},
		"inverse([[x,1],[1,1]])":        {"[[-1.00e+00 1.00e+00] [1.00e+00 0.0]]", "[[1.00e+00 -1.00e+00] [-1.00e+00 2.00e+00]]", "error"},
		// the inverse is written with x - 1 below the line, and has a value at 1 all the same
		"inverse([[sqrt(x)+1]])": {"[[1.00e+00]]", "[[4.14e-01]]", "[[5.00e-01]]"},
		// no condition is reported for these
		"dot([x],[1/x])":            {"error", "1.00e+00", "1.00e+00"},
		"dot([1]/dot([x],[1]),[x])": {"error", "1.00e+00", "1.00e+00"},
		"trace([[1,1/x],[0,1]])":    {"error", "2.00e+00", "2.00e+00"},
		"0*[log(x)]":                {"error", "[0.0]", "[0.0]"},
		"[x,1]+[1,x]":               {"[1.00e+00 1.00e+00]", "[3.00e+00 3.00e+00]", "[2.00e+00 2.00e+00]"},
	} {
		out := evalfWith(t, in, "--digits", "3", "--eval-points", points)
		got := make([]string, len(out.Values))
		for i, v := range out.Values {
			got[i] = v.text()
		}
		if out.Status != "ok" || !slices.Equal(got, want) {
			t.Errorf("%s: %q, want %q (%s %s)", in, got, want, out.Status, out.Error)
		}
	}
	if out := evalfWith(t, "rank([[x]])"); out.Status != "error" || !strings.Contains(out.Error, "unbound symbol x") {
		t.Errorf("rank([[x]]) without a point: %+v", out)
	}
}

func TestCompileListsAtEachPoint(t *testing.T) {
	points := writeTempText(t, "points.json", "[[0],[2],[1]]")
	for in, want := range map[string]string{
		"rank([[x]])":                 "[null, 1, 1]",
		"dot([x],[1/x])":              "[null, 1, 1]",
		"trace([[1,1/x],[0,1]])":      "[null, 2, 2]",
		"det(inverse([[x,1],[1,1]]))": "[-1, 1, null]",
	} {
		if got := runAlgebraOK(t, "compile", in, "--vars", "x", "--points", points, "--output", "json"); got.Result != want {
			t.Errorf("%s: %v, want %s", in, got.Result, want)
		}
	}
}

// x*(1/x) comes close to 1 at 0 and has no value there.
func TestListsKeepTheirPoles(t *testing.T) {
	if got := runAlgebraJSON(t, "minimize", "dot([x],[1/x])+x^2", "--vars", "x", "--output", "json"); got.obj.Result != "1" || !strings.Contains(got.raw, `"attained":false`) {
		t.Errorf("minimize: %s", got.raw)
	}
	if got := runAlgebraJSON(t, "critical", "dot([x],[1/x])+x^2", "--vars", "x", "--output", "json"); got.obj.Status != "ok" || strings.Contains(got.raw, `"point":`) {
		t.Errorf("critical: %s", got.raw)
	}
	data := writeTempText(t, "data.json", "[[0,0],[1,2],[2,2]]")
	for _, args := range [][]string{
		{"subs", "dot([x],[1/x])", "x=0"},
		{"fit", "a*rank([[x]])", "--vars", "x", "--parameters", "a", "--data", data},
	} {
		if run := runAlgebraJSON(t, append(args, "--output", "json")...); run.obj.Status != "unsupported" {
			t.Errorf("%q: %v", args, run.raw)
		}
	}
}
