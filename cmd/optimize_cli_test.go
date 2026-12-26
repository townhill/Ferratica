package cmd

import (
	"encoding/json"
	"math"
	"os"
	"reflect"
	"regexp"
	"strings"
	"testing"
	"time"
)

// minimize and maximize (optimize_cli.go), and critical --interval (vector_calculus_cli.go).

// optimizeObject runs a command and drops the fields that every command has, but status.
func optimizeObject(t *testing.T, args ...string) map[string]any {
	t.Helper()
	obj, raw := latexObject(t, args...)
	for _, name := range []string{"command", "input", "elapsed_seconds", "version"} {
		if _, has := obj[name]; !has {
			t.Errorf("%v: no field %s: %s", args, name, raw)
		}
		delete(obj, name)
	}
	return obj
}

// sameJSON compares an object with the JSON text of the one that is wanted.
func sameJSON(t *testing.T, args []string, got map[string]any, want string) {
	t.Helper()
	var wanted map[string]any
	if err := json.Unmarshal([]byte(want), &wanted); err != nil {
		t.Fatalf("%v: %v", want, err)
	}
	if !reflect.DeepEqual(got, wanted) {
		text, _ := json.Marshal(got)
		t.Errorf("%v:\n got %s\nwant %s", args, text, want)
	}
}

func TestOptimizeCLIExact(t *testing.T) {
	const line = `"method": "critical points and limits"`
	for _, c := range []struct {
		args []string
		want string
	}{
		{[]string{"maximize", "x/(x^2+1)", "--vars", "x"}, `{"status": "ok", "attained": true, "value": "1/2", "value_latex": "\\frac{1}{2}", "numeric_value": 0.5,
			"result": "1/2", "result_latex": "\\frac{1}{2}", "points": [{"point": {"x": "1"}, "point_latex": {"x": "1"}, "on_boundary": false}], "all_points": true,
			"global": true, "variables": ["x"], "where": [], ` + line + `}`},
		{[]string{"minimize", "x^4-x^2", "--vars", "x", "--where", "-1/2 <= x", "--where", "x <= 2"}, `{"status": "ok", "attained": true, "value": "-1/4", "value_latex": "\\frac{-1}{4}",
			"numeric_value": -0.25, "result": "-1/4", "result_latex": "\\frac{-1}{4}", "points": [{"point": {"x": "sqrt(2)/2"}, "point_latex": {"x": "\\frac{\\sqrt{2}}{2}"}, "on_boundary": false}],
			"all_points": true, "global": true, "variables": ["x"], "where": ["-1/2 <= x", "x <= 2"], ` + line + `}`},
		{[]string{"minimize", "x^2+y^2", "--vars", "x,y", "--where", "x+y = 1"}, `{"status": "ok", "attained": true, "value": "1/2", "value_latex": "\\frac{1}{2}", "numeric_value": 0.5,
			"result": "1/2", "result_latex": "\\frac{1}{2}", "points": [{"point": {"x": "1/2", "y": "1/2"}, "point_latex": {"x": "\\frac{1}{2}", "y": "\\frac{1}{2}"}, "on_boundary": false}],
			"all_points": true, "global": true, "variables": ["x", "y"], "where": ["x+y = 1"], ` + line + `}`},
		{[]string{"maximize", "1/(x-2)", "--vars", "x"}, `{"status": "ok", "attained": false, "value": "oo", "value_latex": "\\infty", "result": "oo", "result_latex": "\\infty", "points": [],
			"approached": {"x": "2"}, "approached_latex": {"x": "2"}, "global": true, "variables": ["x"], "where": [], ` + line + `}`},
		{[]string{"maximize", "arctan(x)", "--vars", "x"}, `{"status": "ok", "attained": false, "value": "pi/2", "value_latex": "\\frac{\\pi}{2}", "numeric_value": 1.5707963267948966, "result": "pi/2",
			"result_latex": "\\frac{\\pi}{2}", "points": [], "approached": {"x": "oo"}, "approached_latex": {"x": "\\infty"}, "global": true, "variables": ["x"], "where": [], ` + line + `}`},
		{[]string{"maximize", "sin(x)", "--vars", "x"}, `{"status": "ok", "attained": true, "value": "1", "value_latex": "1", "numeric_value": 1, "result": "1", "result_latex": "1",
			"points": [{"point": {"x": "pi/2"}, "point_latex": {"x": "\\frac{\\pi}{2}"}, "on_boundary": false, "periodic": "2*pi", "periodic_latex": "2 \\cdot \\pi"}],
			"all_points": true, "global": true, "variables": ["x"], "where": [], ` + line + `}`},
		{[]string{"minimize", "x", "--vars", "x", "--where", "x>2", "--where", "x<1"}, `{"status": "ok", "feasible": false, "result": "infeasible", "variables": ["x"], "where": ["x > 2", "x < 1"], ` + line + `}`},
		{[]string{"maximize", "x+y", "--vars", "x,y", "--where", "x+y<=1", "--where", "x>=2", "--where", "y>=2"}, `{"status": "ok", "feasible": false, "result": "infeasible", "variables": ["x", "y"],
			"where": ["x+y <= 1", "x >= 2", "y >= 2"], "method": "simplex"}`},
		{[]string{"maximize", "6*x+8*y", "--vars", "x,y", "--where", "5*x+2*y <= 20", "--where", "x+2*y <= 10", "--where", "x >= 0 and y >= 0"}, `{"status": "ok", "attained": true, "value": "45",
			"value_latex": "45", "numeric_value": 45, "result": "45", "result_latex": "45", "points": [{"point": {"x": "5/2", "y": "15/4"}, "point_latex": {"x": "\\frac{5}{2}", "y": "\\frac{15}{4}"},
			"on_boundary": true}], "all_points": true, "global": true, "variables": ["x", "y"], "where": ["5*x+2*y <= 20", "x+2*y <= 10", "x >= 0", "y >= 0"], "method": "simplex"}`},
		{[]string{"minimize", "x*(x-p)", "--vars", "x", "--assume", "p>0"}, `{"status": "ok", "attained": true, "value": "-(1/4)*p^2", "value_latex": "-(\\frac{1}{4}) \\cdot p^{2}", "result": "-(1/4)*p^2",
			"result_latex": "-(\\frac{1}{4}) \\cdot p^{2}", "points": [{"point": {"x": "(1/2)*p"}, "point_latex": {"x": "\\frac{1}{2} \\cdot p"}, "on_boundary": false}], "all_points": true, "global": true,
			"variables": ["x"], "where": [], "assumptions": ["p > 0"], ` + line + `}`},
	} {
		sameJSON(t, c.args, optimizeObject(t, c.args...), c.want)
	}
}

// decimal reads a number from a field that is one or the text of one.
func decimal(t *testing.T, v any) float64 {
	t.Helper()
	switch v := v.(type) {
	case float64:
		return v
	case string:
		return parseFloatText(t, v)
	}
	t.Errorf("%v is no number", v)
	return math.NaN()
}

func TestOptimizeCLINumeric(t *testing.T) {
	humps := []string{"maximize", "exp(-2*(x-2)^2)+exp(-(x-4)^2)", "--vars", "x"}
	for _, c := range []struct {
		args      []string
		method    string
		value, at float64
		global    bool
	}{
		{append(humps, "--where", "0 <= x <= 6"), "branch and bound with interval arithmetic", 1.0190337420646298, 2.019624476951338, true}, // the exact way declines
		{append(humps, "--where", "0 <= x <= 6", "--numeric"), "branch and bound with interval arithmetic", 1.0190337420646298, 2.019624476951338, true},
		{append(humps, "--where", "0 <= x <= 6", "--start", "x=4"), "local search", 1.000337281555304, 3.998644440520845, false},
		{append(humps, "--where", "0 <= x <= 6", "--numeric", "--time-limit", "0"), "branch and bound with interval arithmetic", 1.0190337420646298, 2.019624476951338, true},
		{[]string{"minimize", "x^4-x^2", "--vars", "x", "--where", "0 <= x", "--start", "x=2"}, "local search", -0.25, math.Sqrt2 / 2, false},
	} {
		obj := optimizeObject(t, c.args...)
		points, _ := obj["points"].([]any)
		if obj["status"] != "ok" || obj["method"] != c.method || obj["global"] != c.global || obj["attained"] != true || len(points) != 1 {
			t.Errorf("%v: %v", c.args, obj)
			continue
		}
		p := points[0].(map[string]any)
		at := decimal(t, p["point"].(map[string]any)["x"])
		if math.Abs(decimal(t, obj["value"])-c.value) > 1e-12 || obj["numeric_value"] != decimal(t, obj["value"]) || math.Abs(at-c.at) > 1e-9 || decimal(t, p["residual"]) > 1e-9 {
			t.Errorf("%v: %v, want %v at %v", c.args, obj, c.value, c.at)
		}
		bound, has := obj["bound"].(float64)
		if has != c.global || has && math.Abs(bound-c.value) > 1e-9 {
			t.Errorf("%v: the bound %v", c.args, obj["bound"])
		}
		for name := range obj {
			if strings.HasSuffix(name, "_latex") {
				t.Errorf("%v: decimal numbers have no %s", c.args, name)
			}
		}
	}
	// Without the time for a proof there is none.
	begin := time.Now()
	obj := optimizeObject(t, "maximize", "sin(7*a*b)*cos(7*a*b+1)+sin(5*c*d)*cos(5*c*d+2)+sin(a*d-b*c)*cos(a*d-b*c+3)+sin(a*c-b*d)*cos(a+b+c+d)", "--vars", "a,b,c,d", "--numeric", "--time-limit", "300ms",
		"--where", "-50<=a<=50", "--where", "-50<=b<=50", "--where", "-50<=c<=50", "--where", "-50<=d<=50")
	if obj["status"] != "ok" || obj["global"] != false || obj["time_limit_reached"] != true || obj["method"] != "local searches from many starting points" {
		t.Errorf("%v", obj)
	}
	if took := time.Since(begin); took > 20*time.Second {
		t.Errorf("a search of 0.3s took %v", took)
	}
	// A function without a value in the set, an extreme next to the edge of a strict condition, and a constant with every period.
	if obj := optimizeObject(t, "minimize", "log(x)^0", "--vars", "x", "--where", "-2 <= x <= -1"); obj["status"] != "unsupported" || obj["value"] != nil {
		t.Errorf("%v", obj)
	}
	for _, mode := range [][]string{{"--numeric"}, {"--start", "x=1e-10,y=0"}} {
		obj := optimizeObject(t, append([]string{"minimize", "(x-1/10000000000)^2+y^2", "--vars", "x,y", "--where", "x > 0"}, mode...)...)
		points, _ := obj["points"].([]any)
		if obj["status"] != "ok" || obj["attained"] != true || len(points) != 1 || obj["approached"] != nil {
			t.Errorf("%v: %v", mode, obj)
			continue
		}
		p := points[0].(map[string]any)
		if x := decimal(t, p["point"].(map[string]any)["x"]); math.Abs(x-1e-10) > 1e-14 || p["on_boundary"] != false {
			t.Errorf("%v: %v", mode, obj)
		}
	}
	for _, mode := range [][]string{{}, {"--numeric"}, {"--numeric", "--time-limit", "1ms"}} {
		obj := optimizeObject(t, append([]string{"minimize", "sin(x)-sin(x)", "--vars", "x"}, mode...)...)
		if obj["status"] != "ok" || obj["attained"] != true || decimal(t, obj["value"]) != 0 {
			t.Errorf("%v: %v", mode, obj)
		}
	}
	// A search from a starting point goes on where it meets a corner, and gives no point where it finds no extreme.
	for _, c := range []struct {
		f, start string
		value    float64
		x, y     float64
	}{
		{"5*(x-1/2)^2+abs(y-5/2)/3+1", "x=2.556,y=0.016", 1, 0.5, 2.5},
		{"abs(y-x^2)+(1-x)^2", "x=-1,y=2", 0, 1, 1},
		{"sqrt(x^2+(y-1)^2)+x^2", "x=2,y=4", 0, 0, 1},
		{"piecewise(-x, x < 0, 3*x)+(y-1)^2", "x=2,y=4", 0, 0, 1},
		{"piecewise(y-x^2, x^2 < y, 3*(x^2-y))+(1-x)^2", "x=-1,y=2", 0, 1, 1},
		{"piecewise(x^2+y^2, x >= 1, 5)", "x=3,y=1", 1, 1, 0},
	} {
		obj := optimizeObject(t, "minimize", c.f, "--vars", "x,y", "--start", c.start)
		points, _ := obj["points"].([]any)
		if obj["status"] != "ok" || obj["global"] != false || len(points) != 1 || math.Abs(decimal(t, obj["value"])-c.value) > 1e-9 {
			t.Errorf("%s: %v", c.f, obj)
			continue
		}
		at := points[0].(map[string]any)["point"].(map[string]any)
		if math.Abs(decimal(t, at["x"])-c.x) > 1e-7 || math.Abs(decimal(t, at["y"])-c.y) > 1e-7 {
			t.Errorf("%s: %v", c.f, obj)
		}
	}
	if obj := optimizeObject(t, "minimize", "x*y", "--vars", "x,y", "--start", "x=0,y=0"); obj["status"] != "unsupported" || obj["points"] != nil || obj["error"] == nil {
		t.Errorf("x*y: %v", obj)
	}
	// Beyond x > 1 the function jumps, and its values near by are only approached.
	obj = optimizeObject(t, "minimize", "piecewise(x^2+y^2, x > 1, 5)", "--vars", "x,y", "--start", "x=3,y=1")
	approached, _ := obj["approached"].(map[string]any)
	if points, _ := obj["points"].([]any); obj["status"] != "ok" || obj["attained"] != false || obj["global"] != false || len(points) != 0 || approached == nil {
		t.Errorf("piecewise(x^2+y^2, x > 1, 5): %v", obj)
	} else if x, y := decimal(t, approached["x"]), decimal(t, approached["y"]); math.Abs(decimal(t, obj["value"])-1) > 1e-9 || math.Abs(x-1) > 1e-7 || math.Abs(y) > 1e-7 {
		t.Errorf("piecewise(x^2+y^2, x > 1, 5): %v", obj)
	}
	// An infinite value has no number, and one that is approached no point.
	sameJSON(t, nil, optimizeObject(t, "maximize", "1/x", "--vars", "x", "--where", "0 <= x <= 1", "--numeric"), `{"status": "ok", "attained": false, "value": "oo", "result": "oo", "points": [],
		"approached": {"x": "0"}, "global": true, "variables": ["x"], "where": ["0 <= x", "x <= 1"], "method": "branch and bound with interval arithmetic"}`)
}

func TestOptimizeCLIDeclinesAndErrors(t *testing.T) {
	for _, c := range []struct {
		status, reason string
		args           []string
	}{
		{"unsupported", "the sign of a is not known", []string{"maximize", "a*x", "--vars", "x"}},
		{"unsupported", "needs a number for a", []string{"maximize", "a*x", "--vars", "x", "--numeric"}},
		{"unsupported", "not one function", []string{"maximize", "[x,y]", "--vars", "x"}},
		{"unsupported", "not real", []string{"minimize", "i*x", "--vars", "x"}},
		{"unsupported", "may have no end", []string{"maximize", "x^2", "--vars", "x", "--numeric"}},
		{"error", "--vars", []string{"maximize", "x"}},
		{"error", "twice", []string{"maximize", "x", "--vars", "x,x"}},
		{"error", "cannot read", []string{"maximize", "x+", "--vars", "x"}},
		{"error", "no comparison", []string{"maximize", "x", "--vars", "x", "--where", "x"}},
		{"error", "!=", []string{"maximize", "x", "--vars", "x", "--where", "x != 2"}},
		{"error", "the word or", []string{"maximize", "x", "--vars", "x", "--where", "x < 2 or x > 3"}},
		{"error", "--where for the variables", []string{"maximize", "x*p", "--vars", "x", "--assume", "x>0"}},
		{"error", "no value for y", []string{"maximize", "x+y", "--vars", "x,y", "--start", "x=1"}},
		{"error", "not in --vars", []string{"maximize", "x", "--vars", "x", "--start", "x=1,z=3"}},
		{"error", "negative", []string{"maximize", "x", "--vars", "x", "--time-limit", "-1s"}},
	} {
		obj, _ := latexObject(t, c.args...)
		message, _ := obj["error"].(string)
		if obj["status"] != c.status || !strings.Contains(message, c.reason) {
			t.Errorf("%v: status %v, %q; want %s with %q", c.args, obj["status"], message, c.status, c.reason)
		}
		if _, has := obj["value"]; has {
			t.Errorf("%v has a value: %v", c.args, obj)
		}
	}
}

// Expressions of the function and of the conditions come from files and from standard input.
func TestOptimizeCLIFromFiles(t *testing.T) {
	file, condition := writeTempText(t, "f.txt", "x^2 + 4*x\n"), writeTempText(t, "where.txt", "0 <= x <= 3\n")
	if got := runAlgebraOK(t, "maximize", "@"+file, "--vars", "x", "--where", "@"+condition, "--output", "json"); got.Result != "21" {
		t.Errorf("from files: %+v", got)
	}
	t.Cleanup(func() { rootCmd.SetIn(nil) })
	rootCmd.SetIn(strings.NewReader("x^2 + 4*x"))
	if got := runAlgebraOK(t, "minimize", "@-", "--vars", "x", "--output", "json"); got.Result != "-4" {
		t.Errorf("from standard input: %+v", got)
	}
}

func TestOptimizeCLIText(t *testing.T) {
	for _, c := range []struct {
		want string
		args []string
	}{
		{"1/2 at x = 1", []string{"maximize", "x/(x^2+1)", "--vars", "x"}},
		{"-1/4\nat x = -sqrt(2)/2\nat x = sqrt(2)/2", []string{"minimize", "x^4-x^2", "--vars", "x"}},
		{"1 at x = pi/2, with the period 2*pi", []string{"maximize", "sin(x)", "--vars", "x"}},
		{"oo, not attained: approached for x -> 2", []string{"maximize", "1/(x-2)", "--vars", "x"}},
		{"no point satisfies the conditions", []string{"maximize", "x", "--vars", "x", "--where", "x^2 < 0"}},
		{"0 at x = 0\nthere may be more places with this value", []string{"minimize", "max(x,0)", "--vars", "x"}},
	} {
		if got, err := runAlgebraText(t, c.args...); err != nil || strings.TrimSpace(got) != c.want {
			t.Errorf("%v: %q, %v; want %q", c.args, got, err, c.want)
		}
	}
	got, err := runAlgebraText(t, "maximize", "exp(-2*(x-2)^2)+exp(-(x-4)^2)", "--vars", "x", "--start", "x=4")
	if err != nil || !strings.HasSuffix(strings.TrimSpace(got), "\nnot proved to be the best value of all") {
		t.Errorf("%q, %v", got, err)
	}
}

func TestCriticalCLIInterval(t *testing.T) {
	humps := "exp(-2*(x-2)^2)+exp(-(x-4)^2)"
	obj := optimizeObject(t, "critical", humps, "--vars", "x", "--interval", "0,6")
	points, _ := obj["points"].([]any)
	if obj["status"] != "ok" || obj["method"] != "interval arithmetic" || len(points) != 3 {
		t.Fatalf("%v", obj)
	}
	for i, want := range []struct {
		at   float64
		kind string
	}{{2.019624476951338, "local_maximum"}, {2.9216726119855023, "local_minimum"}, {3.998644440520845, "local_maximum"}} {
		p := points[i].(map[string]any)
		if at := decimal(t, p["point"].(map[string]any)["x"]); math.Abs(at-want.at) > 1e-12 || p["classification"] != want.kind || decimal(t, p["residual"]) > 1e-12 {
			t.Errorf("point %d: %v, want %+v", i, p, want)
		}
		if _, has := p["point_latex"]; has {
			t.Errorf("a decimal number has no LaTeX: %v", p)
		}
	}
	// The exact way comes first.
	obj = optimizeObject(t, "critical", "x^4-x^2", "--vars", "x", "--interval", "0,1")
	points, _ = obj["points"].([]any)
	if obj["method"] != "symbolic" || len(points) != 2 || points[0].(map[string]any)["point"].(map[string]any)["x"] != "0" {
		t.Errorf("%v", obj)
	}
	// Points without a derivative.
	obj = optimizeObject(t, "critical", "abs(x^2-1)", "--vars", "x", "--interval", "-3,3")
	if want := []any{"x = -1", "x = 1"}; !reflect.DeepEqual(obj["excluded"], want) {
		t.Errorf("excluded %v, want %v", obj["excluded"], want)
	}
	// Without the interval there is neither a method nor a numeric point.
	obj = optimizeObject(t, "critical", "x^4-x^2", "--vars", "x")
	if _, has := obj["method"]; has || strings.Contains(latexRaw(t, "critical", "x^4-x^2", "--vars", "x"), "residual") {
		t.Errorf("%v", obj)
	}
	for _, c := range []struct {
		status, reason string
		args           []string
	}{
		{"error", "one variable", []string{"critical", "x*y", "--vars", "x,y", "--interval", "0,1"}},
		{"error", "is empty", []string{"critical", "sin(x)", "--vars", "x", "--interval", "1,0"}},
		{"error", "two ends", []string{"critical", "sin(x)", "--vars", "x", "--interval", "1"}},
		{"unsupported", "a has no value", []string{"critical", "a*x+sin(x)", "--vars", "x", "--interval", "0,1"}},
		{"unsupported", "not decided", []string{"critical", "sin(x)^3", "--vars", "x", "--interval", "2,4"}},
	} {
		obj, _ := latexObject(t, c.args...)
		if message, _ := obj["error"].(string); obj["status"] != c.status || !strings.Contains(message, c.reason) {
			t.Errorf("%v: status %v, %q; want %s with %q", c.args, obj["status"], message, c.status, c.reason)
		}
	}
}

// The commands in the section of manual.md on minimize and maximize, and those of critical --interval, print what it shows.
func TestOptimizeCLIManual(t *testing.T) {
	data, err := os.ReadFile("../manual.md")
	if err != nil {
		t.Fatal(err)
	}
	changing := regexp.MustCompile(`"elapsed_seconds":[^,]*,"version":"[^"]*"`)
	tried := 0
	for _, block := range strings.Split(string(data), "```console\n")[1:] {
		block, _, _ = strings.Cut(block, "```")
		for _, example := range strings.Split("\n"+block, "\n$ ferratica ")[1:] {
			line, want, _ := strings.Cut(example, "\n")
			if !strings.HasPrefix(line, "minimize ") && !strings.HasPrefix(line, "maximize ") && !strings.Contains(line, "--interval 0,6") {
				continue
			}
			var args []string
			for i, part := range strings.Split(line, `"`) {
				if i%2 == 1 {
					args = append(args, part)
				} else {
					args = append(args, strings.Fields(part)...)
				}
			}
			tried++
			got, err := runAlgebraText(t, args...)
			got, want = changing.ReplaceAllString(strings.TrimSpace(got), ""), changing.ReplaceAllString(strings.TrimSpace(want), "")
			if err != nil || got != want {
				t.Errorf("%s:\n%s\n%v; the manual shows\n%s", line, got, err, want)
			}
		}
	}
	if tried != 9 {
		t.Errorf("%d examples, want 9", tried)
	}
}
