package cmd

import (
	"encoding/json"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func runAssuming(t *testing.T, args ...string) map[string]any {
	t.Helper()
	text, _ := runAlgebraText(t, append(args, "--output", "json")...)
	var out map[string]any
	if err := json.Unmarshal([]byte(text), &out); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, text)
	}
	if got := polynomial.AssumptionsString(); got != "assumptions = none" {
		t.Fatalf("%v left %s", args, got)
	}
	return out
}

func assumingText(v any) string {
	if v == nil {
		return ""
	}
	list, ok := v.([]any)
	if !ok {
		return v.(string)
	}
	parts := make([]string, len(list))
	for i, e := range list {
		parts[i] = e.(string)
	}
	return strings.Join(parts, "; ")
}

// Every command with --assume: the result, the assumptions as they were read, and the conditions that
// are left. The values are compared with the problems in polynomial/assumption_commands_test.go.
func TestAssumeFlag(t *testing.T) {
	for _, tc := range []struct {
		args, assume                 []string
		result, assumptions, holdFor string
	}{
		{[]string{"simplify", "sqrt(x^2)"}, []string{"x>0"}, "x", "x > 0", ""},
		{[]string{"simplify", "abs(x-1)"}, []string{"x > 1"}, "x - 1", "x > 1", ""},
		{[]string{"simplify", "cos(n*pi)"}, []string{"n integer"}, "(-1)^n", "n integer", ""},
		{[]string{"trigsimp", "sin(n*pi)+2*sin(x)*cos(x)"}, []string{"n integer"}, "sin(2*x)", "n integer", ""},
		{[]string{"integrate", "sqrt(a^2)*cos(x)", "x"}, []string{"a > 0"}, "a*sin(x)", "a > 0", ""},
		{[]string{"defint", "exp(-a*x)", "x", "0", "oo"}, nil, "1/a", "", "a > 0"},
		{[]string{"defint", "exp(-a*x)", "x", "0", "oo"}, []string{"a > 0"}, "1/a", "a > 0", ""},
		{[]string{"defint", "exp(-a*x)", "x", "0", "oo"}, []string{"x > 0"}, "1/a", "x > 0", "a > 0"},
		{[]string{"defint", "abs(x-a)", "x", "0", "1"}, []string{"a < 0"}, "1/2 - a", "a < 0", ""},
		{[]string{"defint", "sin(n*x)^2", "x", "0", "pi"}, []string{"n integer", "n != 0"}, "(1/2)*pi", "n integer; n != 0", ""},
		{[]string{"multint", "exp(-a*x-b*y)", "x", "0", "oo", "y", "0", "oo"}, []string{"a > 0", "b > 0"}, "1/(a*b)", "a > 0; b > 0", ""},
		{[]string{"multint", "x*y*a", "x", "0", "1", "y", "0", "1"}, []string{"y > 5", "a = 4"}, "1", "y > 5; a = 4", ""},
		{[]string{"limit", "exp(-a*x)", "x", "oo"}, []string{"a > 0"}, "0", "a > 0", ""},
		{[]string{"limit", "x^n", "x", "oo"}, []string{"n > 0"}, "oo", "n > 0", ""},
		{[]string{"limit", "a^x", "x", "oo"}, []string{"a > 1"}, "oo", "a > 1", ""},
		{[]string{"sum", "r^k", "k", "0", "oo"}, []string{"0 < r < 1"}, "-1/(r - 1)", "0 < r < 1", ""},
		{[]string{"sum", "r^k", "k", "0", "oo"}, []string{"k > 1"}, "-1/(r - 1)", "k > 1", "abs(r) < 1"},
		{[]string{"series", "sqrt(a^2+x)", "x", "0", "2"}, []string{"a > 0"}, "a + x/(2*a) - x^2/(8*a^3)", "a > 0", ""},
		{[]string{"solve", "x^2 = a^2", "x"}, []string{"a > 0"}, "[a, -a]", "a > 0", ""},
		{[]string{"solve", "x^2 = 4", "x"}, []string{"x > 0"}, "[2]", "x > 0", ""},
		{[]string{"solve", "x^2 = 4", "x"}, []string{"x > 5"}, "[]", "x > 5", ""},
		{[]string{"solve", "x^2 = a", "x"}, []string{"x > 1"}, "[(0 + sqrt(4*a))/(2) (sqrt(a) > 1)]", "x > 1", "sqrt(a) > 1"},
		{[]string{"solve", "x+y=3", "x-y=1", "--vars", "x,y"}, []string{"x > y"}, "[[2, 1]]", "x > y", ""},
		{[]string{"solve", "x+y=3", "x-y=1", "--vars", "x,y"}, []string{"y > x"}, "[]", "y > x", ""},
		{[]string{"solve", "x^2+y^2=1", "x=y", "--vars", "x,y"}, []string{"x > 0"}, "[[sqrt(1/2), sqrt(1/2)]]", "x > 0", ""},
		{[]string{"solve", "x+y=1", "--vars", "x,y"}, []string{"x > 0"}, "[1, 0] + c1*[-1, 1]", "x > 0", "c1 < 1"},
		{[]string{"simplify", "abs(x*y)"}, []string{"x > 0 and y > 0"}, "x*y", "x > 0; y > 0", ""},
		{[]string{"simplify", "abs(x)*cos(n*pi)"}, []string{"(x > 0) and n integer"}, "x*(-1)^n", "x > 0; n integer", ""},
		{[]string{"gradient", "abs(x)*y", "--vars", "x,y"}, []string{"x > 0"}, "[y, x]", "x > 0", ""},
		{[]string{"hessian", "abs(x)*y", "--vars", "x,y"}, []string{"x > 0"}, "[[0, 1], [1, 0]]", "x > 0", ""},
		{[]string{"jacobian", "[abs(x)*y, x]", "--vars", "x,y"}, []string{"x > 0"}, "[[y, x], [1, 0]]", "x > 0", ""},
		{[]string{"critical", "x^4-2*x^2+y^2", "--vars", "x,y"}, []string{"x > 0"}, "[[1, 0]]", "x > 0", ""},
		{[]string{"critical", "x^2+a*y^2", "--vars", "x,y"}, []string{"a > 0"}, "[[0, 0]]", "a > 0", ""},
		{[]string{"nintegrate", "a*x", "x", "0", "b"}, []string{"a = 2 and b = 3"}, "9", "a = 2; b = 3", ""},
		{[]string{"nintegrate", "x^2", "x", "0", "3"}, []string{"x > 5"}, "9", "x > 5", ""},
		{[]string{"nsolve", "x^2-a", "x"}, []string{"a = 4", "x > 0"}, "[2]", "a = 4; x > 0", ""},
		{[]string{"nsolve", "x^2-4", "x"}, []string{"x >= 2"}, "[2]", "x >= 2", ""},
		{[]string{"nsolve", "x^2-4", "x"}, []string{"x > 5"}, "[]", "x > 5", ""},
		{[]string{"expand", "sqrt(x^2)*(x+1)"}, []string{"x > 0"}, "x^2 + x", "x > 0", ""},
		{[]string{"factor", "abs(x)^2-1"}, []string{"x > 0"}, "(x + 1)*(x - 1)", "x > 0", ""},
		{[]string{"apart", "1/(x^2-a^2)", "x"}, []string{"a = 1"}, "1/(2*(x - 1)) - 1/(2*(x + 1))", "a = 1", ""},
		{[]string{"subs", "sqrt(x^2)", "x=a"}, []string{"a > 0"}, "a", "a > 0", ""},
		{[]string{"dsolve", "y'' - a*y = 0", "y", "t"}, []string{"a > 0"}, "C1*exp(sqrt(a)*t) + C2*exp((-sqrt(a))*t)", "a > 0", ""},
		{[]string{"diff", "abs(x)", "x"}, []string{"x > 0"}, "1", "x > 0", ""},
		{[]string{"diff", "sqrt(x^2+1)", "x"}, []string{"y > 0"}, "", "y > 0", ""},
		{[]string{"laplace", "sqrt(a^2)*t", "t", "s"}, []string{"a > 0"}, "a/s^2", "a > 0", ""},
		{[]string{"ilaplace", "1/(s^2-a)", "s", "t"}, []string{"a = 4"}, "(1/4)*exp(2*t) - (1/4)*exp(-2*t)", "a = 4", ""},
	} {
		args := append([]string(nil), tc.args...)
		for _, a := range tc.assume {
			args = append(args, "--assume", a)
		}
		out := runAssuming(t, args...)
		result, status := out["result"], "ok"
		if tc.args[0] == "integrate" {
			result, status = out["answer"], "antiderivative"
		}
		if out["status"] != status || tc.result != "" && result != tc.result {
			t.Errorf("%v: %v %v, want %s", args, out["status"], out, tc.result)
			continue
		}
		if got := assumingText(out["assumptions"]); got != tc.assumptions {
			t.Errorf("%v: assumptions %q, want %q", args, got, tc.assumptions)
		}
		if got := assumingText(out["conditions"]); got != tc.holdFor {
			t.Errorf("%v: conditions %q, want %q", args, got, tc.holdFor)
		}
	}
}

func TestAssumeFlagErrors(t *testing.T) {
	problems := [][]string{
		{"simplify", "x"}, {"trigsimp", "x"}, {"integrate", "x", "x"}, {"defint", "x", "x", "0", "1"},
		{"multint", "x", "x", "0", "1"}, {"limit", "x", "x", "0"}, {"sum", "k", "k", "0", "n"},
		{"series", "x", "x", "0", "2"}, {"solve", "x=1", "x"}, {"dsolve", "y'=y", "y", "t"}, {"diff", "x", "x"},
		{"laplace", "t", "t", "s"}, {"ilaplace", "1/s", "s", "t"},
		{"gradient", "x", "--vars", "x"}, {"hessian", "x", "--vars", "x"}, {"jacobian", "[x]", "--vars", "x"},
		{"critical", "x^2", "--vars", "x"}, {"nintegrate", "x", "x", "0", "1"}, {"nsolve", "x-1", "x"},
		{"expand", "x"}, {"factor", "x"}, {"apart", "1/x", "x"}, {"subs", "x", "x=y"},
	}
	for _, problem := range problems {
		for _, bad := range []string{"x banana", "pi > 0", "x >", "x > 0 or y", "x > 0 or y > 0", "not x > 0", "x > 0 and"} {
			out := runAssuming(t, append(append([]string(nil), problem...), "--assume", bad)...)
			if out["status"] != "error" || !strings.Contains(out["error"].(string), "--assume") {
				t.Errorf("%v --assume %q: %v", problem, bad, out)
			}
		}
		out := runAssuming(t, append(append([]string(nil), problem...), "--assume", "a > 0", "--assume", "a < 0")...)
		if out["status"] != "error" || !strings.Contains(out["error"].(string), "conflicting") {
			t.Errorf("%v with a contradiction: %v", problem, out)
		}
		out = runAssuming(t, problem...)
		if _, has := out["assumptions"]; has || out["status"] == "error" {
			t.Errorf("%v without an assumption: %v", problem, out)
		}
	}
	for bad, want := range map[string]string{"x > 0 or y": `"or"`, "not x > 0": `"not"`, "x > 0 || y > 0": `"or"`,
		"x > 0 and x < 0": "conflicting", "x > 0 and (y > 0 or z > 0)": `"or"`} {
		if out := runAssuming(t, "simplify", "x", "--assume", bad); out["status"] != "error" || !strings.Contains(out["error"].(string), want) {
			t.Errorf("--assume %q: %v, want an error with %s", bad, out, want)
		}
	}
	// The only root that was looked for is excluded.
	for _, args := range [][]string{{"nsolve", "cos(x) = x", "x", "--start", "1", "--assume", "x < 0"},
		{"nsolve", "x^2+y^2=1", "x=y", "--vars", "x,y", "--start", "x=1,y=1", "--assume", "x < 0"}} {
		if out := runAssuming(t, args...); out["status"] != "unsupported" || !strings.Contains(out["error"].(string), "excluded by the assumptions") {
			t.Errorf("%v: %v", args, out)
		}
	}
	// The value was found only under a condition that the assumption excludes.
	if out := runAssuming(t, "sum", "r^k", "k", "0", "oo", "--assume", "r > 1"); out["status"] != "unsupported" {
		t.Errorf("a divergent geometric series: %v", out)
	}
}

// What the assumptions say of the points of critical: the kind, and the conditions of a point.
func TestAssumeFlagCritical(t *testing.T) {
	for _, tc := range []struct{ expr, assume, kind, conditions string }{
		{"x^2+a*y^2", "a > 0", "local_minimum", ""},
		{"x^2+a*y^2", "a < 0", "saddle", ""},
		{"a*y^2-x^2", "a < 0", "local_maximum", ""},
		{"(x-a)^2+y^2", "x > 0", "local_minimum", "a > 0"},
		{"x^4-2*a*x^2+y^2", "a > 0 and x > 0", "local_minimum", ""},
	} {
		points, _ := runAssuming(t, "critical", tc.expr, "--vars", "x,y", "--assume", tc.assume)["points"].([]any)
		if len(points) != 1 {
			t.Errorf("%s under %s: %v", tc.expr, tc.assume, points)
			continue
		}
		p := points[0].(map[string]any)
		if p["classification"] != tc.kind || assumingText(p["conditions"]) != tc.conditions {
			t.Errorf("%s under %s: %v, want %s with %q", tc.expr, tc.assume, p, tc.kind, tc.conditions)
		}
	}
}
