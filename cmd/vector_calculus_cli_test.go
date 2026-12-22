package cmd

import (
	"reflect"
	"strings"
	"testing"
)

// diff with several variables, gradient, hessian, jacobian and critical (vector_calculus_cli.go).

func TestDiffCommand(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"x^2*y", "x", "y"}, "2*x"},
		{[]string{"x^2*y", "y", "x"}, "2*x"},
		{[]string{"x^3*y", "x", "x", "y"}, "6*x"},
		{[]string{"x^3*y", "x^2", "y"}, "6*x"},
		{[]string{"x^3*y", "x", "y", "x^1"}, "6*x"},
		{[]string{"x^2+y(x)^2", "x"}, "2*x + 2*y(x)*Derivative(1)(y)(x)"},
	} {
		obj, _ := latexObject(t, append([]string{"diff"}, tc.args...)...)
		if obj["status"] != "ok" || obj["result"] != tc.want {
			t.Errorf("diff %v: %v, want %s", tc.args, obj, tc.want)
		}
	}
	obj, _ := latexObject(t, "diff", "[[x^2, x*y], [1, sin(x)]]", "x")
	if want := []any{[]any{"2*x", "y"}, []any{"0", "cos(x)"}}; !reflect.DeepEqual(obj["matrix"], want) {
		t.Errorf("the matrix is %v", obj["matrix"])
	}
	for _, tc := range []struct {
		status, reason string
		args           []string
	}{
		{"error", "positive integer", []string{"x", "x^0"}},
		{"error", "not a variable name", []string{"x", "x^y"}},
		{"error", "not a variable name", []string{"x", "pi"}},
		{"error", "usage", []string{"x"}},
		{"unsupported", "too large", []string{"x", "x^99999999999999999999"}},
		{"unsupported", "order", []string{"exp(x)", "x^900"}},
		{"unsupported", "both a symbol and a function", []string{"x(x+1)", "x"}},
		{"unsupported", "gamma", []string{"gamma(x, y)", "x"}},
	} {
		obj, _ := latexObject(t, append([]string{"diff"}, tc.args...)...)
		if text, _ := obj["error"].(string); obj["status"] != tc.status || !strings.Contains(text, tc.reason) {
			t.Errorf("diff %v: status %v, %q; want %s with %q", tc.args, obj["status"], text, tc.status, tc.reason)
		}
	}
}

func TestGradientHessianJacobianCommands(t *testing.T) {
	obj, _ := latexObject(t, "gradient", "x^2*y", "--vars", "x,y")
	for key, want := range map[string]any{
		"result": "[2*x*y, x^2]", "matrix": []any{[]any{"2*x*y", "x^2"}},
		"matrix_latex": []any{[]any{`2 \cdot x \cdot y`, "x^{2}"}}, "variables": []any{"x", "y"},
	} {
		if !reflect.DeepEqual(obj[key], want) {
			t.Errorf("gradient: %s is %v, want %v", key, obj[key], want)
		}
	}
	obj, _ = latexObject(t, "gradient", "x^2*y", "--vars", "x,y", "--direction", "[a,4]")
	if obj["result"] != "2*a*x*y/sqrt(a^2 + 16) + 4*x^2/sqrt(a^2 + 16)" || !reflect.DeepEqual(obj["matrix"], []any{[]any{"2*x*y", "x^2"}}) {
		t.Errorf("gradient --direction: %v", obj)
	}
	obj, _ = latexObject(t, "hessian", "x^2*y", "--vars", "x,y")
	if obj["result"] != "[[2*y, 2*x], [2*x, 0]]" || !reflect.DeepEqual(obj["matrix"], []any{[]any{"2*y", "2*x"}, []any{"2*x", "0"}}) {
		t.Errorf("hessian: %v", obj)
	}
	obj, _ = latexObject(t, "jacobian", "[x*y, x^2+y]", "--vars", "x,y")
	if obj["result"] != "[[y, x], [2*x, 1]]" || !reflect.DeepEqual(obj["matrix"], []any{[]any{"y", "x"}, []any{"2*x", "1"}}) {
		t.Errorf("jacobian: %v", obj)
	}
}

// Without --vars the three names are still the REPL commands, with the object they had.
func TestVectorCalculusDirectFormUnchanged(t *testing.T) {
	for _, tc := range []struct {
		args   []string
		result string
		value  any
	}{
		{[]string{"gradient", "x*y", "[x,y]"}, "[y, x]", []any{"y", "x"}},
		{[]string{"gradient", "x*y,[x,y]"}, "[y, x]", []any{"y", "x"}},
		{[]string{"hessian", "x^2*y", "[x,y]"}, "[[2*y, 2*x], [2*x, 0]]", []any{[]any{"2*y", "2*x"}, []any{"2*x", "0"}}},
		{[]string{"jacobian", "[x*y,x]", "[x,y]"}, "[[y, x], [1, 0]]", []any{[]any{"y", "x"}, []any{"1", "0"}}},
	} {
		direct, _ := latexObject(t, tc.args...)
		called, _ := latexObject(t, "call", tc.args[0]+"("+strings.Join(tc.args[1:], ",")+")")
		for _, obj := range []map[string]any{direct, called} {
			if obj["status"] != "ok" || obj["result"] != tc.result || !reflect.DeepEqual(obj["value"], tc.value) || obj["arguments"] == nil {
				t.Errorf("%v: %v", tc.args, obj)
			}
		}
	}
}

func TestFieldCommandVariables(t *testing.T) {
	for _, command := range []string{"gradient", "hessian", "jacobian", "critical"} {
		for _, tc := range [][]string{{"x*y"}, {"x*y", "--vars", ""}, {"x*y", "--vars", "x,x"}, {"x*y", "--vars", "x,2"}, {"--vars", "x,y"}, {"x*+", "--vars", "x"}} {
			if obj, _ := latexObject(t, append([]string{command}, tc...)...); obj["status"] != "error" {
				t.Errorf("%s %v: %v", command, tc, obj)
			}
		}
	}
	for _, direction := range []string{"[0,0]", "[1]", "[1,"} {
		if obj, _ := latexObject(t, "gradient", "x*y", "--vars", "x,y", "--direction", direction); obj["status"] != "error" {
			t.Errorf("direction %s: %v", direction, obj)
		}
	}
}

// Examples 3.63 and 3.64 of Mathematica by Example.
func TestCriticalCommand(t *testing.T) {
	obj, _ := latexObject(t, "critical", "--vars", "x,y", "--", "-2*x^2+x^4+3*y-y^3")
	points, _ := obj["points"].([]any)
	want := []string{"-1 -1 -3 local_minimum 48", "-1 1 1 saddle -48", "0 -1 -2 saddle -24", "0 1 2 local_maximum 24", "1 -1 -3 local_minimum 48", "1 1 1 saddle -48"}
	if obj["status"] != "ok" || len(points) != len(want) {
		t.Fatalf("%v", obj)
	}
	for i, p := range points {
		m := p.(map[string]any)
		at := m["point"].(map[string]any)
		got := strings.Join([]string{at["x"].(string), at["y"].(string), m["value"].(string), m["classification"].(string), m["determinant"].(string)}, " ")
		if got != want[i] {
			t.Errorf("point %d: %s, want %s", i, got, want[i])
		}
		if m["point_latex"] == nil || m["value_latex"] == nil || m["determinant_latex"] == nil {
			t.Errorf("point %d has no LaTeX: %v", i, m)
		}
	}
	obj, _ = latexObject(t, "critical", "x^2+x^2*y^2+y^4", "--vars", "x,y")
	points, _ = obj["points"].([]any)
	if len(points) != 1 || points[0].(map[string]any)["classification"] != "undecided" {
		t.Errorf("Example 3.64: %v", obj)
	}
	obj, _ = latexObject(t, "critical", "x+y", "--vars", "x,y")
	if points, ok := obj["points"].([]any); !ok || len(points) != 0 || obj["status"] != "ok" {
		t.Errorf("no critical point: %v", obj)
	}
	obj, _ = latexObject(t, "critical", "sin(x)", "--vars", "x")
	if _, has := obj["points"]; has || obj["status"] != "unsupported" {
		t.Errorf("infinitely many critical points: %v", obj)
	}
}
