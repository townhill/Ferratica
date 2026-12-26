package cmd

import (
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

// The calls of the table for operations with lists, as a client runs them.
func TestListArithmeticCommands(t *testing.T) {
	registerCatalogue()
	const a = "[[1,2],[3,4]]"
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"simplify", "[1,2]+[3,4]"}, "[4, 6]"},
		{[]string{"simplify", a + "*[[5],[6]]"}, "[[17], [39]]"},
		{[]string{"subs", "2*v+w", "v=[1,2]", "w=[3,4]"}, "[5, 8]"},
		{[]string{"simplify", "[a,b]-[a,b]"}, "[0, 0]"},
		{[]string{"simplify", a + "^(-1)"}, "[[-2, 1], [3/2, -1/2]]"},
		{[]string{"simplify", "[[a,b],[c,d]]^(-1)"}, "[[d/(a*d - b*c), -b/(a*d - b*c)], [-c/(a*d - b*c), a/(a*d - b*c)]]"},
		{[]string{"expand", "[y1,y2]*[[2,3],[6,5]]"}, "[2*y1 + 6*y2, 3*y1 + 5*y2]"},
		{[]string{"expand", "2*[(x+1)^2,1]"}, "[2*x^2 + 4*x + 2, 2]"},
		{[]string{"factor", "2*[x^2-1,x]"}, "[2*(x + 1)*(x - 1), 2*x]"},
		{[]string{"trigsimp", "2*[sin(x)*cos(x),1]"}, "[sin(2*x), 2]"},
		{[]string{"diff", "2*[x,x^2]", "x"}, "[2, 4*x]"},
		{[]string{"diff", "[x,x^2]*[[1,x],[0,1]]", "x"}, "[1, 4*x]"},
		{[]string{"subs", "b*a", "a=" + a, "b=[[0,1],[1,0]]"}, "[[3, 4], [1, 2]]"},
		{[]string{"subs", "a*b", "a=" + a, "b=[[0,1],[1,0]]"}, "[[2, 1], [4, 3]]"},
		{[]string{"simplify", "2*[sqrt(x^2),abs(x)]", "--assume", "x > 0"}, "[2*x, 2*x]"},
		{[]string{"simplify", "HypergeometricPFQ([1],[2],x)"}, "HypergeometricPFQ([1], [2], x)"},
		{[]string{"call", "matrix_det(2*" + a + ")"}, "-8"},
		{[]string{"call", "subs(2*v,v,[1,2])"}, "[2, 4]"},
	} {
		if got := runAlgebraOK(t, append(tc.args, "--output", "json")...).Result; got != tc.want {
			t.Errorf("%v = %q, want %q", tc.args, got, tc.want)
		}
	}
}

func TestListFunctionCommands(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"simplify", "norm([a,b])"}, "sqrt(a^2 + b^2)"},
		{[]string{"simplify", "det([[a,b],[c,d]])"}, "a*d - b*c"},
		{[]string{"subs", "dot(u,v)/dot(v,v)*v", "u=[-1,4]", "v=[2,6]"}, "[11/10, 33/10]"},
		{[]string{"diff", "dot([x,1],[x,x])", "x"}, "2*x + 1"},
		{[]string{"diff", "norm([x,1])", "x"}, "x/sqrt(x^2 + 1)"},
		{[]string{"diff", "cross([x,x^2,x^3],[1,2*x,3*x^2])", "x"}, "[4*x^3, -6*x^2, 2*x]"},
	} {
		if got := runAlgebraOK(t, append(tc.args, "--output", "json")...).Result; got != tc.want {
			t.Errorf("%v = %q, want %q", tc.args, got, tc.want)
		}
	}
}

// norm(cross(r', r”))/norm(r')^3 is the curvature, which a client draws with compile.
func TestListFunctionsCompile(t *testing.T) {
	points := filepath.Join(t.TempDir(), "points.json")
	if err := os.WriteFile(points, []byte("[[0],[1]]"), 0o600); err != nil {
		t.Fatal(err)
	}
	run := func(expr string) []float64 {
		t.Helper()
		var out struct{ Values []float64 }
		raw := runAlgebraJSON(t, "compile", expr, "--vars", "t", "--points", points, "--output", "json").raw
		if err := json.Unmarshal([]byte(raw), &out); err != nil || len(out.Values) != 2 {
			t.Fatalf("%s: %s", expr, raw)
		}
		return out.Values
	}
	got := run("norm(cross([1,2*t,3*t^2],[0,2,6*t]))/norm([1,2*t,3*t^2])^3")
	for i, want := range []float64{2, math.Sqrt(76) / math.Pow(14, 1.5)} {
		if math.Abs(got[i]-want) > 1e-14 {
			t.Errorf("curvature at %d = %v, want %v", i, got[i], want)
		}
	}
	got = run("det([[t,2,1],[3,t,sin(t)],[t^2,1,1]])")
	if want := -3.0; math.Abs(got[0]-want) > 1e-14 {
		t.Errorf("det at 0 = %v, want %v", got[0], want)
	}
}

func TestListArithmeticMatrixFields(t *testing.T) {
	got := runAlgebraOK(t, "simplify", "[[a,b],[c,d]]^(-1)", "--output", "json")
	if len(got.Matrix) != 2 || got.Matrix[0][0] != "d/(a*d - b*c)" {
		t.Errorf("matrix = %v", got.Matrix)
	}
	if want := []string{"a*d - b*c != 0"}; !reflect.DeepEqual(got.Conditions, want) {
		t.Errorf("conditions = %v, want %v", got.Conditions, want)
	}
	got = runAlgebraOK(t, "simplify", "2*[[1,2],[3,4]]", "--output", "json")
	if want := `\begin{bmatrix}2 & 4 \\ 6 & 8\end{bmatrix}`; strings.ReplaceAll(got.ResultLaTeX, "\n", "") != want {
		t.Errorf("result_latex = %q, want %q", got.ResultLaTeX, want)
	}
	if got.Conditions != nil {
		t.Errorf("conditions = %v, want none", got.Conditions)
	}
	// A matrix that was only read keeps the object it had.
	if got = runAlgebraOK(t, "simplify", "[[1,2],[3,4]]", "--output", "json"); got.Matrix != nil {
		t.Errorf("matrix = %v for a literal", got.Matrix)
	}
}

func TestListArithmeticDeclines(t *testing.T) {
	registerCatalogue()
	for _, tc := range []struct {
		args []string
		want []string
	}{
		{[]string{"simplify", "[1,2]+[1,2,3]"}, []string{"2 entries", "3 entries"}},
		{[]string{"expand", "[[1,2],[3,4]]*[[1,2,3]]"}, []string{"2 by 2 times 1 by 3"}},
		{[]string{"diff", "[x,1]*[1,x]", "x"}, []string{"dot", "cross"}},
		{[]string{"subs", "v+1", "v=[1,2]"}, []string{"the number 1"}},
		{[]string{"call", "matrix_det([[1,2],[3,4]]+1)"}, []string{"the number 1"}},
		{[]string{"call", "subs(v^2,v,[1,2])"}, []string{"power of a vector"}},
	} {
		got := requireUnsupported(t, tc.args...)
		for _, part := range tc.want {
			if !strings.Contains(got.Error, part) {
				t.Errorf("%v: the reason %q does not name %q", tc.args, got.Error, part)
			}
		}
	}
}

// The matrix flags take an expression whose value is a matrix.
func TestMatrixFlagExpressions(t *testing.T) {
	registerCatalogue()
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"inverse", "--matrix", "2*[[1,2],[3,4]]"}, "[[-1, 1/2], [3/4, -1/4]]"},
		{[]string{"inverse", "--matrix", "[[3,-4,5],[8,0,-3],[5,2,1]]*[[10,-6,-9],[6,-5,-7],[-10,9,12]]"},
			"[[59/380, 53/190, -167/380], [-223/570, -92/95, 979/570], [49/114, 18/19, -187/114]]"},
		{[]string{"det", "--matrix", "[[1,2],[3,4]]^3"}, "-8"},
		{[]string{"inverse", "--matrix", "[[sin(t),cos(t)],[cos(t),-sin(t)]]"}, "[[sin(t), cos(t)], [cos(t), -sin(t)]]"},
		{[]string{"call", "matrix_inverse(2*[[1,2],[3,4]])"}, "[[-1, 1/2], [3/4, -1/4]]"},
	} {
		if got := runAlgebraOK(t, append(tc.args, "--output", "json")...).Result; got != tc.want {
			t.Errorf("%v = %q, want %q", tc.args, got, tc.want)
		}
	}
	if raw := runLinalgJSON(t, "linsolve", "--matrix", "transpose([[1,3],[2,4]])", "--rhs", "[2,3]+[3,3]", "--output", "json").raw; !strings.Contains(raw, `"solutions":[["-4","9/2"]]`) {
		t.Errorf("linsolve: %s", raw)
	}
	for want, args := range map[string][]string{
		"error":       {"inverse", "--matrix", "[1,2]+[3,4]"},
		"unsupported": {"inverse", "--matrix", "[[1,2],[3,4]]+[[1,2,3]]"},
	} {
		if got := runAlgebraJSON(t, append(args, "--output", "json")...); got.obj.Status != want {
			t.Errorf("%v: %s", args, got.raw)
		}
	}
}
