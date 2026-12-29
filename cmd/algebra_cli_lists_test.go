package cmd

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The calls of the "exact constants and lists" table, as a client runs them.
func TestAlgebraCLIExactConstantsAndLists(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"simplify", "arcsin(1)"}, "pi/2"},
		{[]string{"simplify", "sqrt(9/2)"}, "3*sqrt(2)/2"},
		{[]string{"subs", "x^2*y", "x=1", "y=2"}, "2"},
		{[]string{"simplify", "[x+x,y*y]"}, "[2*x, y^2]"},
		{[]string{"expand", "[(x+1)^2,y]"}, "[x^2 + 2*x + 1, y]"},
		// Nested lists and matrices, for every command that takes them.
		{[]string{"simplify", "[[x+x,arcsin(1)],[[],y*y]]"}, "[[2*x, pi/2], [[], y^2]]"},
		{[]string{"expand", "[[(x+1)^2,1],[0,[x*(x+1)]]]"}, "[[x^2 + 2*x + 1, 1], [0, [x^2 + x]]]"},
		{[]string{"factor", "[[x^2-1,x],[4,1/(x^2-1)]]"}, ""},
		{[]string{"apart", "[1/(x^2-1),[x,1]]", "x"}, ""},
		{[]string{"trigsimp", "[2*sin(x)*cos(x),[sin(x)^2+cos(x)^2]]"}, "[sin(2*x), [1]]"},
		{[]string{"subs", "[[x^2,x*y],[1,x+3]]", "x=2"}, "[[4, 2*y], [1, 5]]"},
		{[]string{"subs", "a/(x/y)", "x=-2", "y=3"}, "a/(-2/3)"},
		{[]string{"simplify", "[]"}, "[]"},
		{[]string{"expand", "[]"}, "[]"},
		{[]string{"simplify", "[sqrt(x^2)]", "--assume", "x > 0"}, "[x]"},
	} {
		got := runAlgebraOK(t, append(tc.args, "--output", "json")...)
		if tc.want != "" && got.Result != tc.want {
			t.Errorf("%v = %q, want %q", tc.args, got.Result, tc.want)
		}
		if strings.Contains(got.Result, "List(") {
			t.Errorf("%v printed %q", tc.args, got.Result)
		}
	}
}

// Each entry of a list is what the command prints for the entry alone.
func TestAlgebraCLIListEntriesMatchSingleResults(t *testing.T) {
	entries := []string{"(x+1)^2 - 1", "1/(x^2-1)", "x^3-x"}
	for _, command := range []string{"simplify", "expand", "factor", "apart", "trigsimp"} {
		single := make([]string, len(entries))
		for i, e := range entries {
			single[i] = runAlgebraOK(t, command, e, "--output", "json").Result
		}
		want := "[" + strings.Join(single, ", ") + "]"
		if got := runAlgebraOK(t, command, "["+strings.Join(entries, ",")+"]", "--output", "json").Result; got != want {
			t.Errorf("%s of the list = %q, want %q", command, got, want)
		}
	}
}

func TestAlgebraCLIListDeclinesNameTheEntry(t *testing.T) {
	if got := requireUnsupported(t, "factor", "[x^2-1,[y,sqrt(2)*x+sqrt(3)*y]]"); !strings.Contains(got.Error, "entry 2,2") {
		t.Errorf("the reason %q does not name the entry", got.Error)
	}
	requireInputError(t, "simplify", "[x,0/0]")
	requireInputError(t, "simplify", "[x,")
}

func TestEvalfAtTheEndOfTheRealDomain(t *testing.T) {
	points := filepath.Join(t.TempDir(), "points.json")
	if err := os.WriteFile(points, []byte(`[{"x":[1,0]},{"x":[1.0000000000000002,0]}]`), 0o600); err != nil {
		t.Fatal(err)
	}
	read, err := readEvalPoints(points)
	if err != nil {
		t.Fatal(err)
	}
	values := evalAnswerAt("arcsin(x)", "x", read, evalValueDigits)
	if len(values) != 2 || values[0].Error != "" || !strings.HasPrefix(values[0].Re, "1.5707963267948966192313") || values[0].Im != "0.0" {
		t.Fatalf("arcsin(1): %+v", values)
	}
	if values[1].Error != "" || values[1].Im == "0.0" {
		t.Errorf("just outside the domain: %+v, want a complex number", values[1])
	}
}
