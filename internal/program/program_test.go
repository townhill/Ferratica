package program

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// testEngine has one command, twice(expr, var), and the simplifier.
type testEngine struct{ files map[string]string }

func (testEngine) IsCommand(name string) bool { return name == "twice" }
func (testEngine) Reserved(name string) string {
	if name == "twice" {
		return "it is a command"
	}
	return ""
}
func (testEngine) Variables(string, []string) []int { return []int{1} }
func (testEngine) IsOption(_, arg string) bool      { return arg == "loud" }
func (testEngine) Run(_ context.Context, name string, args []string) (Answer, error) {
	return Answer{Result: "2*(" + args[0] + ")", Detail: args}, nil
}
func (testEngine) Simplify(_ context.Context, expr string) (string, []string, error) {
	out, err := polynomial.SimplifyString(expr, "x")
	return out, nil, err
}
func (e testEngine) ReadFile(name, _ string) (string, string, error) {
	text, ok := e.files[name]
	if !ok {
		return "", "", fmt.Errorf("no file %s", name)
	}
	return text, name, nil
}

func lastResult(t *testing.T, s *Session, text string) (string, error) {
	t.Helper()
	last := ""
	err := s.Run(context.Background(), "test", text, func(o Outcome) {
		if o.Result != "" {
			last = o.Result
		}
	})
	return last, err
}

func TestProgramStatements(t *testing.T) {
	for text, want := range map[string]string{
		"a := 2; a := a*a; a":                                                            "4",
		"f(x, y) := x - y; f(5, 3)":                                                      "2",
		"b := 2; f(x) := b*x; b := 9; f(3)":                                              "6",
		"f(x) := do b*x end; b := 9; f(3)":                                               "27",
		"s := 0\nfor k from 1 to 9 by 4 do s := s + k end\ns":                            "15",
		"for k from 3 to 1 do 7 end; 1":                                                  "1",
		"x := 1; for k in [2, 3] do x := x*k end; x":                                     "6",
		"n := 10; while n > 3 do n := n - 4 end; n":                                      "2",
		"if 1 > 2 then 1 elif 2 > 1 then 5 else 9 end":                                   "5",
		"x := 1; do local x := x + 1; x end":                                             "2",
		"x := 1; do local x := 7; x end; x":                                              "1",
		"even(n) := if(n = 0, 1, odd(n-1)); odd(n) := if(n = 0, 0, even(n-1)); even(10)": "1",
		"[[1, 2], [3, 4]][2][1] # an entry":                                              "3",
		"twice(3, x) + 1":                                                                "7",
		"g := [1,\n 2,\n 3]; g[3]":                                                       "3",
	} {
		if got, err := lastResult(t, NewSession(testEngine{}), text); err != nil || got != want {
			t.Errorf("%s: %q, %v, want %q", text, got, err, want)
		}
	}
}

func TestProgramErrorsHavePlaces(t *testing.T) {
	for text, want := range map[string]string{
		"a := 1\nb := )":                   "test:2:6",
		"a := 1\nfor k from 1 to 2 do\n k": "test:3:3",
		"end":                              "test:1:1",
		"a := 1\n  twice := 2":             "test:2:3",
		"do\n  1\n  [1][2]\nend":           "test:3:3",
		"f(x, x) := 1":                     "test:1:",
		"1; while y > 1 do 1 end":          "test:1:10",
		"local a":                          "test:1:1",
	} {
		_, err := lastResult(t, NewSession(testEngine{}), text)
		at := new(Error)
		if !errors.As(err, &at) || !strings.HasPrefix(at.Pos.String(), want) {
			t.Errorf("%s: %v at %v, want %s", text, err, at.Pos, want)
		}
	}
}

func TestProgramIncompleteBlock(t *testing.T) {
	s := NewSession(testEngine{})
	for _, text := range []string{"while 1 > 2 do", "for k from 1 to 2 do\nk", "f(x) := do", "if 1 > 0 then 1"} {
		if _, _, err := s.Line(context.Background(), text, false); !errors.Is(err, ErrIncomplete) {
			t.Errorf("%s: %v", text, err)
		}
	}
}

func TestLineHandsBackWhatIsNotItsOwn(t *testing.T) {
	s := NewSession(testEngine{})
	for _, text := range []string{"x^2 + 1", "sin(x", "x x", "foo(1)", "do*x", "x = 2", "1+1"} {
		outcomes, pass, err := s.Line(context.Background(), text, false)
		if len(outcomes) > 0 || pass != text || err != nil {
			t.Errorf("%s: %v, %q, %v", text, outcomes, pass, err)
		}
	}
}

func TestCommandArguments(t *testing.T) {
	s := NewSession(testEngine{})
	if _, err := lastResult(t, s, "x := 3; loud := 4; a := y + 1"); err != nil {
		t.Fatal(err)
	}
	// The second argument names a variable, which hides the definition; the name of an option stays.
	_, pass, err := s.Line(context.Background(), "twice(x*a, x)", false)
	if err != nil || pass != "twice(x*(y+1), x)" {
		t.Errorf("%q, %v", pass, err)
	}
	if _, pass, err = s.Line(context.Background(), "twice(x*a, z, loud)", false); err != nil || pass != "twice(3*(y+1), z, loud)" {
		t.Errorf("%q, %v", pass, err)
	}
}

func TestLoadedFilesDefine(t *testing.T) {
	s := NewSession(testEngine{files: map[string]string{"lib": "f(x) := x + 1\nc := f(1)"}})
	if got, err := lastResult(t, s, "load(\"lib\"); f(c)"); err != nil || got != "3" {
		t.Errorf("%q, %v", got, err)
	}
	var names []string
	for _, d := range s.Definitions() {
		names = append(names, d.Head())
	}
	if !slices.Equal(names, []string{"c", "f(x)"}) {
		t.Errorf("%v", names)
	}
}
