package cmd

import (
	"encoding/json"
	"slices"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The commands with algebraic numbers RootOf(P, k), certified simplification, definite sums and recurrences, as a user calls them.

func jsonFields(t *testing.T, args ...string) map[string]any {
	t.Helper()
	run := runAlgebraJSON(t, append(args, "--output", "json")...)
	fields := map[string]any{}
	if err := json.Unmarshal([]byte(run.raw), &fields); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, run.raw)
	}
	return fields
}

func compact(s any) string {
	text, _ := s.(string)
	return strings.ReplaceAll(text, " ", "")
}

func TestExactCommandsCLI(t *testing.T) {
	quintic := []string{"RootOf(x^5-x-1,0)", "RootOf(x^5-x-1,1)", "RootOf(x^5-x-1,2)", "RootOf(x^5-x-1,3)", "RootOf(x^5-x-1,4)"}
	companion := "[[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,1,0,0,0]]"
	for _, tc := range []struct {
		args  []string
		holds []string // parts of the result, without spaces
	}{
		{[]string{"solve", "x^5-x-1=0", "x"}, quintic},
		{[]string{"solve", "(x-1)*(x^5-x-1)=0", "x"}, append([]string{"1"}, quintic...)},
		{[]string{"solve", "x^5-x-1=0", "x", "--assume", "x>0"}, quintic[:1]},
		{[]string{"solve", "x^5-x-1>0", "x"}, quintic[:1]},
		{[]string{"eigenvalues", "--matrix", companion}, quintic},
		{[]string{"eigenvectors", "--matrix", companion}, quintic},
		{[]string{"minimize", "x^6/6-x^2/2-x", "--vars", "x"}, []string{"RootOf("}},
		{[]string{"critical", "x^6/6-x^2/2-x", "--vars", "x"}, quintic[:1]},
		{[]string{"diff", "x*RootOf(t^5-t-1,0)", "x"}, []string{"RootOf("}},
		{[]string{"simplify", "sqrt(5+2*sqrt(6))"}, []string{"sqrt(2)", "sqrt(3)"}},
		{[]string{"simplify", "gamma(x+1)/gamma(x)"}, []string{"x"}},
		{[]string{"simplify", "arctan(x)+arctan(1/x)", "--assume", "x>0"}, []string{"(1/2)*pi"}},
		{[]string{"sum", "binomial(n,k)", "k", "0", "n"}, []string{"2^n"}},
		{[]string{"rsolve", "a(n+1)=2*a(n)+1", "a", "n", "--ic", "a(0)=0"}, []string{"2^n-1"}},
	} {
		got := jsonFields(t, tc.args...)
		if got["status"] != "ok" {
			t.Errorf("%v: %v %v", tc.args, got["status"], got["error"])
			continue
		}
		for _, part := range tc.holds {
			if !strings.Contains(compact(got["result"]), part) {
				t.Errorf("%v: the result %v lacks %s", tc.args, got["result"], part)
			}
		}
		if got["result_latex"] == nil && got["solutions_latex"] == nil {
			t.Errorf("%v: no LaTeX for %v", tc.args, got["result"])
		}
	}
	for _, args := range [][]string{
		{"solve", "x^5+a*x+1=0", "x"},
		{"sum", "(-1)^k/(2*k+1)^2", "k", "0", "oo"},
		{"rsolve", "a(n+1)=a(n)^2", "a", "n"},
	} {
		requireUnsupported(t, args...)
	}
	for _, args := range [][]string{
		{"rsolve", "a(n+1)=(", "a", "n"},
		{"rsolve", "a(n+1)=a(n)", "a", "a"},
		{"rsolve", "a(n+1)=a(n)", "a", "n", "--ic", "a(0"},
	} {
		requireInputError(t, args...)
	}
}

func TestSumCLIRecurrence(t *testing.T) {
	got := jsonFields(t, "sum", "binomial(n,k)^3", "k", "0", "n")
	if got["status"] != "unsupported" || got["no_closed_form"] != true || got["recurrence_condition"] != "n >= 0" ||
		compact(got["recurrence"]) != "(n+2)^2*F(n+2)=(7*n^2+21*n+16)*F(n+1)+8*(n+1)^2*F(n)" || got["recurrence_latex"] == nil {
		t.Errorf("sum binomial(n,k)^3: %v", got)
	}
	got = jsonFields(t, "sum", "(-1)^k*binomial(n,k)", "k", "0", "n")
	if got["result"] != "0" || !slices.Equal(got["exceptions"].([]any), []any{"n = 0: 1"}) {
		t.Errorf("the alternating sum: %v", got)
	}
}

func TestRSolveCLI(t *testing.T) {
	got := jsonFields(t, "rsolve", "a(n+2)=4*a(n+1)-4*a(n)", "a", "n")
	if compact(got["result"]) != "2^n*(C1+C2*n)" || !slices.Equal(got["constants"].([]any), []any{"C1", "C2"}) || got["order"] != 2.0 || got["result_latex"] == nil {
		t.Errorf("rsolve: %v", got)
	}
	text, err := runAlgebraText(t, "rsolve", "a(n+1)=(n+1)*a(n)", "a", "n", "--ic", "a(0)=1")
	if err != nil || strings.TrimSpace(text) != "a(n) = factorial(n)\nNote: this holds for n >= 0." {
		t.Errorf("rsolve prints %q, %v", text, err)
	}
	if c, _, err := rootCmd.Find([]string{"rsolve"}); err != nil || c.Flags().Lookup("ic") == nil || !strings.Contains(rootCmd.Long, "rsolve") {
		t.Errorf("rsolve is not listed: %v", err)
	}
	out, handled, err := rsolveRepl([]string{"a(n+1)=2*a(n)+1", "a", "n", "a(0)=0"}, polynomial.OutputSyntax(""))
	if err != nil || !handled || !strings.Contains(compact(out), "=2^n-1") {
		t.Errorf("the REPL prints %q, %v", out, err)
	}
}
