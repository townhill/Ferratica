package polynomial

import (
	"reflect"
	"strings"
	"testing"
)

func TestSolveInequalityCasesOfTheTable(t *testing.T) {
	for _, c := range []struct {
		condition string
		want      []InequalityCase
		env       map[string]string
	}{
		{"a*x > 1", []InequalityCase{{"a > 0", []string{"x > 1/a"}}, {"a < 0", []string{"x < 1/a"}}, {"a = 0", []string{}}}, map[string]string{"a": "3"}},
		{"x^2 > 2*x + a", []InequalityCase{
			{"a + 1 < 0", []string{"x real"}},
			{"a + 1 = 0", []string{"x < 1", "x > 1"}},
			{"a + 1 > 0", []string{"x < 1 - sqrt(a + 1)", "x > 1 + sqrt(a + 1)"}},
		}, map[string]string{"a": "3"}},
		// The ends and the other comparisons.
		{"a*x >= 1", []InequalityCase{{"a > 0", []string{"x >= 1/a"}}, {"a < 0", []string{"x <= 1/a"}}, {"a = 0", []string{}}}, map[string]string{"a": "3"}},
		{"a*x < 1", []InequalityCase{{"a > 0", []string{"x < 1/a"}}, {"a < 0", []string{"x > 1/a"}}, {"a = 0", []string{"x real"}}}, map[string]string{"a": "3"}},
		{"a*x > b", []InequalityCase{
			{"a > 0", []string{"x > b/a"}}, {"a < 0", []string{"x < b/a"}},
			{"a = 0 and b < 0", []string{"x real"}}, {"a = 0 and b >= 0", []string{}},
		}, map[string]string{"a": "3", "b": "5"}},
		{"x^2 <= a", []InequalityCase{
			{"a < 0", []string{}}, {"a = 0", []string{"x = 0"}}, {"a > 0", []string{"-sqrt(a) <= x <= sqrt(a)"}},
		}, map[string]string{"a": "3"}},
		{"x^2 >= a", []InequalityCase{{"a <= 0", []string{"x real"}}, {"a > 0", []string{"x <= -sqrt(a)", "x >= sqrt(a)"}}}, map[string]string{"a": "3"}},
		{"x^2 < a", []InequalityCase{{"a <= 0", []string{}}, {"a > 0", []string{"-sqrt(a) < x < sqrt(a)"}}}, map[string]string{"a": "3"}},
		{"-x^2 + a > 0", []InequalityCase{{"a <= 0", []string{}}, {"a > 0", []string{"-sqrt(a) < x < sqrt(a)"}}}, map[string]string{"a": "3"}},
	} {
		got, err := SolveInequalityCases(c.condition, "x")
		if err != nil || len(got) != len(c.want) {
			t.Errorf("%s: %v, %v, want %v", c.condition, got, err, c.want)
			continue
		}
		for i, want := range c.want {
			if got[i].Condition != want.Condition || !solveTestSamePieces(t, got[i].Solutions, want.Solutions, c.env) {
				t.Errorf("%s: case %d is %v, want %v", c.condition, i, got[i], want)
			}
			if got[i].Solutions == nil {
				t.Errorf("%s: case %d has no list of solutions", c.condition, i)
			}
		}
	}
}

func TestSolveInequalityCasesWithALeadingSymbol(t *testing.T) {
	got, err := SolveInequalityCases("a*x^2 > 1", "x")
	if err != nil {
		t.Fatal(err)
	}
	// a > 0 with the discriminant 4*a > 0, a < 0 with 4*a < 0, and a = 0: 0 > 1.
	byCondition := map[string][]string{}
	for _, c := range got {
		byCondition[c.Condition] = c.Solutions
	}
	if s := byCondition["a > 0"]; len(s) != 2 || !solveTestSamePieces(t, s, []string{"x < -sqrt(1/a)", "x > sqrt(1/a)"}, map[string]string{"a": "3"}) {
		t.Errorf("a*x^2 > 1 for a > 0: %q (all cases %v)", s, got)
	}
	for _, c := range got {
		if strings.Contains(c.Condition, "a < 0") || strings.Contains(c.Condition, "a = 0") {
			if len(c.Solutions) != 0 {
				t.Errorf("a*x^2 > 1: %v has solutions", c)
			}
		}
	}
}

func TestSolveInequalityCasesUnderAssumptions(t *testing.T) {
	assume := func(statements ...string) {
		t.Helper()
		ClearAssumptions()
		for _, s := range statements {
			if _, err := AssumeStatements(s); err != nil {
				t.Fatalf("assume %q: %v", s, err)
			}
		}
	}
	defer ClearAssumptions()
	assume("b^2 < 4*c")
	got, err := SolveInequalityCases("x^2 + b*x + c > 0", "x")
	if err != nil || len(got) != 1 || got[0].Condition != "" || !reflect.DeepEqual(got[0].Solutions, []string{"x real"}) {
		t.Errorf("x^2 + b*x + c > 0 under b^2 < 4*c: %v, %v, want every real x", got, err)
	}
	got, err = SolveInequalityCases("x^2 + b*x + c < 0", "x")
	if err != nil || len(got) != 1 || got[0].Condition != "" || len(got[0].Solutions) != 0 {
		t.Errorf("x^2 + b*x + c < 0 under b^2 < 4*c: %v, %v, want no solution", got, err)
	}
	assume("a > 0")
	got, err = SolveInequalityCases("a*x > 1", "x")
	if err != nil || len(got) != 1 || got[0].Condition != "" || !reflect.DeepEqual(got[0].Solutions, []string{"x > 1/a"}) {
		t.Errorf("a*x > 1 under a > 0: %v, %v", got, err)
	}
	assume("a < 0")
	got, err = SolveInequalityCases("a*x > 1", "x")
	if err != nil || len(got) != 1 || !reflect.DeepEqual(got[0].Solutions, []string{"x < 1/a"}) {
		t.Errorf("a*x > 1 under a < 0: %v, %v", got, err)
	}
	// Without the assumption all three cases of the discriminant remain.
	ClearAssumptions()
	got, err = SolveInequalityCases("x^2 + b*x + c > 0", "x")
	if err != nil || len(got) != 3 || got[0].Condition != "b^2 - 4*c < 0" || got[1].Condition != "b^2 - 4*c = 0" || got[2].Condition != "b^2 - 4*c > 0" {
		t.Errorf("x^2 + b*x + c > 0: %v, %v", got, err)
	}
}

func TestSolveInequalityCasesDecline(t *testing.T) {
	for _, condition := range []string{
		"a*x^3 > 1",         // degree 3
		"x/a > 1",           // a symbol in a denominator
		"a*exp(x) > 1",      // not a polynomial in x
		"sqrt(a)*x > 1",     // not a polynomial in a
		"a*x > 1 and x < 2", // more than one comparison
	} {
		got, err := SolveInequalityCases(condition, "x")
		if err == nil || !IsDeclined(err) {
			t.Errorf("%s: %v, %v, want it declined", condition, got, err)
		}
	}
	if !InequalityHasSymbols([]string{"a*x > 1"}, "x") || InequalityHasSymbols([]string{"pi*x > e"}, "x") {
		t.Error("InequalityHasSymbols: a is a symbol, pi and e are not")
	}
}
