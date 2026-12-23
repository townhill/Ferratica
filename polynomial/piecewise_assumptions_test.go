package polynomial

import (
	"slices"
	"testing"
)

// Functions by cases under assumptions: the assumptions decide the conditions on the symbols.

func assuming(t *testing.T, statements []string, f func()) {
	t.Helper()
	ClearAssumptions()
	defer ClearAssumptions()
	for _, s := range statements {
		if _, err := AssumeStatement(s); err != nil {
			t.Fatalf("assume %s: %v", s, err)
		}
	}
	f()
}

func TestCasesSimplifyUnderAssumptions(t *testing.T) {
	const onA = "piecewise(1, a > 0, 2)"
	for _, tc := range []struct {
		expr   string
		assume []string
		want   string
	}{
		{onA, []string{"a > 0"}, "1"}, {onA, []string{"a > 1"}, "1"}, {onA, []string{"a < 0"}, "2"},
		{onA, []string{"a = 3"}, "1"}, {onA, []string{"a = -3"}, "2"},
		{onA, []string{"a != 0"}, onA}, {onA, []string{"b > 0"}, onA}, {onA, []string{"a >= 0"}, onA},
		{"piecewise(1, a != 0, 2)", []string{"a != 0"}, "1"}, {"piecewise(1, a = 0, 2)", []string{"a != 0"}, "2"},
		{"piecewise(1, a > b, 2)", []string{"a > 2*b", "b > 0"}, "1"},
		{"piecewise(1, a > b, 2)", []string{"a = b+1"}, "1"},
		{"piecewise(1, a > b, 2)", []string{"a > 0", "b > 0"}, "piecewise(1, a > b, 2)"},
		// a != 0 does not say that a is real: the square of i is negative.
		{"piecewise(1, a^2 > 0, 2)", []string{"a != 0"}, "piecewise(1, a^2 > 0, 2)"},
		{"piecewise(1, a^2 > 0, 2)", []string{"a != 0", "a real"}, "1"},
		{"piecewise(sqrt(a^2), x <= 0, abs(a))", []string{"a > 0"}, "a"},
		{"piecewise(-x, x < 0, x)", []string{"x >= 0"}, "x"},
	} {
		assuming(t, tc.assume, func() {
			if got, err := SimplifyExactString(tc.expr); err != nil || got != tc.want {
				t.Errorf("%s under %q: %s (%v), want %s", tc.expr, tc.assume, got, err, tc.want)
			}
		})
	}
}

// TestCasesUnderAssumptionsAgreeWithNumbers: an answer found for a symbol has, at numbers that satisfy
// the assumptions, the value of the problem with the number in it.
func TestCasesUnderAssumptionsAgreeWithNumbers(t *testing.T) {
	const points = 3
	for _, tc := range []struct {
		expr   string
		assume string
		at     [points]string
		limits []string // the points of the limits
	}{
		{"piecewise(1, x < a, 2)", "0 < a < 3", [points]string{"1/2", "1", "5/2"}, []string{"a", "oo", "-oo"}},
		{"piecewise(x^2, x <= a, a*x)", "0 < a < 3", [points]string{"4/3", "2", "14/5"}, []string{"a", "-oo"}},
		{"piecewise(x, x > a)*0+piecewise(x, x > a, a)", "a < -1", [points]string{"-2", "-3/2", "-7"}, []string{"1", "2"}},
		{"piecewise(1, x < a, 2)", "a > 5", [points]string{"6", "11/2", "9"}, []string{"a", "0", "oo"}},
		{"piecewise(x, a > 1, 5)", "a > 2", [points]string{"3", "9/4", "8"}, []string{"1", "oo"}},
		{"max(x, a)", "a > 3", [points]string{"4", "7/2", "10"}, []string{"a", "oo", "0"}},
	} {
		answers := map[string]string{}
		assuming(t, []string{tc.assume}, func() {
			value, err := definiteValue(tc.expr, "x", "0", "3")
			if err != nil {
				t.Errorf("defint %s under %s: %v", tc.expr, tc.assume, err)
			} else {
				answers["defint"] = value
			}
			for _, p := range tc.limits {
				if value, err = LimitString(tc.expr, "x", p); err != nil {
					t.Errorf("limit of %s at %s under %s: %v", tc.expr, p, tc.assume, err)
					continue
				}
				answers[p] = value
			}
		})
		for _, a := range tc.at {
			with := func(text string) string {
				got, err := SubsArithmeticString(text, map[string]string{"a": a})
				if err != nil {
					t.Fatalf("%s at a = %s: %v", text, a, err)
				}
				return got
			}
			for problem, answer := range answers {
				var want string
				var err error
				if problem == "defint" {
					want, err = definiteValue(with(tc.expr), "x", "0", "3")
				} else {
					point := problem
					if point == "a" {
						point = a
					}
					want, err = LimitString(with(tc.expr), "x", point)
				}
				if err != nil {
					t.Errorf("%s of %s at a = %s: %v", problem, tc.expr, a, err)
					continue
				}
				if want == answer { // oo and undefined among them
					continue
				}
				if !near(numberIn(t, with(answer)), numberIn(t, want), 1e-12) {
					t.Errorf("%s of %s: %s under %s, but %s for a = %s", problem, tc.expr, answer, tc.assume, want, a)
				}
			}
		}
	}
}

// What is assumed about the variable is about the x outside the problem. The derivative at the end of
// what an assumption allows is still that of the function: abs(x) has none at 0 for x >= 0.
func TestCasesVariableIsBound(t *testing.T) {
	assuming(t, []string{"x > 0"}, func() {
		if got, err := LimitString("piecewise(-x, x < 0, x)", "x", "-1"); err != nil || got != "1" {
			t.Errorf("limit at -1: %s (%v), want 1", got, err)
		}
		if got, err := definiteValue("piecewise(-x, x < 0, x)", "x", "-1", "2"); err != nil || got != "5/2" {
			t.Errorf("integral from -1 to 2: %s (%v), want 5/2", got, err)
		}
	})
	for _, tc := range []struct {
		assume, want string
		excluded     []string
	}{
		{"x > 0", "1", nil},
		{"x >= 0", "piecewise(1, x > 0)", []string{"x = 0"}},
		{"x < 5", "piecewise(-1, x < 0, 1, x > 0)", []string{"x = 0"}},
	} {
		assuming(t, []string{tc.assume}, func() {
			d, err := DiffPartialString("piecewise(-x, x < 0, x)", []string{"x"})
			if err != nil {
				t.Fatal(err)
			}
			got, points := RewriteResultUnderAssumptions(d.Text, false), PointsUnderAssumptions(d.Excluded)
			if got != tc.want || !slices.Equal(points, tc.excluded) {
				t.Errorf("derivative under %s: %s without %q, want %s without %q", tc.assume, got, points, tc.want, tc.excluded)
			}
		})
	}
}

func TestAssumptionHoldsNoCases(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if read, err := AssumeStatement("piecewise(1, x > 0, 2) > 0"); err == nil {
		t.Errorf("read as %s", read)
	}
	if left := assumedSymbols(); len(left) != 0 {
		t.Errorf("something is assumed about %q", left)
	}
}
