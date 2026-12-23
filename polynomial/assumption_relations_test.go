package polynomial

import (
	"strings"
	"testing"
)

// TestSimplifyUsesComparisons holds simplifications under comparisons of expressions, chains and
// equations.
func TestSimplifyUsesComparisons(t *testing.T) {
	checkAssumptionRows(t, []assumptionRow{
		{expr: "abs(x-1)", assume: "x > 1", want: "x - 1"},
		{expr: "abs(x-1)", assume: "x >= 1", want: "x - 1"},
		{expr: "abs(x-1)", assume: "1 < x", want: "x - 1"},
		{expr: "abs(x-1)", assume: "x < 1", want: "1 - x"},
		{expr: "abs(x-1)", assume: "x > 0", want: "abs(x-1)"},
		{expr: "abs(x-y)", assume: "x < y", want: "y - x"},
		{expr: "abs(x-y)", assume: "x < z; z < y", want: "y - x"},
		{expr: "abs(x)+abs(x-1)", assume: "0 < x < 1", want: "1"},
		{expr: "abs(a-2*b)", assume: "a > 2*b", want: "a - 2*b"},
		{expr: "abs(a)", assume: "a > 2*b; b > 0", want: "a"},
		{expr: "abs(a)", assume: "a > 2*b", want: "abs(a)"},
		{expr: "sqrt(x^2)", assume: "x > 1", want: "x"},
		{expr: "sqrt(x^2)", assume: "x > sqrt(2)", want: "x"},
		{expr: "sqrt(x^2-2*x+1)", assume: "x < 1", want: "1 - x"},
		{expr: "sqrt((x-1)^2)", assume: "x > 1", want: "x - 1"},
		{expr: "abs(x*y-1)", assume: "x*y > 1", want: "x*y - 1"},
		{expr: "abs(x^2-1)", assume: "-1 < x < 1", want: "1 - x^2"},
		{expr: "abs(1-r)", assume: "abs(r) < 1; r real", want: "1 - r"},
		{expr: "sqrt((1-r)^2)", assume: "abs(r) < 1"}, // r may be complex
		{expr: "abs(sin(x))", assume: "0 < x < pi", want: "sin(x)"},
		{expr: "abs(n-3)", assume: "n integer; n > 2", want: "n - 3"},
		{expr: "abs(2*n-5)", assume: "n integer; 2*n > 4", want: "2*n - 5"},
		{expr: "abs(m-n)", assume: "m != n"},
		{expr: "abs(x)", assume: "x < 10", want: "abs(x)"},
		// Equations.
		{expr: "sqrt(x^2)", assume: "x >= 0; x <= 0", want: "0"},
		{expr: "sqrt(x^2)", assume: "x >= 2; x <= 2", want: "2"},
		{expr: "sqrt(x^2)", assume: "x = 3", want: "3"},
		{expr: "sqrt(x^2)", assume: "x = -3", want: "3"},
		{expr: "sqrt(x^2)", assume: "x = y", want: "sqrt(x^2)"},
		{expr: "x^2-y^2", assume: "x = y", want: "0"},
		{expr: "x+y", assume: "x = y + 1", want: "2*y + 1"},
	})
}

func TestAssumeReadsComparisons(t *testing.T) {
	for _, tc := range []struct{ statement, read string }{
		{"x>0", "x > 0"}, {"0<x", "0 < x"}, {"x real", "x real"}, {"n  int", "n integer"}, {"0<x<1", "0 < x < 1"},
		{"a>2*b", "a > 2*b"}, {"x==1", "x = 1"}, {"x ≥ 0", "x >= 0"}, {"m≠n", "m != n"}, {"0 < x < oo", "0 < x < oo"},
		{"abs(z) <= 1", "abs(z) <= 1"},
	} {
		ClearAssumptions()
		if read, err := AssumeStatement(tc.statement); err != nil || read != tc.read {
			t.Errorf("%q was read as %q, %v, want %q", tc.statement, read, err, tc.read)
		}
	}
	ClearAssumptions()
}

// What the shell prints for a word or a comparison with 0 stays as it was.
func TestAssumeStringPrintsWhatWasAssumed(t *testing.T) {
	t.Cleanup(ClearAssumptions)
	for _, tc := range []struct{ statement, want string }{
		{"x > 0", "assumed x: real, positive"},
		{"0 >= x", "assumed x: real, nonpositive"},
		{"n integer", "assumed n: real, integer"},
		{"x > 1", "assumed x > 1"},
		{"0 < x < 1", "assumed 0 < x < 1"},
	} {
		ClearAssumptions()
		if got, err := AssumeString(tc.statement); err != nil || got != tc.want {
			t.Errorf("assume(%s) = %q, %v, want %q", tc.statement, got, err, tc.want)
		}
	}
	if got, want := AssumptionsString(), "assumptions = x: real, positive; x < 1"; got != want {
		t.Errorf("the assumptions are %q, want %q", got, want)
	}
	withoutAssumptions([]string{"x"}, func() {
		if got := AssumptionsString(); got != "assumptions = none" {
			t.Errorf("with x set aside: %q", got)
		}
	})
	if got, want := AssumptionsString(), "assumptions = x: real, positive; x < 1"; got != want {
		t.Errorf("after x was set aside: %q, want %q", got, want)
	}
}

func TestAssumeFindsContradictions(t *testing.T) {
	t.Cleanup(ClearAssumptions)
	for _, statements := range []string{
		"x > 0; x < 0", "x > 1; x < 0", "x >= 0; x <= 0; x != 0", "x < y; y < z; z < x", "n integer; n = 1/2",
		"n integer; 0 < n < 1", "x = 1; x = 2", "x = 1; x < 0", "x > y; x = y", "x > 0; -x > 0",
	} {
		ClearAssumptions()
		list := strings.Split(statements, ";")
		for i, s := range list {
			before := AssumptionsString()
			_, err := AssumeStatement(s)
			if last := i == len(list)-1; last != (err != nil) {
				t.Errorf("%s: %q gives the error %v", statements, s, err)
			}
			if err != nil {
				if !strings.Contains(err.Error(), "conflicting assumptions") {
					t.Errorf("%s: %v", statements, err)
				}
				if got := AssumptionsString(); got != before {
					t.Errorf("%s: a refused assumption changed %q to %q", statements, before, got)
				}
			}
		}
	}
}

func TestAssumeRejectsWhatItCannotRead(t *testing.T) {
	ClearAssumptions()
	t.Cleanup(ClearAssumptions)
	for _, s := range []string{"", "x", "x >", "> 0", "x > 0 <", "1 < 2", "x > i", "x > oo", "x > )", "a b c", "pi > 0", "0 < x < 1 <"} {
		if read, err := AssumeStatement(s); err == nil {
			t.Errorf("%q was read as %q", s, read)
		}
		if got := AssumptionsString(); got != "assumptions = none" {
			t.Errorf("%q left %q", s, got)
		}
	}
}
