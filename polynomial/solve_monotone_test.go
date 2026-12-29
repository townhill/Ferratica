package polynomial

import (
	"errors"
	"testing"
)

func TestSolveMonotoneEquationForARealUnknown(t *testing.T) {
	if res, err := SolveEquationString("2^x + 3^x = 13", "x"); !errors.Is(err, ErrSolveDeclined) {
		t.Errorf("2^x + 3^x = 13 without an assumption: %v, %v, want it declined", res, err)
	}
	for equation, want := range map[string]string{
		"2^x + 3^x = 13":         "2",
		"2^x + 3^x = 5":          "1",
		"2^x + 3^x = 2":          "0",
		"2^x + 3^x = 5/6":        "-1",
		"4^x + 2*x = 3":          "1/2",
		"3 - 2^(-x) - 5^(-x)= 1": "0",
		"exp(x) + exp(2*x) = 2":  "0",
	} {
		res, err := SolveRealEquationString(equation, "x")
		if err != nil || len(res.Solutions) != 1 || res.Solutions[0] != want {
			t.Errorf("%s: %v, %v, want %s", equation, res, err, want)
			continue
		}
		solveTestSatisfies(t, equation, res, nil)
	}
	// One sign of the derivative, and no rational solution: declined, not "no solution".
	for _, equation := range []string{"2^x + 3^x = 7", "2^x + 3^x = -1"} {
		if res, err := SolveRealEquationString(equation, "x"); !errors.Is(err, ErrSolveDeclined) || errors.Is(err, ErrNoRealMethod) {
			t.Errorf("%s: %v, %v, want it declined with a reason", equation, res, err)
		}
	}
	// The derivative changes its sign, or the equation has another form.
	for _, equation := range []string{"3^x - 2^x = 1", "2^x - x = 2", "x = cos(x)", "x*2^x = 8", "a*2^x + 3^x = 13"} {
		if res, err := SolveRealEquationString(equation, "x"); !errors.Is(err, ErrNoRealMethod) {
			t.Errorf("%s: %v, %v, want no method for it", equation, res, err)
		}
	}
}
