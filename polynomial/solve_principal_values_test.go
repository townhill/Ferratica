package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// solutionCount solves an equation in x alone and as a system with y = 1. Both must agree.
func solutionCount(t *testing.T, equation string) int {
	t.Helper()
	single, err := SolveEquationString(equation, "x")
	if err != nil {
		t.Errorf("%s: %v", equation, err)
		return -1
	}
	system, err := SolveSystemStrings([]string{equation, "y = 1"}, []string{"x", "y"})
	if err != nil {
		t.Errorf("%s, y = 1: %v", equation, err)
		return -1
	}
	if len(single.Solutions) != len(system.Solutions) {
		t.Errorf("%s: alone %v, in a system %v", equation, single.Solutions, system.Solutions)
	}
	return len(single.Solutions)
}

// A constant that is small is not zero: the candidate x = 1/10^60 of sqrt(x) = -1/10^30 leaves
// only 2/10^30, and is still no solution.
func TestSolveSmallConstantsOnTheWrongBranch(t *testing.T) {
	for _, tc := range []struct {
		equation string
		want     int
	}{
		{"sqrt(x) = -1/10^30", 0},
		{"sqrt(x) = -10^-30", 0},
		{"sqrt(x) = -1/10^400", 0}, // 0 in a float64
		{"sqrt(x) = 1/10^400", 1},
		{"sqrt(x) = -exp(-100)", 0},
		{"sqrt(x) = exp(-100)", 1},
		{"sqrt(x) = 0", 1},
		{"x^(1/3) = 1 + (sqrt(3) + 1/10^30)*i", 0},
		{"x^(-1/2) = -1/10^30", 0},
		{"x^(-1/2) = 1/10^30", 1},
		{"sqrt(x) = sqrt(-2)/10^30", 1},
		{"sqrt(x) = -sqrt(-2)/10^30", 0},
		{"log(x) = i*(pi + 1/10^30)", 0},
		{"log(x) = i*(pi - 1/10^30)", 1},
		{"log(x) = i*(-pi + 1/10^5)", 1},
		{"log(x) = -i*(pi + 1/10^30)", 0},
		{"log(x) = i*pi", 1},
		{"log(x) = -i*pi", 0},
		{"asin(x) = pi/2 + 1/10^30", 0},
		{"asin(x) = pi/2 - 1/10^30", 1},
		{"asin(x) = -pi/2 - 1/10^30", 0},
		{"acos(x) = -1/10^30", 0},
		{"acos(x) = 1/10^30", 1},
		{"acos(x) = pi + 1/10^30", 0},
		{"acos(x) = pi - 1/10^30", 1},
		{"atan(x) = pi/2 + 1/10^30", 0},
		{"atan(x) = pi/2 - 1/10^30", 1},
	} {
		if got := solutionCount(t, tc.equation); got != tc.want {
			t.Errorf("%s: %d solutions, want %d", tc.equation, got, tc.want)
		}
	}
	// Next to a cut the evaluator reads the value on the cut. Alone the solution is proved without
	// it, and the system, whose solutions are always checked, is declined.
	for _, equation := range []string{"log(x) = i*(1/10^30 - pi)", "sqrt(x) = 1/10^30 - i", "x^(-1/2) = 1/10^30 + i", "x^(1/3) = 1 - (sqrt(3) - 1/10^30)*i"} {
		if got, err := SolveEquationString(equation, "x"); err != nil || len(got.Solutions) != 1 {
			t.Errorf("%s: %+v, %v, want one solution", equation, got, err)
		}
		if got, err := SolveSystemStrings([]string{equation, "y = 1"}, []string{"x", "y"}); err == nil && len(got.Solutions) != 1 {
			t.Errorf("%s, y = 1: %+v", equation, got)
		}
	}
	// Exactly on the edge of the sector, whose upper side belongs to it.
	for equation, want := range map[string]int{"x^(1/3) = 1 + sqrt(3)*i": 1, "x^(1/3) = 1 - sqrt(3)*i": 0} {
		if got, err := SolveEquationString(equation, "x"); err != nil || len(got.Solutions) != want {
			t.Errorf("%s: %+v, %v, want %d solutions", equation, got, err, want)
		}
	}
	// The mirror images of a value on the cut differ by 2/10^30: declined, not guessed.
	if got, err := SolveEquationString("acos(x) = i/10^30", "x"); !errors.Is(err, ErrSolveDeclined) {
		t.Errorf("acos(x) = i/10^30: %+v, %v", got, err)
	}
}

// x^(1/q) = r and x^(1/q) = r/10^30 have the same number of solutions, for r in every direction.
func TestSolveRootsAtEveryScale(t *testing.T) {
	for _, q := range []string{"1/2", "1/3", "1/4", "-1/2", "-1/3"} {
		for _, r := range []string{"1", "-1", "i", "-i", "1+i", "1-i", "-1+i", "-1-i", "1+2*i", "1-3*i", "5+i", "-7+i"} {
			plain := solutionCount(t, "x^("+q+") = "+r)
			small := solutionCount(t, "x^("+q+") = ("+r+")/10^30")
			if plain != small {
				t.Errorf("x^(%s) = %s has %d solutions, and at 1/10^30 of it %d", q, r, plain, small)
			}
		}
	}
}

// Small constants in systems: the choice between two signs of a sine, a divisor, and two values
// of one unknown.
func TestSolveSystemSmallConstants(t *testing.T) {
	for _, tc := range []struct {
		equations string
		want      int
	}{
		{"sin(x) = 1/10^30; cos(x) = -sqrt(1 - 1/10^60); y = 0", 1},
		{"sin(x) = -1/10^30; cos(x) = sqrt(1 - 1/10^60); y = 0", 1},
		{"sin(x) = 1/10^30; cos(x) = 1; y = 0", 0},
		{"exp(x) = 1 + 1/10^30; x = 0; y = 0", 0},
		{"sqrt(x) = 1/10^30; sqrt(x)*y = 1", 1},
		{"sqrt(x) = -1/10^30; x*y = 1", 0},
		{"exp(x) = 1/10^30; y*exp(x) = 1", 1},
	} {
		got, err := SolveSystemStrings(strings.Split(tc.equations, "; "), []string{"x", "y"})
		if err != nil {
			t.Errorf("%s: %v", tc.equations, err)
		} else if len(got.Solutions) != tc.want {
			t.Errorf("%s: %v, want %d", tc.equations, got.Solutions, tc.want)
		}
	}
}

// The multiples inside exp, sin, cos and tan may be of any size. 2^64 is 0 in an int64, and 2^63
// is negative there.
func TestSolveSystemHugeMultiples(t *testing.T) {
	const two63, two64 = "9223372036854775808", "18446744073709551616"
	for _, tc := range []struct {
		equation, want string
	}{
		{"exp(" + two64 + "*x) = 2", "(1/9223372036854775808*i*n*pi + 1/18446744073709551616*log(2), 1)"},
		{"exp(-" + two63 + "*x) = 1", "(1/4611686018427387904*i*n*pi, 1)"},
		{"tan(-" + two64 + "*x) = 1", "(1/18446744073709551616*n*pi - 1/73786976294838206464*pi, 1)"},
		{"sin(-" + two63 + "*x) = 1", "(1/4611686018427387904*n*pi - 1/18446744073709551616*pi, 1)"},
	} {
		got, err := SolveSystemStrings([]string{tc.equation, "y = 1"}, []string{"x", "y"})
		if err != nil {
			t.Errorf("%s: %v", tc.equation, err)
		} else if text := exTestWideText(got); text != tc.want {
			t.Errorf("%s: %s, want %s", tc.equation, text, tc.want)
		}
	}
	for equation, want := range map[string]int{
		"exp(" + two64 + "*x) + exp(2*" + two64 + "*x) = 6": 2,
		"sin(" + two64 + "*x) = cos(" + two64 + "*x)":       2,
	} {
		if got, err := SolveSystemStrings([]string{equation, "y = 1"}, []string{"x", "y"}); err != nil || len(got.Solutions) != want {
			t.Errorf("%s: %+v, %v, want %d solutions", equation, got, err, want)
		}
	}
	for _, equation := range []string{"x^(" + two64 + "/3) = 2", "exp(x) + exp(" + two63 + "*x) = 1", "sin(" + two64 + "*x) = cos(x)"} {
		if got, err := SolveSystemStrings([]string{equation, "y = 1"}, []string{"x", "y"}); err == nil {
			t.Errorf("%s: %+v, want it declined", equation, got)
		}
	}
}
