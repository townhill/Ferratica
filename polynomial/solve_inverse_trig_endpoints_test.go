package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// Ferratica-lwyy8. The solver dropped the endpoints of arcsin and arccos (branch points,
// where its numeric check has no verdict) and returned values at which the equation has no value:
// tan at a zero of cos, and arctan(±i) for tan(x) = ±i, which has no solution.
func TestSolveInverseTrigEndpointsAndOmittedValues(t *testing.T) {
	cases := []struct {
		equation string
		want     string
	}{
		{"asin(x) = pi/2", "1"},
		{"asin(x) = -pi/2", "-1"},
		{"arcsin(x) = 1/2*pi", "1"},
		{"acos(x) = 0", "1"},
		{"acos(x) = pi", "-1"},
		{"arccos(x) - pi = 0", "-1"},
		{"asin(2*x) = pi/2", "1/2"},
		{"acos(x - 3) = pi", "2"},
		// Interior values still go through the checked inversion.
		{"asin(x) = pi/6", "sin(1/6*pi)"},
		{"acos(x) = pi/3", "cos(1/3*pi)"},
		{"atan(x) = pi/4", "tan(1/4*pi)"},
		// Outside the principal range there is no solution.
		{"asin(x) = pi", ""},
		{"acos(x) = -1", ""},
		{"atan(x) = 2", ""},
		// tan has no value at an odd multiple of pi/2.
		{"atan(x) = pi/2", ""},
		{"arctan(x) = -pi/2", ""},
		{"atan(2*x) = pi/2", ""},
		{"atan(x) = 3*pi/2", ""},
		// tan omits ±i.
		{"tan(x) = i", ""},
		{"tan(x) = -i", ""},
		{"tan(2*x) = i", ""},
		{"tan(x)^2 = -1", ""},
		{"cot(x) = i", ""},
		{"tan(x)^2 + 1 = 0", ""},
	}
	for _, tc := range cases {
		res, err := SolveEquationString(tc.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.equation, err)
			continue
		}
		if got := strings.Join(res.Solutions, "; "); got != tc.want {
			t.Errorf("%s: solutions %q, want %q", tc.equation, got, tc.want)
		}
	}
	// A value other than ±i is still inverted.
	if res, err := SolveEquationString("tan(x) = 2*i", "x"); err != nil || len(res.Solutions) != 1 {
		t.Errorf("tan(x) = 2*i: %+v %v", res, err)
	}
	// A candidate at a branch point of the equation, reached through a step that needs checking,
	// has no numeric verdict: declined, never answered with an empty list.
	if res, err := SolveEquationString("asin(sqrt(x)) = pi/2", "x"); err == nil && len(res.Solutions) == 0 {
		t.Errorf("asin(sqrt(x)) = pi/2: the solution x = 1 was dropped: %+v", res)
	} else if err != nil && !errors.Is(err, ErrSolveDeclined) {
		t.Errorf("asin(sqrt(x)) = pi/2: %v", err)
	}
}

// A value that is merely close to an endpoint is not the endpoint (review of PR 492): the branch
// decisions need a proof of zero, and 1/10^26 is below every numeric tolerance.
func TestSolveInverseTrigNearEndpointsAreNotEndpoints(t *testing.T) {
	// The exact endpoint answer must not be returned, and a solution must not be dropped.
	cases := []struct {
		equation string
		wrong    string // the answer the endpoint rule would give
	}{
		{"atan(x) = pi/2 - 1/10^26", ""},
		{"atan(x) = -pi/2 + 1/10^30", ""},
		{"atan(x) = pi/2 - 1/10^60", ""},
		{"acos(x) = 1/10^26", "1"},
		{"acos(x) = pi - 1/10^26", "-1"},
		{"asin(x) = pi/2 - 1/10^26", "1"},
		{"asin(x) = -pi/2 + 1/10^40", "-1"},
	}
	for _, tc := range cases {
		res, err := SolveEquationString(tc.equation, "x")
		if err != nil {
			if !errors.Is(err, ErrSolveDeclined) {
				t.Errorf("%s: %v", tc.equation, err)
			}
			continue
		}
		if got := strings.Join(res.Solutions, "; "); got == tc.wrong {
			t.Errorf("%s: solutions %q: a value near the endpoint was treated as the endpoint", tc.equation, got)
		}
	}
	// tan(x) = r with r^2 + 1 tiny but nonzero has a solution.
	if res, err := SolveEquationString("tan(x) = i + 1/10^30", "x"); err == nil && len(res.Solutions) == 0 {
		t.Errorf("tan(x) = i + 1/10^30: the solution was dropped: %+v", res)
	} else if err != nil && !errors.Is(err, ErrSolveDeclined) {
		t.Errorf("tan(x) = i + 1/10^30: %v", err)
	}
}

func TestSolveExactZeroDecisions(t *testing.T) {
	s := &eqSolver{}
	zero := []string{"0", "pi/2 - 1/2*pi", "(i)^2 + 1", "(-i)^2 + 1", "(1/2*pi) - (pi/2)", "a - a"}
	for _, text := range zero {
		if hit, err := s.constantVanishes(text); err != nil || !hit {
			t.Errorf("constantVanishes(%s) = %v, %v; want true", text, hit, err)
		}
	}
	nonzero := []string{
		"1/10^26", "pi/2 - 1/10^40 - pi/2", "(i + 1/10^30)^2 + 1", "pi - 355/113", "a - b", "sqrt(2) - 1",
		// Small, with a kernel: an enclosure proves it.
		"sqrt(2)^2 - 2 + 1/10^40", "sqrt(1 + 1/10^40) - 1", "(sqrt(1 + 1/10^40) - 1)/10^300",
	}
	for _, text := range nonzero {
		if hit, err := s.constantVanishes(text); err != nil || hit {
			t.Errorf("constantVanishes(%s) = %v, %v; want false", text, hit, err)
		}
	}
	// 0, but not by expansion: no proof either way, with any factor in front.
	for _, text := range []string{
		"sqrt(5+2*sqrt(6)) - sqrt(2) - sqrt(3)", "10^90*(sqrt(5+2*sqrt(6)) - sqrt(2) - sqrt(3))",
		"(sqrt(5+2*sqrt(6)) - sqrt(2) - sqrt(3))/10^90",
	} {
		if hit, err := s.constantVanishes(text); hit || !errors.Is(err, ErrSolveDeclined) {
			t.Errorf("constantVanishes(%s) = %v, %v; want a decline", text, hit, err)
		}
	}
	poles := map[string]bool{
		"pi/2": true, "-pi/2": true, "3*pi/2": true, "1/2*pi": true, "-5/2*pi": true,
		"pi": false, "0": false, "2": false, "pi/3": false, "pi/2 - 1/10^26": false,
		"pi/2 + 1/10^60": false, "pi^2/2": false, "a": false, "pi/2 + i/10^30": false,
	}
	for r, want := range poles {
		if got, err := s.cosineVanishes(r); err != nil || got != want {
			t.Errorf("cosineVanishes(%s) = %v, %v; want %v", r, got, err, want)
		}
	}
}
