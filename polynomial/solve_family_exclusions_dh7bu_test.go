package polynomial

import (
	"errors"
	"math/big"
	"sort"
	"strings"
	"testing"
)

// solveShown prints a result as the command line does: each solution with its condition.
func solveShown(res *SolveResult) string {
	shown := make([]string, len(res.Solutions))
	for j, sol := range res.Solutions {
		shown[j] = sol
		if res.Conditions[j] != "" {
			shown[j] += " (" + res.Conditions[j] + ")"
		}
	}
	sort.Strings(shown)
	return strings.Join(shown, "; ")
}

func solveWant(parts ...string) string {
	sort.Strings(parts)
	return strings.Join(parts, "; ")
}

// Ferratica-dh7bu: cot(u) = 0 where cos(u) = 0. As 1/tan(u) it had no zeros.
func TestSolveCotangentZeros(t *testing.T) {
	cases := []struct {
		equation string
		want     string
	}{
		{"cot(x) = 0", solveWant("n*pi + 1/2*pi")},
		{"cot(2*x) = 0", solveWant("1/2*n*pi + 1/4*pi")},
		{"cot(3*x) = 0", solveWant("1/3*n*pi + 1/6*pi")},
		{"cot(x)^2 = 0", solveWant("n*pi + 1/2*pi")},
		{"cot(x) - 1 = -1", solveWant("n*pi + 1/2*pi")},
		{"cot(x)*sin(x) = 0", solveWant("2*n*pi - 1/2*pi", "2*n*pi + 1/2*pi")},
		{"cot(x)^2 - cot(x) = 0", solveWant("n*pi + 1/2*pi", "n*pi + 1/4*pi")},
		{"cot(x - 1) = 0", solveWant("n*pi + 1/2*pi + 1")},
		// The other values of cot, and its two omitted values.
		{"cot(x) = 1", solveWant("n*pi + 1/4*pi")},
		{"cot(x) = -1", solveWant("n*pi - 1/4*pi")},
		{"cot(x) = sqrt(3)", solveWant("n*pi + arctan(1/sqrt(3))")},
		{"cot(x) = -2", solveWant("n*pi + arctan(-1/2)")},
		{"cot(x) = i", ""},
		{"cot(x) = -i", ""},
		{"cot(x)^2 = -1", ""},
		{"1/cot(x) = 0", ""},
		{"cos(x)/sin(x) = 0", solveWant("2*n*pi + 1/2*pi", "2*n*pi - 1/2*pi")},
		// tan and cot together: undefined where either is.
		{"tan(x) + cot(x) = 2", solveWant("n*pi + 1/4*pi")},
		{"cot(x) = tan(x)", solveWant("n*pi - 1/4*pi", "n*pi + 1/4*pi")},
		{"cot(x)*tan(x) = 0", ""},
		// The sibling inverse relations at their boundary values.
		{"tan(x) = 0", solveWant("n*pi")},
		{"sec(x) = 1", solveWant("2*n*pi")},
		{"sec(x) = -1", solveWant("2*n*pi + pi")},
		{"csc(x) = 1", solveWant("2*n*pi + 1/2*pi")},
		{"csc(x) = -1", solveWant("2*n*pi - 1/2*pi")},
		{"sec(x) = 0", ""},
		{"csc(x) = 0", ""},
		{"coth(x) = 1", ""},
		{"sech(x) = 1", solveWant("2*i*n*pi")},
		{"sech(x) = 0", ""},
		{"csch(x) = 0", ""},
	}
	for _, tc := range cases {
		res, err := SolveEquationString(tc.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.equation, err)
			continue
		}
		if got := solveShown(res); got != tc.want {
			t.Errorf("%s: got %q, want %q", tc.equation, got, tc.want)
		}
	}
}

// Ferratica-dh7bu: a member of a family at which the equation is undefined is excluded
// by name; the rest of the family stays.
func TestSolveFamilyExcludesUndefinedMembers(t *testing.T) {
	cases := []struct {
		equation string
		want     string
	}{
		{"sin(x)/x = 0", solveWant("2*n*pi (n != 0)", "2*n*pi + pi")},
		{"sin(x)^2/x = 0", solveWant("2*n*pi (n != 0)", "2*n*pi + pi")},
		{"sin(x)/x^3 = 0", solveWant("2*n*pi (n != 0)", "2*n*pi + pi")},
		{"tan(x)/x = 0", solveWant("n*pi (n != 0)")},
		{"(1 - cos(x))/x = 0", solveWant("2*n*pi (n != 0)")},
		{"(exp(x) - 1)/x = 0", solveWant("2*i*n*pi (n != 0)")},
		{"sin(x)/(x - pi) = 0", solveWant("2*n*pi", "2*n*pi + pi (n != 0)")},
		{"cos(x)/(x - pi/2) = 0", solveWant("2*n*pi + 1/2*pi (n != 0)", "2*n*pi - 1/2*pi")},
		// The excluded member is not one of the sampled n = 0, 1, -2.
		{"sin(x)/(x - 5*pi) = 0", solveWant("2*n*pi", "2*n*pi + pi (n != 2)")},
		{"tan(x)/(x - 3*pi) = 0", solveWant("n*pi (n != 3)")},
		{"(exp(x) - 1)/(x - 2*pi*i) = 0", solveWant("2*i*n*pi (n != 1)")},
		{"(exp(x) - 2)/(x - log(2)) = 0", solveWant("2*i*n*pi + log(2) (n != 0)")},
		// Several excluded members, from products and from factors of higher degree.
		{"sin(x)/(x*(x - pi)) = 0", solveWant("2*n*pi (n != 0)", "2*n*pi + pi (n != 0)")},
		{"sin(x)/(x^2 - pi^2) = 0", solveWant("2*n*pi", "2*n*pi + pi (n != -1 and n != 0)")},
		{"sin(x)/(x^2 - 4*pi^2)^2 = 0", solveWant("2*n*pi (n != -1 and n != 1)", "2*n*pi + pi")},
		{"(exp(x) - 1)/(x^2 + 4*pi^2) = 0", solveWant("2*i*n*pi (n != -1 and n != 1)")},
		{"cos(x)/(x^2 - pi^2/4) = 0", solveWant("2*n*pi + 1/2*pi (n != 0)", "2*n*pi - 1/2*pi (n != 0)")},
		// No member is excluded: pi is transcendental, and 1 is not a multiple of it.
		{"sin(x)/(x - 1) = 0", solveWant("2*n*pi", "2*n*pi + pi")},
		{"sin(x)/(x^2 + 1) = 0", solveWant("2*n*pi", "2*n*pi + pi")},
		// A residue class is excluded: the family is split into the other classes.
		{"sin(x)/sin(x/3) = 0", solveWant("6*n*pi + 2*pi", "6*n*pi + 4*pi", "6*n*pi + pi", "6*n*pi + 5*pi")},
		{"sin(2*x)/sin(x) = 0", solveWant("n*pi + 1/2*pi")},
		// Every member is excluded: a removable singularity is still not a solution.
		{"sin(x)^2/sin(x) = 0", ""},
		{"sin(x)/sin(2*x) = 0", ""},
		{"sin(x)/tan(x) = 0", ""},
		{"x/sin(x) = 0", ""},
		{"cot(x)/(x - pi/2) = 0", solveWant("n*pi + 1/2*pi (n != 0)")},
	}
	for _, tc := range cases {
		res, err := SolveEquationString(tc.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.equation, err)
			continue
		}
		if len(res.Conditions) != len(res.Solutions) {
			t.Errorf("%s: %d conditions for %d solutions", tc.equation, len(res.Conditions), len(res.Solutions))
			continue
		}
		if got := solveShown(res); got != tc.want {
			t.Errorf("%s: got %q, want %q", tc.equation, got, tc.want)
		}
	}
}

// An exclusion that cannot be decided exactly declines; it never drops or keeps a whole family.
func TestSolveFamilyUndecidedExclusionDeclines(t *testing.T) {
	for _, equation := range []string{
		"sin(x^2)/x = 0",        // the family sqrt(2*pi*n) is not linear in n
		"sin(pi*x)/(x - 3) = 0", // the family prints with pi/pi, which is not reduced
	} {
		if res, err := SolveEquationString(equation, "x"); !errors.Is(err, ErrSolveDeclined) {
			t.Errorf("%s: got %v, %v; want a decline", equation, res, err)
		}
	}
}

// Controls: principal-branch equations without solutions, and ordinary equations.
func TestSolveFamilyExclusionControls(t *testing.T) {
	cases := []struct {
		equation string
		want     string
	}{
		{"arcsin(x) = 2", ""},
		{"arccos(x) = -1", ""},
		{"arctan(x) = 2", ""},
		{"log(x) = 2*pi*i", ""},
		{"sqrt(x) = -i", ""},
		{"x^(1/3) = -1", ""},
		{"(x^2 - 1)/(x - 1) = 2", ""},
		{"(x^2 - 1)/(x - 1) = 0", "-1"},
		{"x^2 - 5*x + 6 = 0", solveWant("2", "3")},
		{"cos(x) = 1/2", solveWant("2*n*pi + 1/3*pi", "2*n*pi - 1/3*pi")},
		{"sin(x) = 1/2", solveWant("2*n*pi + 1/6*pi", "2*n*pi + 5/6*pi")},
		{"exp(x) = 1", solveWant("2*i*n*pi")},
	}
	for _, tc := range cases {
		res, err := SolveEquationString(tc.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.equation, err)
			continue
		}
		if got := solveShown(res); got != tc.want {
			t.Errorf("%s: got %q, want %q", tc.equation, got, tc.want)
		}
	}
}

// The integer points of alpha + beta*n + gamma*m = 0.
func TestSolveIntegerPoints(t *testing.T) {
	r := func(a, b int64) *big.Rat { return big.NewRat(a, b) }
	row := func(a, b, c *big.Rat) [3]*big.Rat { return [3]*big.Rat{a, b, c} }
	cases := []struct {
		name string
		rows [][3]*big.Rat
		kind solveExclusionKind
		n    int64
		res  int64
		mod  int64
	}{
		{"one n, no m", [][3]*big.Rat{row(r(-6, 1), r(2, 1), r(0, 1))}, solveExcludeOne, 3, 0, 0},
		{"fractional n", [][3]*big.Rat{row(r(-5, 1), r(2, 1), r(0, 1))}, solveExcludeNone, 0, 0, 0},
		{"class", [][3]*big.Rat{row(r(1, 1), r(2, 1), r(-3, 1))}, solveExcludeClass, 0, 1, 3},
		{"negative modulus", [][3]*big.Rat{row(r(1, 1), r(2, 1), r(3, 1))}, solveExcludeClass, 0, 1, 3},
		{"no class", [][3]*big.Rat{row(r(1, 2), r(1, 1), r(-2, 1))}, solveExcludeNone, 0, 0, 0},
		{"every n", [][3]*big.Rat{row(r(0, 1), r(2, 1), r(-1, 1))}, solveExcludeAll, 0, 0, 0},
		{"point", [][3]*big.Rat{row(r(-2, 1), r(1, 1), r(0, 1)), row(r(-5, 1), r(1, 1), r(1, 1))}, solveExcludeOne, 2, 0, 0},
		{"point, m fractional", [][3]*big.Rat{row(r(-2, 1), r(1, 1), r(0, 1)), row(r(-5, 1), r(1, 1), r(2, 1))}, solveExcludeNone, 0, 0, 0},
		{"inconsistent", [][3]*big.Rat{row(r(1, 1), r(1, 1), r(1, 1)), row(r(2, 1), r(1, 1), r(1, 1))}, solveExcludeNone, 0, 0, 0},
		{"constant rows", [][3]*big.Rat{row(r(1, 1), r(0, 1), r(0, 1))}, solveExcludeNone, 0, 0, 0},
	}
	for _, tc := range cases {
		got := solveIntegerPoints(tc.rows)
		if got.kind != tc.kind {
			t.Errorf("%s: kind %d, want %d", tc.name, got.kind, tc.kind)
			continue
		}
		switch tc.kind {
		case solveExcludeOne:
			if got.n.Int64() != tc.n {
				t.Errorf("%s: n = %s, want %d", tc.name, got.n, tc.n)
			}
		case solveExcludeClass:
			if got.residue.Int64() != tc.res || got.modulus.Int64() != tc.mod {
				t.Errorf("%s: n = %s mod %s, want %d mod %d", tc.name, got.residue, got.modulus, tc.res, tc.mod)
			}
		}
	}
}

func TestSolveSampleParametersSkipExcluded(t *testing.T) {
	got := solveSampleParameters([]*big.Int{big.NewInt(0), big.NewInt(-2)})
	if len(got) != 3 || got[0] != 1 || got[1] != 2 || got[2] != -3 {
		t.Errorf("samples %v, want [1 2 -3]", got)
	}
}
