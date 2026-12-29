package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"
	"testing"
)

// A factor in front of an equation does not change its solutions. The solver compared values with fixed bounds, so
// that 10^20*(sqrt(x^5+x+1)+sqrt(x^5+x+2)-3) = 0 had no solution, and 10^(-30)*(sqrt(x)+x+3) = 0 had two.

var solveScales = []string{"10^(-400)", "10^(-30)", "10^(-12)", "10^12", "10^20", "10^90", "10^400"}

// The reported equation: with u = x^5+x+1, sqrt(u)+sqrt(u+1) = 3 holds for u = 16/9 alone, so x is a root of
// 9*x^5+9*x-7. One of them is real, and none has an expression in radicals: they are written RootOf(P, k).
func TestSolveScaledSquareRootsWithoutClosedForm(t *testing.T) {
	const f = "sqrt(x^5+x+1)+sqrt(x^5+x+2)-3"
	equations := []string{f, "10^20*sqrt(x^5+x+1)+10^20*sqrt(x^5+x+2)-3*10^20", "10^20*sqrt(x^5+x+1) = 3*10^20-10^20*sqrt(x^5+x+2)"}
	for _, c := range solveScales {
		equations = append(equations, c+"*("+f+")", "("+f+")/"+c)
	}
	for _, equation := range equations {
		res, err := SolveEquationString(equation, "x")
		if err != nil || len(res.Solutions) != 5 || strings.ReplaceAll(res.Solutions[0], " ", "") != "RootOf(9*x^5+9*x-7,0)" {
			t.Errorf("%s: %+v (%v), want the five roots of 9*x^5+9*x-7", equation, res, err)
		}
	}
}

func TestSolveIsTheSameAtEveryScale(t *testing.T) {
	for _, c := range []struct {
		f         string
		solutions []string // nil: declined
	}{
		// No root of the eliminated polynomial is a solution, and its roots have no closed form.
		{"sqrt(x^5+x+1)+sqrt(x^5+x+2)+3", []string{}},
		{"sqrt(x^5+x+1)-sqrt(x^5+x+2)-3", []string{}},
		{"sqrt(x^5+x+1)-sqrt(x^5+x+2)+1/3", rootNumberTexts("9*x^5+9*x-7", 5)}, // x^5+x+1 = 16/9 again
		{"sqrt(x^7-x+3)+sqrt(x^7-x+8)-5", rootNumberTexts("x^7-x-1", 7)},       // x^7-x+3 = 4
		{"sqrt(x^7-x+3)+sqrt(x^7-x+8)+5", []string{}},
		{"sqrt(x^5-x+1)+sqrt(x^5-x+2)+sqrt(x^5-x+5)+1", []string{}},
		// Candidates with a closed form.
		{"sqrt(x+1)+sqrt(x+6)-5", []string{"3"}},
		{"sqrt(x+1)+sqrt(x+6)+5", []string{}},
		{"sqrt(x^2+x+1)+sqrt(x^2+x+2)-3", []string{"(-1 + sqrt(37/9))/2", "(-1 - sqrt(37/9))/2"}},
		{"sqrt(x)+x+3", []string{}}, // sqrt(x) = (-1±sqrt(-11))/2 has a negative real part
		{"sqrt(x)+x-3", []string{"(7 - sqrt(13))/2"}},
		{"sqrt(x+1)*sqrt(x-1)-2*i", []string{"sqrt(-3)"}},
		{"log(x)+log(x+1)-1", []string{"(-1 + sqrt(4*exp(1) + 1))/(2)"}},
		{"log(x)+log(x-1)-log(2-x)", []string{"sqrt(2)"}}, // -sqrt(2) leaves 2*pi*i
		{"tan(sqrt(x))-1", nil},
		// A divisor that vanishes at the candidates.
		{"(9*x^2+9*x-7)/(sqrt(x^2+x+1)-4/3)", []string{}},
		// With symbols.
		{"sqrt(x+a)-sqrt(2*x+b)", []string{"a - b"}},
		{"sqrt(x+a)+sqrt(x+b)", []string{}},
		{"sqrt(a)*x", []string{"0"}},
		{"sqrt(a^2)*x-b*x", []string{"0"}},
		{"sqrt(a^2)*x-a*x", nil}, // every x for a >= 0
	} {
		for _, scale := range append([]string{"1"}, solveScales...) {
			equation := scale + "*(" + c.f + ")"
			res, err := SolveEquationString(equation, "x")
			switch {
			case c.solutions == nil:
				if !errors.Is(err, ErrSolveDeclined) {
					t.Errorf("%s: %+v (%v), want a decline", equation, res, err)
				}
			case err != nil:
				t.Errorf("%s: %v, want %q", equation, err, c.solutions)
			case !slices.Equal(res.Solutions, c.solutions):
				t.Errorf("%s: %q, want %q", equation, res.Solutions, c.solutions)
			}
		}
	}
}

func TestSolveSystemIsTheSameAtEveryScale(t *testing.T) {
	for f, want := range map[string]int{
		"log(x)+log(x+1)-1": 1, "log(x)+log(x-1)-log(2-x)": 1, "sqrt(x)+x-3": 1, "sqrt(x)+x+3": 0,
	} {
		for _, scale := range append([]string{"1"}, solveScales...) {
			equation := scale + "*(" + f + ") = 0"
			res, err := SolveSystemStrings([]string{equation, "y = 1"}, []string{"x", "y"})
			if err != nil {
				t.Errorf("%s, y = 1: %v", equation, err)
			} else if len(res.Solutions) != want {
				t.Errorf("%s, y = 1: %v, want %d solutions", equation, res.Solutions, want)
			}
		}
	}
}

func TestSolveAgainstZero(t *testing.T) {
	for text, want := range map[string]zeroVerdict{
		"0":             zeroHolds,
		"sqrt(2)^2 - 2": zeroHolds,
		"10^90*(sqrt(5+2*sqrt(6)) - sqrt(2) - sqrt(3))":  zeroHolds,
		"sqrt(sqrt(5+2*sqrt(6)) - sqrt(2) - sqrt(3))":    zeroHolds, // a root of 0 shrinks more slowly
		"sqrt(5+2*sqrt(6)) - sqrt(2) - sqrt(3) + 10^-90": zeroFails,
		"10^(-400)*(sqrt(2) - 1)":                        zeroFails,
		"10^400*(sqrt(2) - 1)":                           zeroFails,
		"exp(-1000)":                                     zeroFails,
		"10^40 + sqrt(2) - 10^40 - 1":                    zeroFails, // large terms that cancel
		"sin(10^30)":                                     zeroFails,
		"log(-1) - i*pi":                                 zeroHolds,
		"log(-1) + i*pi":                                 zeroFails,
	} {
		v, ok := constantAnswerValue(text, nil)
		if !ok {
			t.Errorf("%s has no value", text)
			continue
		}
		if got := solveAgainstZero(text, nil, v); got != want {
			t.Errorf("%s: verdict %d, want %d", text, got, want)
		}
	}
}

func TestNoRootVanishes(t *testing.T) {
	quintic := []*big.Rat{big.NewRat(-7, 1), big.NewRat(9, 1), new(big.Rat), new(big.Rat), new(big.Rat), big.NewRat(9, 1)}
	for f, want := range map[string]bool{
		"sqrt(x^5+x+1)+sqrt(x^5+x+2)-3":             false,
		"10^400*(sqrt(x^5+x+1)+sqrt(x^5+x+2)-3)":    false,
		"sqrt(x^5+x+1)+sqrt(x^5+x+2)-3+10^(-60)":    true,
		"10^(-400)*(sqrt(x^5+x+1)+sqrt(x^5+x+2)+3)": true,
		"x^5+x-7/9":                false,
		"(x-1)*(x^5+x-7/9)":        false,
		"x-6561524863100763/10^16": true, // the real root to 16 digits
		"sqrt(-x^5-x+7/9-1)-sqrt(-1)+sqrt(x^5+x+2/9)-1": false, // on the cut, or 0: not decided
	} {
		e, err := parseStandaloneExpr(f)
		if err != nil {
			t.Fatal(err)
		}
		if got := noRootVanishes(quintic, e, "x"); got != want {
			t.Errorf("%s: %v, want %v", f, got, want)
		}
	}
}

func rootNumberTexts(polynomial string, degree int) []string {
	out := make([]string, degree)
	for k := range out {
		out[k] = fmt.Sprintf("RootOf(%s, %d)", polynomial, k)
	}
	return out
}
