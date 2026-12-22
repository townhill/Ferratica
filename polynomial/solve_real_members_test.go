package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"reflect"
	"strings"
	"testing"
)

// Ferratica-dwbd8: the condition beside a family holds for exactly its real members.
func TestSolveStatesWhichMembersAreReal(t *testing.T) {
	for equation, want := range map[string][]string{
		"tan(x^2) = 1":         {"n >= 0"},
		"tan(x^2) = -1":        {"n >= 1"},
		"tan(-x^2) = 1":        {"n <= -1"},
		"tan(1-x^2) = 1":       {"n <= 0"},
		"tan(x^2+2*x+5) = 1":   {"n >= 2"},
		"tan(x^2-20) = 1":      {"n >= -6"},
		"tan(sqrt(2)*x^2) = 1": {"n >= 0"},
		"tan(x^2) = 0":         {"n >= 0"},
		"sin(x^2) = 0":         {"n >= 0"},
		"cos(x^2) = 0":         {"n >= 0", "n >= 1"},
		"tan(1/x^2) = 1":       {"n >= 0"},
		"tan(x+1/x) = 1":       {"n != 0"},
		"tan(1/(x^2+1)) = 1":   {"n = 0"},
		// Every member is real, or none is.
		"tan(x) = 1":     {""},
		"tan(1/x) = 1":   {""},
		"exp(x) = 1":     {""},
		"exp(x^2) = 2":   {""},
		"sin(x^2) = 2":   {""},
		"x^2 + 1 = 0":    {""},
		"sin(x)/x = 0":   {"n != 0", ""},
		"tan(x^2) = a":   {"4*n*pi+4*arctan(a) >= 0"},
		"tan(x^2+a) = 1": {"4*n*pi-4*a+pi >= 0"},
	} {
		res, err := SolveEquationString(equation, "x")
		if err != nil {
			t.Errorf("%s: %v", equation, err)
			continue
		}
		allowed := map[string]bool{}
		for _, w := range want {
			allowed[w] = true
		}
		for j, condition := range res.Conditions {
			if !allowed[condition] {
				t.Errorf("%s: %s has the condition %q, want one of %q", equation, res.Solutions[j], condition, want)
			}
			if condition == "" || strings.Contains(equation, "a)") || strings.Contains(equation, "= a") {
				continue
			}
			for n := int64(-12); n <= 12; n++ {
				v, ok := systemValue(res.Solutions[j], map[string]complex128{"n": complex(float64(n), 0)})
				isReal := ok && math.Abs(imag(v)) < 1e-12*(1+cmplx.Abs(v))
				if admitted := conditionAdmits(t, condition, n); equation != "sin(x)/x = 0" && admitted != isReal {
					t.Errorf("%s: %s (%s) at n = %d: real is %t", equation, res.Solutions[j], condition, n, isReal)
				}
			}
		}
	}
}

func conditionAdmits(t *testing.T, condition string, n int64) bool {
	t.Helper()
	for _, part := range strings.Split(condition, " and ") {
		fields := strings.Fields(part)
		bound, ok := new(big.Int).SetString(fields[2], 10)
		if !ok {
			t.Fatalf("condition %q", condition)
		}
		c := big.NewInt(n).Cmp(bound)
		if holds := map[string]bool{">=": c >= 0, "<=": c <= 0, "!=": c != 0, "=": c == 0}[fields[1]]; !holds {
			return false
		}
	}
	return true
}

func TestSolveDeclinesAnIdentityForOneSignOfAParameter(t *testing.T) {
	for _, equation := range []string{"sqrt(a^2)*x = a*x", "sqrt(a^2)*x = -a*x", "abs(a)*x = a*x", "sgn(a)*x = x", "sqrt(a*b)*x = sqrt(a)*sqrt(b)*x"} {
		if res, err := SolveEquationString(equation, "x"); err == nil {
			t.Errorf("%s: got %v, want a decline", equation, res.Solutions)
		}
	}
	for equation, want := range map[string]string{"a*x = b*x": "0", "sqrt(a^2)*x = b*x": "0", "a*x = 0": "0", "sqrt(a)*x = 0": "0"} {
		if res, err := SolveEquationString(equation, "x"); err != nil || len(res.Solutions) != 1 || res.Solutions[0] != want {
			t.Errorf("%s: got %+v, %v, want [%s]", equation, res, err, want)
		}
	}
}

func TestSolveFamilyTidy(t *testing.T) {
	ints := func(ns ...int64) (out []*big.Int) {
		for _, n := range ns {
			out = append(out, big.NewInt(n))
		}
		return out
	}
	for _, c := range []struct {
		f     solveFamily
		want  string
		first int64
	}{
		{solveFamily{members: integerRange{lo: big.NewInt(0)}, excluded: ints(1, 0, -3, 5)}, "n >= 2 and n != 5", 2},
		{solveFamily{members: integerRange{hi: big.NewInt(0)}, excluded: ints(0, 4, -2)}, "n <= -1 and n != -2", -1},
		{solveFamily{members: integerRange{lo: big.NewInt(-6)}}, "n >= -6", 0},
		{solveFamily{excluded: ints(0, 1)}, "n != 0 and n != 1", -1},
		{solveFamily{}, "", 0},
	} {
		f := c.f.tidy()
		if got := f.condition("n"); got != c.want || f.firstMember() != c.first {
			t.Errorf("got %q and first member %d, want %q and %d", got, f.firstMember(), c.want, c.first)
		}
	}
}

// The parameter's conditions reach a system, whose numeric check samples admitted members only.
func TestSolveSystemKeepsTheRealMembers(t *testing.T) {
	for _, c := range []struct {
		equations []string
		want      [][]string
	}{
		{[]string{"tan(x^2) = 1", "y = x + 1"}, [][]string{{"n >= 0"}, {"n >= 0"}}},
		{[]string{"tan(x^2+2*x+40) = 1", "y = x + 1"}, [][]string{{"n >= 13"}, {"n >= 13"}}},
		// A root that the system puts around the family.
		{[]string{"tan(x) = 1", "y^2 = x"}, [][]string{{"n >= 0"}, {"n >= 0"}}},
		{[]string{"cos(x) = 1", "y^2 = x - 100"}, [][]string{{"n >= 16"}, {"n >= 16"}}},
		{[]string{"sin(x) = 1", "y^2 = -x"}, [][]string{{"n <= -1"}, {"n <= -1"}}},
		// Real for every n, and for none.
		{[]string{"cos(x) = 1", "y^2 = x^2 + 1"}, nil},
		{[]string{"cos(x) = 1", "y^2 = -x^2 - 1"}, nil},
		{[]string{"exp(x) = 1", "y^2 = x"}, nil},
	} {
		res, err := SolveSystemStrings(c.equations, []string{"x", "y"})
		if err != nil || !reflect.DeepEqual(res.SolutionConditions, c.want) {
			t.Errorf("%v: got %+v, %v, want the conditions %v", c.equations, res, err, c.want)
		}
	}
}

// A family written with i is a complex solution set and keeps all its members.
func TestSolveKeepsFamiliesWrittenWithImaginaryUnit(t *testing.T) {
	for _, equation := range []string{"tan((x+i)^2)=1", "tan((x-2*i)^2)=1", "sin((x+i)^2)=0", "tan((x+1+i)^2)=1"} {
		res, err := SolveEquationString(equation, "x")
		if err != nil || len(res.Solutions) == 0 {
			t.Errorf("%s: %+v, %v", equation, res, err)
			continue
		}
		for _, c := range res.Conditions {
			if strings.Contains(c, ">=") || strings.Contains(c, "<=") {
				t.Errorf("%s: a complex family has the condition %q", equation, c)
			}
		}
	}
}

// The check of a system's solutions reaches members far from 0.
func TestSolveSystemWithDistantRealMembers(t *testing.T) {
	for _, c := range []struct {
		equations []string
		bound     string
	}{
		{[]string{"tan(x^2+10000)=1", "y=x+1"}, "n >= 3183"},
		{[]string{"tan(10000-x^2)=1", "y=x+1"}, "n >= -3182"},
		{[]string{"tan(x^2)=1", "y=x+1"}, "n >= 0"},
		{[]string{"tan(y+10000)=1", "x^2=y"}, "n >= 3183"},
	} {
		res, err := SolveSystemStrings(c.equations, []string{"x", "y"})
		if err != nil {
			t.Errorf("%v: %v", c.equations, err)
			continue
		}
		if text := fmt.Sprintf("%+v", *res); !strings.Contains(text, c.bound) {
			t.Errorf("%v: %s has no %q", c.equations, text, c.bound)
		}
	}
}

func TestAnswerEvaluatorIsPreciseAtLargeAngles(t *testing.T) {
	for _, n := range []float64{3183, -3184, 1e6, 1e10} {
		v, ok := systemValue("tan(n*pi + pi/4) - 1", map[string]complex128{"n": complex(n, 0)})
		if !ok || cmplx.Abs(v) > 1e-40 {
			t.Errorf("tan(n*pi+pi/4) - 1 at n = %v: %v, %v", n, v, ok)
		}
	}
}
