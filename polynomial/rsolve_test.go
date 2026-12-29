package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"
)

func solveRecurrence(t *testing.T, equation string, ics ...string) (*RecurrenceSolution, error) {
	t.Helper()
	var conditions []RecurrenceCondition
	for _, text := range ics {
		c, err := ParseRecurrenceCondition(text, "a")
		if err != nil {
			t.Fatal(err)
		}
		conditions = append(conditions, c)
	}
	return RSolveString(equation, "a", "n", conditions)
}

func TestRSolveWithInitialValues(t *testing.T) {
	for _, tc := range []struct {
		equation string
		ics      []string
		want     string
		exact    bool // the text is want, apart from spaces
	}{
		{"a(n+1)=2*a(n)+1", []string{"a(0)=0"}, "2^n-1", true},
		{"a(n+2)=a(n+1)+a(n)", []string{"a(0)=0", "a(1)=1"}, "(((1+sqrt(5))/2)^n-((1-sqrt(5))/2)^n)/sqrt(5)", true},
		{"a(n+1)=(n+1)*a(n)", []string{"a(0)=1"}, "factorial(n)", true},
		{"a(n+1)=a(n)+1/(n+1)", []string{"a(0)=0"}, "digamma(n+1)+EulerGamma", false},
		// the same family, with other shapes
		{"a(n)=a(n-1)+a(n-2)", []string{"a(0)=2", "a(1)=1"}, "((1+sqrt(5))/2)^n+((1-sqrt(5))/2)^n", false},
		{"a(n+2)-4*a(n+1)+4*a(n)=0", []string{"a(0)=1", "a(1)=6"}, "2^n*(1+2*n)", false},
		{"a(n+1)=3*a(n)+n^2", []string{"a(0)=1"}, "", false},
		{"a(n+1)=2*a(n)+2^n", []string{"a(0)=1"}, "2^n+n*2^(n-1)", false},
		{"a(n+2)=-a(n)", []string{"a(0)=1", "a(1)=0"}, "", false},
		{"a(n+2)=2*a(n+1)-2*a(n)", []string{"a(0)=1", "a(1)=3"}, "", false},
		{"a(n+1)=(2*n+1)/(n+1)*a(n)", []string{"a(0)=1"}, "", false},
		{"a(n+1)=(n+1)*a(n)+factorial(n+1)", []string{"a(0)=0"}, "n*factorial(n)", false},
		{"a(n+2)=(n+2)*a(n+1)+(n+2)*(n+1)*a(n)-(n+2)*(n+1)*a(n)", []string{"a(0)=1", "a(1)=1"}, "factorial(n)", false},
		{"a(n+5)=a(n+1)+a(n)", []string{"a(0)=1", "a(1)=0", "a(2)=0", "a(3)=0", "a(4)=2"}, "", false},
		{"a(n+1)=2*a(n)", []string{"a(3)=8", "a(5)=32"}, "2^n", false},
	} {
		got, err := solveRecurrence(t, tc.equation, tc.ics...)
		if err != nil {
			t.Errorf("rsolve %s: %v", tc.equation, err)
			continue
		}
		if tc.exact && withoutSpaces(got.Solution) != withoutSpaces(tc.want) {
			t.Errorf("rsolve %s = %s, want %s", tc.equation, got.Solution, tc.want)
		}
		if len(got.Constants) != 0 {
			t.Errorf("rsolve %s has the constants %q", tc.equation, got.Constants)
		}
		for _, ic := range tc.ics {
			index, value, _ := strings.Cut(strings.TrimPrefix(ic, "a("), ")=")
			if !equalAt(t, got.Solution, value, map[string]string{"n": index}) {
				t.Errorf("rsolve %s = %s does not fit %s", tc.equation, got.Solution, ic)
			}
		}
		checkInRecurrence(t, tc.equation, got.Solution)
		for n := 3; tc.want != "" && n < 9; n++ {
			if !equalAt(t, got.Solution, tc.want, map[string]string{"n": fmt.Sprint(n)}) {
				t.Errorf("rsolve %s = %s is not %s at %d", tc.equation, got.Solution, tc.want, n)
			}
		}
	}
}

// checkInRecurrence puts a solution, with numbers for its constants, into the equation.
func checkInRecurrence(t *testing.T, equation, solution string) {
	t.Helper()
	for i := 1; i <= 5; i++ {
		solution = strings.ReplaceAll(solution, fmt.Sprintf("C%d", i), fmt.Sprintf("(%d/3)", 2*i+5))
	}
	left, right, _ := strings.Cut(equation, "=")
	for n := 3; n < 10; n++ {
		put := func(side string) string {
			for shift := -2; shift <= 5; shift++ {
				call := fmt.Sprintf("a(n%+d)", shift)
				if shift == 0 {
					call = "a(n)"
				}
				value, err := SubsExprString(solution, map[string]string{"n": fmt.Sprint(n + shift)})
				if err != nil {
					t.Fatal(err)
				}
				side = strings.ReplaceAll(side, call, "("+value+")")
			}
			return side
		}
		if !equalAt(t, put(left), put(right), map[string]string{"n": fmt.Sprint(n)}) {
			t.Errorf("%s does not solve %s at n = %d", solution, equation, n)
			return
		}
	}
}

func TestRSolveGeneralSolution(t *testing.T) {
	for _, tc := range []struct {
		equation, want string
		constants      int
	}{
		{"a(n+2)=4*a(n+1)-4*a(n)", "2^n*(C1+C2*n)", 2},
		{"a(n+1)=2*a(n)+1", "C1*2^n-1", 1},
		{"a(n+2)=a(n+1)+a(n)", "", 2},
		{"a(n+1)=(n+1)*a(n)", "C1*factorial(n)", 1},
		{"a(n+3)=a(n)", "", 3},
		{"a(n+1)=c*a(n)", "C1*c^n", 1},
	} {
		got, err := solveRecurrence(t, tc.equation)
		if err != nil {
			t.Errorf("rsolve %s: %v", tc.equation, err)
			continue
		}
		if len(got.Constants) != tc.constants {
			t.Errorf("rsolve %s has the constants %q", tc.equation, got.Constants)
		}
		if tc.want != "" && withoutSpaces(got.Solution) != tc.want {
			t.Errorf("rsolve %s = %s, want %s", tc.equation, got.Solution, tc.want)
		}
		if !strings.Contains(tc.equation, "c*") {
			checkInRecurrence(t, tc.equation, got.Solution)
		}
	}
}

func TestRSolveDeclines(t *testing.T) {
	for _, tc := range []struct {
		equation string
		ics      []string
	}{
		{"a(n+1)=a(n)^2", nil},
		{"a(n+1)=a(2*n)", nil},
		{"a(n+2)=a(n+1)+a(n)", []string{"a(0)=1"}},
		{"a(n+1)=2*a(n)", []string{"a(0)=1", "a(1)=3"}},
		{"(n-2)*a(n+1)=a(n)", []string{"a(0)=1"}}, // the equation leaves a(3) open
		{"(n+2)^2*a(n+2)=(7*n^2+21*n+16)*a(n+1)+8*(n+1)^2*a(n)", []string{"a(0)=1", "a(1)=2"}},
		{"a(n+1)=sin(n)*a(n)", nil},
	} {
		if got, err := solveRecurrence(t, tc.equation, tc.ics...); err == nil {
			t.Errorf("rsolve %s = %s", tc.equation, got.Solution)
		} else if errors.As(err, new(*RecurrenceInputError)) {
			t.Errorf("rsolve %s is an input error: %v", tc.equation, err)
		}
	}
	for _, equation := range []string{"b(n+1)=b(n)", "a(n+1)=(", "a+1=a(n)", "a(n,1)=2"} {
		if _, err := solveRecurrence(t, equation); !errors.As(err, new(*RecurrenceInputError)) {
			t.Errorf("rsolve %s: %v", equation, err)
		}
	}
	for _, condition := range []string{"a(0", "b(0)=1", "a(1/2)=1", "a(n)=1", "a(0)="} {
		if c, err := ParseRecurrenceCondition(condition, "a"); err == nil {
			t.Errorf("the condition %q is read as %v", condition, c)
		}
	}
}

// Fibonacci numbers from the closed form, exactly.
func TestRSolveFibonacciExact(t *testing.T) {
	got, err := solveRecurrence(t, "a(n+2)=a(n+1)+a(n)", "a(0)=0", "a(1)=1")
	if err != nil {
		t.Fatal(err)
	}
	a, b := big.NewInt(0), big.NewInt(1)
	for n := 0; n <= 12; n++ {
		at, err := SubsExprString(got.Solution, map[string]string{"n": fmt.Sprint(n)})
		if err != nil {
			t.Fatal(err)
		}
		if equal, err := systemConstantsEqual(at, a.String()); err != nil || !equal {
			t.Errorf("a(%d) is not %s: %v", n, a, err)
		}
		a, b = b, new(big.Int).Add(a, b)
	}
}
