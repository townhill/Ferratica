package polynomial

import (
	"errors"
	"fmt"
	"math/cmplx"
	"math/rand"
	"strings"
	"testing"
)

func TestFactorWithFunctionsAndRoots(t *testing.T) {
	for _, c := range []struct{ text, want string }{
		// Roots that cancel.
		{"(2*sqrt(2)*t)^2+(2-3/2*t^2)^2", "(1/4)*(3*t^2 + 4*t + 4)*(3*t^2 - 4*t + 4)"},
		{"sqrt(4)*t^2-2", "2*(t + 1)*(t - 1)"},
		{"(sqrt(-2)*x)^2+2", "-2*(x + 1)*(x - 1)"},
		{"sqrt(8)-2*sqrt(2)", "0"},
		// Functions.
		{"-2*sin(theta)-2*sin(theta)^2+2*(1-sin(theta)^2)", "-2*(2*sin(theta) - 1)*(sin(theta) + 1)"},
		{"2*sin(x)^2+3*sin(x)+1", "(2*sin(x) + 1)*(sin(x) + 1)"},
		{"sin(x)^2-cos(x)^2", "-(cos(x) + sin(x))*(cos(x) - sin(x))"},
		{"log(x)^2-1", "(log(x) + 1)*(log(x) - 1)"},
		{"sin(x)^2+cos(x)^2-1", "(cos(x)^2 + sin(x)^2 - 1)"},
		{"f(x+x)^2-f(2*x)", "(f(2*x))*(f(2*x) - 1)"},
		// Exponentials.
		{"exp(2*x)-1", "(exp(x) + 1)*(exp(x) - 1)"},
		{"exp(2*x+2*y)-exp(2*x)", "(exp(x + y) + exp(x))*(exp(x + y) - exp(x))"},
		{"exp(x+y)-exp(x)-exp(y)+1", "(exp(x) - 1)*(exp(y) - 1)"},
		{"exp(x)+exp(-x)+2", "(exp(x) + 1)^2/(exp(x))"},
		{"exp(-2*x)-1", "(exp(-x) + 1)*(exp(-x) - 1)"},
		{"exp(x/2)-exp(3*x/2)", "-(exp(1/2*x))*(exp(1/2*x) + 1)*(exp(1/2*x) - 1)"},
		{"2^(2*x)-1", "((2^x) + 1)*((2^x) - 1)"},
		// Roots that stay.
		{"x^2-2*sqrt(2)*x+2", "(x - sqrt(2))^2"},
		{"t^2-2*sqrt(2)*t-6", "(t + sqrt(2))*(t - 3*sqrt(2))"},
		{"sin(x)^2-2*sqrt(2)*sin(x)+2", "(sin(x) - sqrt(2))^2"},
		{"x^2-(sqrt(2)+sqrt(3))*x+sqrt(6)", "(x - sqrt(2))*(x - sqrt(3))"},
		{"x^3-3*cbrt(2)*x^2+3*cbrt(4)*x-2", "(x - cbrt(2))^3"},
		{"(x^2-2)/(x-sqrt(2))", "(x + sqrt(2))"},
		{"sqrt(2)*t^2-2*sqrt(2)", "sqrt(2)*(t + sqrt(2))*(t - sqrt(2))"},
		{"x^2-sqrt(6)*x+1", "(x^2 - x*sqrt(6) + 1)"},
		// Only the roots of the input are used.
		{"t^2-2", "(t^2 - 2)"},
	} {
		res, err := FactorWithFunctionsString(c.text)
		if err != nil || res.Text != c.want {
			t.Errorf("%s: %+v (%v), want %s", c.text, res, err, c.want)
		}
	}
	for text, reason := range map[string]string{
		"sqrt(2)*x+sqrt(3)*y": "one symbol or function",
		"sqrt(-2)*x+1":        "not real",
		"exp(1000000*x)-1":    "too high",
	} {
		if res, err := FactorWithFunctionsString(text); !errors.Is(err, ErrFactorDeclined) || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %+v (%v), want a decline: %s", text, res, err, reason)
		}
	}
}

// TestFactorProductsOverRoots multiplies made-up linear factors over fields of roots, in a symbol or a function, and wants as many
// factors back, with a product that has the values of the input.
func TestFactorProductsOverRoots(t *testing.T) {
	random := rand.New(rand.NewSource(29))
	fields := [][]string{{"sqrt(2)"}, {"sqrt(5)", "sqrt(20)"}, {"cbrt(3)", "cbrt(9)"}, {"sqrt(2)", "sqrt(3)", "sqrt(6)"}, {"5^(1/4)"}, {"sqrt(1/3)"}}
	points := []map[string]complex128{{"x": 0.37}, {"x": 1.91}, {"x": -0.63 + 0.4i}}
	for _, unknown := range []string{"x", "sin(x)", "exp(x)"} {
		for _, field := range fields {
			degree := 2 + random.Intn(2)
			factors := make([]string, degree)
			for i := range factors {
				factors[i] = fmt.Sprintf("(%d*%s + %d", 1+random.Intn(3), unknown, 1+random.Intn(7))
				for _, root := range field {
					factors[i] += fmt.Sprintf(" - %d*%s", 1+random.Intn(3), root)
				}
				factors[i] += ")"
			}
			text, _, err := ExpandReducingRootsString(strings.Join(factors, "*"))
			if err != nil {
				t.Fatal(err)
			}
			res, err := FactorWithFunctionsString(text)
			if err != nil {
				t.Errorf("%s: %v", text, err)
				continue
			}
			count := 0
			for _, f := range res.Factors {
				count += f.Multiplicity
			}
			if count != degree {
				t.Errorf("%s = %s has %d factors, want %d", text, res.Text, count, degree)
			}
			for _, point := range points {
				want := opsEval(t, strings.Join(factors, "*"), point)
				for _, other := range []string{text, res.Text} {
					if got := opsEval(t, other, point); cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
						t.Errorf("%s at %v is %v, want %v", other, point, got, want)
					}
				}
			}
		}
	}
}

func TestExpandReducesRootsOfNumbers(t *testing.T) {
	for _, c := range []struct{ text, want string }{
		{"(2*sqrt(2)*t)^2+(2-3/2*t^2)^2", "9/4*t^4 + 2*t^2 + 4"},
		{"(x+sqrt(2))^2", "x^2 + 2*x*sqrt(2) + 2"},
		{"sqrt(2)^3", "2*sqrt(2)"},
		{"(sqrt(-2)+1)^2", "2*sqrt(-2) - 1"},
		{"(1+2^(2/3))^3", "3*(2^(2/3))^2 + 3*(2^(2/3)) + 5"},
		{"1/(sqrt(2)*x)^2", "1/2/x^2"},
		{"sin((x+sqrt(2))^2)", "sin(x^2 + 2*x*sqrt(2) + 2)"},
		{"(sqrt(x)+1)^2", "sqrt(x)^2 + 2*sqrt(x) + 1"},
	} {
		got, _, err := ExpandReducingRootsString(c.text)
		if err != nil || got != c.want {
			t.Errorf("%s: %s (%v), want %s", c.text, got, err, c.want)
		}
	}
}
