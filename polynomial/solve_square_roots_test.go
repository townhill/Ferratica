package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/cmplx"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

func TestSolveSeveralSquareRoots(t *testing.T) {
	for _, c := range []struct {
		equation  string
		solutions []string
		condition string
	}{
		{"-12*sqrt(4+x^2)+x^4*sqrt((4+x^2)/x^2) = 0", []string{"cbrt(12)", "(-cbrt(12))", "-sqrt(-4)", "sqrt(-4)"}, ""},
		{"x/sqrt(1+x^2) = (3-x)/sqrt(4+(3-x)^2)", []string{"1"}, ""},
		{"sqrt(x+1)+sqrt(x+6) = 5", []string{"3"}, ""},
		{"sqrt(x)+sqrt(x-5) = 5", []string{"9"}, ""},
		{"sqrt(2*x+1)-sqrt(x) = 1", []string{"0", "4"}, ""},
		{"sqrt(x+1)+sqrt(x+2) = -1", []string{}, ""},
		{"sqrt(x)+sqrt(x+5)+sqrt(x+12) = 9", []string{"4"}, ""},
		{"sqrt(x+1)+sqrt(x+4) = sqrt(x+9)", []string{"0"}, ""},
		{"1/sqrt(x)+1/sqrt(x+3) = 3/2", []string{"1"}, ""},
		{"x^(3/2)+sqrt(x) = 10", []string{"4"}, ""},
		{"sqrt(1+sqrt(1+x)) = x", []string{"(1 + sqrt(5))/2"}, ""}, // one inside another
		{"sqrt(x+1)*sqrt(x-1) = 2*i", []string{"sqrt(-3)"}, ""},    // -sqrt(-3) gives -2*i
		// With symbols.
		{"(-d*sqrt(l1^2+x^2)+x*sqrt(l1^2+x^2)+x*sqrt(d^2+l1^2-2*d*x+x^2))/(sqrt(l1^2+x^2)*sqrt(d^2+l1^2-2*d*x+x^2)) = 0", []string{"d/2"}, "d^2 + 4*l1^2 != 0"},
		{"sqrt(x+a) = sqrt(2*x+b)", []string{"a - b"}, ""},
		{"sqrt(x+a)+sqrt(x+b) = 0", []string{}, ""},
		{"sqrt(x)+sqrt(x+a) = b", []string{"(b^4 - 2*a*b^2 + a^2)/(4*b^2)"}, "a real and b real and (b^2 - a)/b >= 0 and (b^2 + a)/b >= 0 and b != 0"},
	} {
		res, err := SolveEquationString(c.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		if !slices.Equal(res.Solutions, c.solutions) || len(res.Conditions) > 0 && res.Conditions[0] != c.condition {
			t.Errorf("%s: %q if %q, want %q if %q", c.equation, res.Solutions, res.Conditions, c.solutions, c.condition)
		}
	}
	for equation, reason := range map[string]string{
		"sqrt(1+x)+sqrt(2+x)+sqrt(3+x)+sqrt(4+x) = 9": "at most 3",
		"sqrt(x)*sqrt(x+1) = sqrt(x^2+x)":             "is false at", // true for x >= 0 and not for x < -1
		"sqrt(x)+sqrt(x+x^30) = 7+x^20":               "above degree",
		"x*sqrt(a^2+x^2) = sqrt(x^4+b^2)":             "some signs",
	} {
		if res, err := SolveEquationString(equation, "x"); !errors.Is(err, ErrSolveDeclined) || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %+v (%v), want a decline: %s", equation, res, err, reason)
		}
	}
}

// TestSolveSumsOfSquareRootsNumerically makes equations with a known solution, and compares the solutions with the real zeros that a scan
// finds and with the equation.
func TestSolveSumsOfSquareRootsNumerically(t *testing.T) {
	random := rand.New(rand.NewSource(29))
	solved := 0
	for range 40 {
		at := random.Intn(12)
		left := "0"
		value := 0
		for range 2 + random.Intn(2) {
			root, slope, factor := random.Intn(6), 1+random.Intn(3), 1+random.Intn(2)
			if random.Intn(3) == 0 {
				factor = -factor
			}
			left += fmt.Sprintf(" + (%d)*sqrt(%d*x+(%d))", factor, slope, root*root-slope*at)
			value += factor * root
		}
		equation := fmt.Sprintf("%s = %d", left, value)
		res, err := SolveEquationString(equation, "x")
		if err != nil {
			if !errors.Is(err, ErrSolveDeclined) {
				t.Errorf("%s: %v", equation, err)
			}
			continue
		}
		solved++
		difference := fmt.Sprintf("%s - (%d)", left, value)
		var found []complex128
		for _, solution := range res.Solutions {
			z := opsEval(t, solution, nil)
			found = append(found, z)
			if residual := opsEval(t, difference, map[string]complex128{"x": z}); cmplx.Abs(residual) > 1e-6 {
				t.Errorf("%s: %s leaves %v", equation, solution, residual)
			}
		}
		isFound := func(x float64) bool {
			return slices.ContainsFunc(found, func(z complex128) bool { return cmplx.Abs(z-complex(x, 0)) < 1e-6 })
		}
		if !isFound(float64(at)) {
			t.Errorf("%s: %q has no %d", equation, res.Solutions, at)
		}
		// Changes of sign where all roots are real.
		f := func(x float64) (float64, bool) {
			v := opsEval(t, difference, map[string]complex128{"x": complex(x, 0)})
			return real(v), imag(v) == 0
		}
		for x := -0.013; x < 40; x += 0.5 {
			low, high := x, x+0.5
			a, ok1 := f(low)
			b, ok2 := f(high)
			if !ok1 || !ok2 || a*b >= 0 {
				continue
			}
			for high-low > 1e-9 {
				middle := (low + high) / 2
				if c, _ := f(middle); c*a > 0 {
					low = middle
				} else {
					high = middle
				}
			}
			if !isFound(low) {
				t.Errorf("%s: %q lacks the zero %v", equation, res.Solutions, low)
			}
		}
	}
	if solved < 30 {
		t.Errorf("only %d of 40 equations were solved", solved)
	}
}

// TestSolveSquareRootConditions puts numbers for the symbols: a solution solves the equation where its condition holds, and does not
// where a sign in the condition is wrong.
func TestSolveSquareRootConditions(t *testing.T) {
	for _, equation := range []string{
		"sqrt(x)+sqrt(x+a) - b", "sqrt(x+a)-sqrt(x) - b", "x*sqrt(x+a) - b*sqrt(x+a)*sqrt(x)", "sqrt(x+a^2)+sqrt(x+b^2) - (a+b)",
		"sqrt(x+a)-sqrt(2*x+b)", "sqrt(4*x+a)+2*sqrt(x) - 2*b", "1/sqrt(x) - 1/sqrt(b*x+a)",
	} {
		res, err := SolveEquationString(equation, "x")
		if err != nil {
			t.Errorf("%s: %v", equation, err)
			continue
		}
		seen := [2]int{}
		for j, solution := range res.Solutions {
			for _, a := range []float64{-7.3, -0.6, 0.7, 5.1} {
				for _, b := range []float64{-2.2, -0.45, 0.3, 1.7} {
					point := map[string]complex128{"a": complex(a, 0), "b": complex(b, 0)}
					holds := true
					for _, condition := range strings.Split(res.Conditions[j], " and ") {
						if inequality, ok := strings.CutSuffix(condition, " >= 0"); ok {
							holds = holds && real(opsEval(t, inequality, point)) >= 0
						}
					}
					point["x"] = opsEval(t, solution, point)
					v := opsEval(t, equation, point)
					if solves := cmplx.Abs(v) < 1e-9; solves != holds || math.IsNaN(real(v)) {
						t.Errorf("%s: x = %s if %s, at a = %v, b = %v: residual %v", equation, solution, res.Conditions[j], a, b, v)
					}
					if holds {
						seen[1]++
					} else {
						seen[0]++
					}
				}
			}
		}
		if seen[1] == 0 {
			t.Errorf("%s: %q if %q was not tried", equation, res.Solutions, res.Conditions)
		}
	}
	// Roots of a polynomial of degree 8, of which those that squaring added are left out.
	const octic = "sqrt(x^2-1)+sqrt(x^3+2)"
	res, err := SolveEquationString(octic+" = x^2+7", "x")
	if err != nil || len(res.Solutions) == 0 {
		t.Fatalf("%s: %+v (%v)", octic, res, err)
	}
	for _, s := range res.Solutions {
		residual, err := SubsExprString(octic+"-x^2-7", map[string]string{"x": s})
		if err != nil {
			t.Fatal(err)
		}
		if z := answerValue(t, residual); !strings.HasPrefix(s, "RootOf(") || cmplx.Abs(z) > 1e-9 {
			t.Errorf("%s: %s leaves %v", octic, s, z)
		}
	}
}
