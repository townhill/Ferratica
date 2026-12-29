package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"slices"
	"strings"
	"testing"

	"ferratica/internal/f64eval"
)

// Functions by cases in solve, nsolve, sum, laplace, dsolve, series, gradient, multint and the
// rewritings: known answers, and comparisons with the same operation on the case that applies.

func TestCasesSolve(t *testing.T) {
	for _, tc := range []struct{ equation, want, conditions string }{
		{"piecewise(-x, x < 0, x) = 2", "-2;2", ";"},
		{"abs(x) = 2", "-2;2", ";"},
		{"abs(x-1) + abs(x) = 3", "-1;2", ";"},
		{"abs(x)^2 - 3*abs(x) + 2", "-2;-1;1;2", ";;;"},
		{"max(x, 2*x) = 3", "3/2", ""},
		{"min(x, 2) = 1", "1", ""},
		{"abs(x) = -1", "", ""},
		{"abs(x-a) = 2", "a - 2;a + 2", ";"},
		{"abs(x) = a", "-a;a", "a > 0;a >= 0"},
		{"piecewise(x, x < a, 1) = 2", "2", "a > 2"},
		{"piecewise(x^2-2, x < 1, x-5) = 0", "-sqrt(2);5", ";"},
		{"piecewise(x+1, x < -1, exp(x)) = 0", "", ""},
		{"piecewise(0, x = 1, x-3) = 0", "1;3", ";"},
		{"piecewise(1, x <= 1, x) = 3", "3", ""},
		{"piecewise(sin(x), x > 0, 1) = 0", "2*n*pi;2*n*pi + pi", "n > 0;n > -1/2"},
		{"x = piecewise(1, a = 2, 3)", "1;3", "a = 2;a != 2"},
	} {
		got, err := SolveEquationString(tc.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.equation, err)
			continue
		}
		if s, c := strings.Join(got.Solutions, ";"), strings.Join(got.Conditions, ";"); s != tc.want || c != tc.conditions {
			t.Errorf("%s: %q (%q), want %q (%q)", tc.equation, s, c, tc.want, tc.conditions)
		}
	}
	// A case that is 0 = 0 on an interval, and one that is not solved.
	for equation, reason := range map[string]string{
		"heaviside(x) = 0":                       "every x < 0 is a solution",
		"max(x, 2) = 2":                          "every x < 2 is a solution",
		"piecewise(0, 1 < x < 2, x) = 0":         "every x between 1 and 2",
		"piecewise(x, x<0, x-cos(x)-exp(x)) = 0": "in the case",
	} {
		if got, err := SolveEquationString(equation, "x"); !errors.Is(err, ErrSolveDeclined) || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %+v, %v", equation, got, err)
		}
	}
}

// randomCases is a function by cases of x with rational break points, and its cases.
func randomCases(rng *rand.Rand, values func() string) (text string, value []string, holds []func(float64) bool) {
	a := big.NewRat(int64(rng.Intn(17)-8), 2)
	b := new(big.Rat).Add(a, big.NewRat(int64(1+rng.Intn(6)), 2))
	lo, _ := a.Float64()
	hi, _ := b.Float64()
	value = []string{values(), values(), values()}
	text = fmt.Sprintf("piecewise(%s, x < %s, %s, x < %s, %s)", value[0], a.RatString(), value[1], b.RatString(), value[2])
	return text, value, []func(float64) bool{
		func(x float64) bool { return x < lo },
		func(x float64) bool { return lo <= x && x < hi },
		func(x float64) bool { return x >= hi },
	}
}

func randomPolynomial(rng *rand.Rand, degree int) string {
	text := fmt.Sprint(rng.Intn(9) - 4)
	for k := 1; k <= degree; k++ {
		c := 1 + rng.Intn(3)
		if rng.Intn(2) == 0 {
			c = -c
		}
		text = fmt.Sprintf("%d*x^%d+", c, k) + text
	}
	return strings.ReplaceAll("("+text+")", "+-", "-")
}

func valueAt(t *testing.T, text string, names []string, at ...float64) float64 {
	t.Helper()
	p, err := f64eval.CompileString(text, names)
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	return p.Eval(at)
}

func TestCasesSolveAgreesWithCases(t *testing.T) {
	rng := rand.New(rand.NewSource(16))
	for range 60 {
		degree := 1 + rng.Intn(2)
		f, values, holds := randomCases(rng, func() string { return randomPolynomial(rng, degree) })
		var want []float64
		for i, v := range values {
			one, err := SolveEquationString(v, "x")
			if err != nil {
				t.Fatal(err)
			}
			for _, s := range one.Solutions {
				if strings.Contains(s, "I") || strings.Contains(s, "i") {
					continue
				}
				x := valueAt(t, s, nil)
				if !math.IsNaN(x) && holds[i](x) && !slices.ContainsFunc(want, func(w float64) bool { return near(w, x, 1e-12) }) {
					want = append(want, x)
				}
			}
		}
		slices.Sort(want)
		got, err := SolveEquationString(f+" = 0", "x")
		if err != nil {
			t.Errorf("%s: %v", f, err)
			continue
		}
		roots, err := NSolveString(f, "x", NSolveOptions{})
		if (err != nil) != (len(want) == 0) {
			t.Errorf("nsolve %s: %v, want %v", f, err, want)
			continue
		}
		if len(got.Solutions) != len(want) || len(want) > 0 && len(roots.Roots) != len(want) {
			t.Errorf("%s: %v, nsolve %+v, want %v", f, got.Solutions, roots, want)
			continue
		}
		for i, s := range got.Solutions {
			if x := valueAt(t, s, nil); !near(x, want[i], 1e-12) || !near(roots.Roots[i].Re, want[i], 1e-9) {
				t.Errorf("%s: %s and %v, want %v", f, s, roots.Roots[i], want[i])
			}
		}
	}
}

func TestCasesNSolveKeepsToTheCase(t *testing.T) {
	got, err := NSolveString("piecewise(cos(x)-x, x<2, 1)", "x", NSolveOptions{HasInterval: true, IntervalLo: "0", IntervalHi: "1"})
	if err != nil || !near(got.Roots[0].Re, 0.7390851332151607, 1e-14) {
		t.Errorf("%+v, %v", got, err)
	}
	// A jump over 0 is no root.
	if got, err := NSolveString("piecewise(-1, x < 1/3, 1)", "x", NSolveOptions{HasInterval: true, IntervalLo: "0", IntervalHi: "1"}); err == nil {
		t.Errorf("a jump was taken for a root: %+v", got)
	}
}

// Roots closer than the tolerance that finds their exact values keep their own case, and the residual is
// that of the case the root is in.
func TestCasesNSolveCloseRoots(t *testing.T) {
	const second = "(1+1/10000000000000)" // 1 + 1e-13
	for _, tc := range []struct {
		f    string
		want []float64
	}{
		{"piecewise((x-1)*(x-" + second + "), x<=1, 1)", []float64{1}},
		{"piecewise((x-1)*(x-" + second + "), x<1, 1)", nil},
		{"piecewise((x-1)*(x-" + second + "), x>1, 1)", []float64{1 + 1e-13}},
		{"piecewise((x-1)*(x-" + second + "), x>0, 1)", []float64{1, 1 + 1e-13}},
		{"piecewise((x^2-2)*(x^2+1)*(x-3), x^2<=2, 1)", []float64{-math.Sqrt2, math.Sqrt2}}, // two roots are complex
		{"piecewise((x-1)*(x-(1+1/10^20)), x<=1, 1)", []float64{1}},                         // both round to 1
		{"piecewise((x-1)*(x-(1+1/10^20)), x>1, 1)", []float64{1}},
		{"piecewise((x-1)*(x-(1+1/10^20)), x<1, 1)", nil},
		{"piecewise((x^2-2)*(x-1414213562373095/1000000000000000), x^2<2, 1)", []float64{1.414213562373095}},
		{"piecewise((x^2-2)*(x-1414213562373095/1000000000000000), x^2>=2, 1)", []float64{-math.Sqrt2, math.Sqrt2}},
		{"piecewise((x-1)^2, x<=1, 1)", []float64{1}},
		{"piecewise((x^5-x-1)*(x-1), x<=1, 1)", []float64{1}}, // no exact solutions, and 1 is a root itself
		{"piecewise((x^5-x-1)*(x-1), x<1, 1)", nil},
	} {
		got, err := NSolveString(tc.f, "x", NSolveOptions{})
		if tc.want == nil {
			if err == nil {
				t.Errorf("%s: %+v, want no root", tc.f, got.Roots)
			}
			continue
		}
		if err != nil || len(got.Roots) != len(tc.want) || got.Residual > 1e-14 {
			t.Errorf("%s: %+v, %v, want %v", tc.f, got, err, tc.want)
			continue
		}
		for i, root := range got.Roots {
			if math.Abs(root.Re-tc.want[i]) > 5e-16 {
				t.Errorf("%s: %v, want %v", tc.f, root.Re, tc.want[i])
			}
		}
	}
	// A condition that holds up to the root itself is decided exactly, at RootOf(x^5-x-1, 0).
	for condition, holds := range map[string]bool{"x^5-x-1<=0": true, "x^5-x-1>=0": true, "x^5-x-1<0": false, "x^5-x-1>0": false} {
		got, err := NSolveString("piecewise(x^5-x-1, "+condition+", 1)", "x", NSolveOptions{})
		if holds != (err == nil && len(got.Roots) == 1 && math.Abs(got.Roots[0].Re-1.1673039782614187) < 5e-16) {
			t.Errorf("%s: %+v, %v, want a root: %v", condition, got, err, holds)
		}
	}
}

// Conditions at a root without an exact form, 1.16730397826141868..., however close to it they change.
func TestCasesNSolveConditionOverRoot(t *testing.T) {
	for _, tc := range []struct {
		condition string
		holds     bool
	}{
		{"(x-1.1673039782614)*(x-1.1673039782615)>0", false}, // true on both sides at 1e-12
		{"(x-1.1673039782614)*(x-1.1673039782615)<0", true},
		{"x<11673039782614187/10000000000000000", true},
		{"x>11673039782614187/10000000000000000", false},
		{"x!=11673039782614187/10000000000000000", true},
		{"0<x<1 or x>8/7", true},
		{"exp(x)<5 and sin(x)>1/2", true},
		{"max(x,2)<5 and sign(x)=1 and abs(-x)<6/5", true},
		{"floor(x)=1 and ceiling(x)=2 and round(x)=1 and trunc(-x)=-1", true},
		{"round(-3*x)=-4 and floor(-x)=-2 and ceiling(-x)=-1", true},
		{"floor(6*x)=6", false},
	} {
		got, err := NSolveString("piecewise(x^5-x-1, "+tc.condition+", 1)", "x", NSolveOptions{})
		if tc.holds && (err != nil || len(got.Roots) != 1 || math.Abs(got.Roots[0].Re-1.1673039782614187) > 5e-16 || got.Residual > 1e-14) {
			t.Errorf("%s: %+v, %v", tc.condition, got, err)
		}
		if !tc.holds && (err == nil || !strings.Contains(err.Error(), "no case has a real root")) {
			t.Errorf("%s: %+v, %v, want no root", tc.condition, got, err)
		}
		// As the condition of a case before, it takes the root away.
		_, err = NSolveString("piecewise(7, "+tc.condition+", x^5-x-1)", "x", NSolveOptions{})
		if (err == nil) == tc.holds {
			t.Errorf("after a case with %s: %v", tc.condition, err)
		}
	}
}

// A root next to two solutions, or two roots next to one, have no exact place.
func TestRootsAsExactDeclines(t *testing.T) {
	close := &SolveResult{Solutions: []string{"1", "1+1/10^13"}}
	for _, tc := range []struct {
		roots []float64
		exact *SolveResult
		ok    bool
	}{
		{[]float64{1, 1 + 1e-13}, close, true},
		{[]float64{1}, close, false},
		{[]float64{1, 1 + 1e-13}, &SolveResult{Solutions: []string{"1"}}, false},
		{[]float64{1, 3}, &SolveResult{Solutions: []string{"1"}}, true},
		{[]float64{1, 3}, nil, true},
	} {
		var roots []NSolveRoot
		for _, x := range tc.roots {
			roots = append(roots, NSolveRoot{Re: x})
		}
		if places, ok := rootsAsExact(roots, tc.exact); ok != tc.ok {
			t.Errorf("%v next to %v: %v, %v", tc.roots, tc.exact, places, ok)
		}
	}
}

func TestCasesSum(t *testing.T) {
	for _, tc := range []struct{ term, lo, hi, want, conditions string }{
		{"piecewise(1, k < 3, 0)", "1", "5", "2", ""},
		{"piecewise(k, k <= 3, 1/k^2)", "1", "oo", "(1/6)*pi^2 + 167/36", ""},
		{"abs(k-3)", "1", "6", "9", ""},
		{"floor(k/2)", "1", "10", "25", ""},
		{"heaviside(k-5/2)", "1", "10", "8", ""},
		{"piecewise(a, k < 3, k)", "1", "4", "2*a + 7", ""},
		{"piecewise(k, k <= 3, 1)", "1", "n", "n + 3", "n >= 3"},
		{"piecewise(2^k, k < 3, 2^(-k))", "0", "oo", "29/4", ""},
	} {
		got, err := SumClosedFormString(tc.term, "k", tc.lo, tc.hi)
		if err != nil || got.Result != tc.want || strings.Join(got.Conditions, ";") != tc.conditions {
			t.Errorf("sum of %s from %s to %s: %+v, %v, want %s (%s)", tc.term, tc.lo, tc.hi, got, err, tc.want, tc.conditions)
		}
	}
	for _, tc := range [][3]string{{"piecewise(1, k != 3)", "1", "5"}, {"k*heaviside(k-2)", "1", "5"}, {"piecewise(1, k < 3, 0)", "1", "100000"}} {
		if got, err := SumClosedFormString(tc[0], "k", tc[1], tc[2]); err == nil {
			t.Errorf("sum of %s from %s to %s: %+v, want a refusal", tc[0], tc[1], tc[2], got)
		}
	}
}

func TestCasesSumAgreesWithTerms(t *testing.T) {
	rng := rand.New(rand.NewSource(17))
	for range 25 {
		f, values, holds := randomCases(rng, func() string { return randomPolynomial(rng, 2) })
		term := strings.ReplaceAll(f, "x", "k")
		want := 0.0
		for k := -6; k <= 9; k++ {
			for i := range values {
				if holds[i](float64(k)) {
					want += valueAt(t, values[i], []string{"x"}, float64(k))
				}
			}
		}
		finite, err := SumClosedFormString(term, "k", "-6", "9")
		if err != nil || valueAt(t, finite.Result, nil) != want {
			t.Errorf("sum of %s: %+v, %v, want %v", term, finite, err, want)
		}
		open, err := SumClosedFormString(term, "k", "-6", "n")
		if err != nil || !near(valueAt(t, open.Result, []string{"n"}, 9), want, 1e-12) {
			t.Errorf("sum of %s to n: %+v, %v, want %v at n = 9", term, open, err, want)
		}
	}
}

func TestCasesLaplace(t *testing.T) {
	for _, tc := range []struct{ f, want string }{
		{"piecewise(1, t < 1, 0)", "(1 - exp(-s))/s"},
		{"piecewise(t, t < 1, 1)", "(1 - exp(-s))/s^2"},
		{"abs(t-1)", "(s + 2*exp(-s) - 1)/s^2"},
		{"piecewise(sin(t), t < pi, 0)", "(exp(-s*pi) + 1)/(s^2 + 1)"},
		{"piecewise(t, t<1, 2-t, t<2, 0)", "(-2*exp(-s) + exp(-2*s) + 1)/s^2"},
	} {
		if got, err := LaplaceString(tc.f, "t", "s"); err != nil || got != tc.want {
			t.Errorf("laplace of %s: %q, %v, want %q", tc.f, got, err, tc.want)
		}
	}
	for _, f := range []string{"piecewise(1/(t-2), t < 1, 0)", "piecewise(1, t < a, 0)", "piecewise(1, t < 1)"} {
		if got, err := LaplaceString(f, "t", "s"); err == nil {
			t.Errorf("laplace of %s: %q, want a refusal", f, got)
		}
	}
	// Against the integral, at a value of s.
	for _, f := range []string{
		"piecewise(sin(t), t < 1, t^2)", "piecewise(exp(-t), t < 2, cos(t))", "max(t, 2)", "piecewise(t^2, t < 1, 3, t <= 5/2, sinh(t/2))",
		"piecewise(t*exp(t), t < 1/2, cos(2*t+1))", "abs(t^2-3*t+2)", "min(t, 1)*heaviside(t-1/2)",
	} {
		got, err := LaplaceString(f, "t", "s")
		if err != nil {
			t.Errorf("laplace of %s: %v", f, err)
			continue
		}
		p, err := f64eval.CompileString("exp(-3*t)*("+f+")", []string{"t"})
		if err != nil {
			t.Fatal(err)
		}
		want := midpointSum(func(x float64) float64 { return p.Eval([]float64{x}) }, 0, 16, 1<<18)
		if value := valueAt(t, got, []string{"s"}, 3); !near(value, want, 1e-7) {
			t.Errorf("laplace of %s: %s is %v at s = 3, the integral is %v", f, got, value, want)
		}
	}
}

// midpointSum is the composite midpoint rule, which never takes a value at an edge of a case.
func midpointSum(f func(float64) float64, a, b float64, n int) float64 {
	h, sum := (b-a)/float64(n), 0.0
	for i := range n {
		sum += f(a + (float64(i)+0.5)*h)
	}
	return sum * h
}

func TestCasesDSolve(t *testing.T) {
	for _, tc := range []struct {
		ode, want string
		initial   []string
	}{
		{"y' = piecewise(1, t < 1, 0)", "C1 + piecewise(t, t < 1, 1)", nil},
		{"y' + y = heaviside(t-1)", "C1*exp(-t) + heaviside(t - 1)*(1 - exp(1 - t))", nil},
		{"y'' + y = heaviside(t-1)", "heaviside(t - 1)*(1 - cos(t - 1))", []string{"y(0)=0", "y'(0)=0"}},
		{"y' = abs(t)", "C1 + piecewise(-1/2*t^2, t < 0, 1/2*t^2)", nil},
		{"y' = piecewise(1, t < a, 0)", "C1 + piecewise(t, t < a, a)", nil},
	} {
		if got := dsolveCases(t, tc.ode, tc.initial); got != tc.want {
			t.Errorf("%s: %s, want %s", tc.ode, got, tc.want)
		}
	}
	for _, ode := range []string{"y' = piecewise(y, t < 1, 1)", "y' = y^2 + piecewise(0, t < 1, 1)", "y' = piecewise(1/(t-2), t < 1, 0)",
		"y' = piecewise(1, t < 1)", "y' = piecewise(1, y < 1, 0)"} {
		if got, err := DSolveExplicitString(ode, "y", "t", nil); err == nil {
			t.Errorf("%s: %+v, want a refusal", ode, got)
		}
	}
}

func dsolveCases(t *testing.T, ode string, initial []string) string {
	t.Helper()
	var conditions []ODECondition
	for _, text := range initial {
		c, err := ParseODEConditionString(text, "y")
		if err != nil {
			t.Fatal(err)
		}
		conditions = append(conditions, c)
	}
	got, err := DSolveExplicitString(ode, "y", "t", conditions)
	if err != nil {
		t.Errorf("%s: %v", ode, err)
		return "0"
	}
	return got.Solutions[0]
}

// TestCasesDSolveSatisfiesTheEquation integrates the equation by differences: the solution is
// continuous with its first derivative where the order asks for it, and solves the equation between the
// edges.
func TestCasesDSolveSatisfiesTheEquation(t *testing.T) {
	for _, tc := range []struct {
		a2, a1, a0 float64
		forcing    string
		edges      []float64
		initial    []string
	}{
		{0, 1, 1, "piecewise(t, t < 1, 1)", []float64{1}, []string{"y(2)=0"}},
		{1, 3, 2, "piecewise(1, t < 1, t, t < 2, sin(t))", []float64{1, 2}, []string{"y(0)=1", "y'(0)=0"}},
		{1, 0, 4, "piecewise(sin(t), t < pi, 0)", []float64{math.Pi}, []string{"y(0)=0", "y'(0)=1"}},
		{1, 0, -1, "3*heaviside(t-1)+t", []float64{1}, []string{"y(0)=1", "y'(0)=0"}},
		{0, 1, 2, "max(t, 1) - heaviside(t-3)", []float64{1, 3}, []string{"y(1)=2"}},
		{1, 2, 1, "abs(t-1)*exp(-t)", []float64{1}, []string{"y(0)=0", "y'(3)=1"}},
	} {
		ode := fmt.Sprintf("%v*y'' + %v*y' + %v*y = %s", tc.a2, tc.a1, tc.a0, tc.forcing)
		if tc.a2 == 0 {
			ode = fmt.Sprintf("%v*y' + %v*y = %s", tc.a1, tc.a0, tc.forcing)
		}
		text := dsolveCases(t, ode, tc.initial)
		p, err := f64eval.CompileString(text, []string{"t"})
		if err != nil {
			t.Fatalf("%s: %v", text, err)
		}
		y := func(x float64) float64 { return p.Eval([]float64{x}) }
		const h = 1e-3
		slope := func(x float64) float64 { return (y(x-2*h) - 8*y(x-h) + 8*y(x+h) - y(x+2*h)) / (12 * h) }
		for x := -1.03; x < 5; x += 0.171 {
			if slices.ContainsFunc(tc.edges, func(e float64) bool { return math.Abs(x-e) < 0.01 }) {
				continue
			}
			second := (-y(x-2*h) + 16*y(x-h) - 30*y(x) + 16*y(x+h) - y(x+2*h)) / (12 * h * h)
			if got, want := tc.a2*second+tc.a1*slope(x)+tc.a0*y(x), valueAt(t, tc.forcing, []string{"t"}, x); math.Abs(got-want) > 1e-6*(1+math.Abs(y(x))) {
				t.Errorf("%s at %v: %v, want %v (y = %s)", ode, x, got, want, text)
			}
		}
		for _, e := range tc.edges {
			if jump := y(e+1e-9) - y(e-1e-9); math.Abs(jump) > 1e-7 {
				t.Errorf("%s: y jumps by %v at %v", ode, jump, e)
			}
			if tc.a2 != 0 {
				if jump := slope(e+3*h) - slope(e-3*h); math.Abs(jump) > 0.1 {
					t.Errorf("%s: y' jumps by %v at %v", ode, jump, e)
				}
			}
		}
	}
}

func TestCasesSeries(t *testing.T) {
	for _, tc := range []struct{ f, at, want string }{
		{"piecewise(x^2, x < 1, 2)", "0", "x^2"},
		{"piecewise(x^2, x < 1, 2)", "3", "2"},
		{"abs(x-1)*sin(x)", "0", "x - x^2 - 1/6*x^3"},
		{"piecewise(x^2, x < 1, 1/x)", "oo", "1/x"},
	} {
		if got, err := SeriesExprString(tc.f, "x", tc.at, "3"); err != nil || got != tc.want {
			t.Errorf("series of %s at %s: %q, %v, want %q", tc.f, tc.at, got, err, tc.want)
		}
	}
	for _, at := range []string{"1", "a"} {
		if got, err := SeriesExprString("piecewise(x^2, x < 1, 2)", "x", at, "3"); err == nil {
			t.Errorf("series at %s: %q, want a refusal", at, got)
		}
	}
	rng := rand.New(rand.NewSource(18))
	for range 20 {
		f, values, holds := randomCases(rng, func() string {
			return []string{"sin(x)", "exp(2*x)", "1/(x^2+20)", "cos(x)*x"}[rng.Intn(4)]
		})
		for i := range values {
			for q := int64(-31); q < 32; q += 2 { // never an edge
				at := big.NewRat(q, 4)
				if x, _ := at.Float64(); !holds[i](x) || rng.Intn(5) > 0 {
					continue
				}
				got, err := SeriesExprString(f, "x", at.RatString(), "2")
				want, wantErr := SeriesExprString(values[i], "x", at.RatString(), "2")
				if err != nil || wantErr != nil || got != want {
					t.Errorf("series of %s at %s: %q, %v, want %q, %v", f, at.RatString(), got, err, want, wantErr)
				}
			}
		}
	}
}

func TestCasesFieldDerivatives(t *testing.T) {
	const f = "piecewise(x*y, x < 1, y)"
	g, err := GradientByCases(f, []string{"x", "y"})
	if err != nil || strings.Join(g.Rows[0], "; ") != "piecewise(y, x < 1, 0, x > 1); piecewise(x, x < 1, 1)" || strings.Join(g.Excluded, ";") != "x = 1" {
		t.Errorf("gradient: %+v, %v", g, err)
	}
	h, err := HessianByCases(f, []string{"x", "y"})
	if err != nil || fmt.Sprint(h.Rows) != "[[piecewise(0, x != 1) piecewise(1, x < 1, 0, x > 1)] [piecewise(1, x < 1, 0, x > 1) 0]]" {
		t.Errorf("hessian: %+v, %v", h, err)
	}
	j, err := JacobianByCases("["+f+", x*y]", []string{"x", "y"})
	if err != nil || len(j.Rows) != 2 || strings.Join(j.Rows[1], ";") != "y;x" {
		t.Errorf("jacobian: %+v, %v", j, err)
	}
	// Against differences.
	rng := rand.New(rand.NewSource(19))
	names := []string{"x", "y"}
	for _, f := range []string{f, "max(x, y)*x", "piecewise(x^2*y, x < y, y^2)", "min(x, y^2, 1)", "floor(x)*y^2", "piecewise(sin(x*y), x+y > 1, x-y)"} {
		g, err := GradientByCases(f, names)
		if err != nil {
			t.Errorf("gradient of %s: %v", f, err)
			continue
		}
		for range 30 {
			x, y := 4*rng.Float64()-2, 4*rng.Float64()-2
			const h = 1e-6
			for i, d := range [][2]float64{{h, 0}, {0, h}} {
				want := (valueAt(t, f, names, x+d[0], y+d[1]) - valueAt(t, f, names, x-d[0], y-d[1])) / (2 * h)
				if got := valueAt(t, g.Rows[0][i], names, x, y); math.Abs(got-want) > 1e-6*(1+math.Abs(want)) {
					t.Errorf("d%s of %s at (%v, %v): %v, want %v", names[i], f, x, y, got, want)
				}
			}
		}
	}
}

func TestCasesIterated(t *testing.T) {
	unit := func(top string) []IntegrationRange { return []IntegrationRange{{"x", "0", "1"}, {"y", "0", top}} }
	for _, tc := range []struct {
		f, top, want string
	}{
		{"piecewise(1, x < y, 0)", "1", "1/2"}, {"piecewise(1, x < y, 0)", "2", "3/2"}, {"heaviside(y-x)", "1", "1/2"},
		{"max(x, y)", "1", "2/3"}, {"max(x, y)", "2", "13/6"}, {"abs(x-y)", "1", "1/3"}, {"abs(x-2*y)", "1", "2/3"},
		{"piecewise(1, x+y < 1, 0)", "1", "1/2"}, {"piecewise(x, x < y, y, x < 2*y, 1)", "1", "13/24"},
	} {
		got, err := IteratedIntegrateReport(tc.f, unit(tc.top))
		if err != nil {
			t.Errorf("%s up to %s: %v", tc.f, tc.top, err)
			continue
		}
		p, _ := f64eval.CompileString(tc.f, []string{"x", "y"})
		top := valueAt(t, tc.top, nil)
		numeric := midpointSum(func(y float64) float64 {
			return midpointSum(func(x float64) float64 { return p.Eval([]float64{x, y}) }, 0, 1, 498)
		}, 0, top, 501)
		if got.Value != tc.want || !near(valueAt(t, got.Value, nil), numeric, 3e-3) {
			t.Errorf("%s up to %s: %s, want %s (about %v)", tc.f, tc.top, got.Value, tc.want, numeric)
		}
	}
}

func TestCasesRewritings(t *testing.T) {
	expand := func(s string) (string, error) { out, _, err := ExpandFlatString(s); return out, err }
	factor := func(s string) (string, error) {
		out, err := FactorExprString(s)
		if err != nil {
			return "", err
		}
		return out.Text, nil
	}
	apart := func(s string) (string, error) {
		out, err := ApartString(s, "x")
		return TidyDisplayString(out), err
	}
	trig := func(s string) (string, error) { return TrigSimplifyString(s, "x") }
	for _, tc := range []struct {
		operation func(string) (string, error)
		f, want   string
	}{
		{expand, "piecewise((x+1)^2, x < 1, x*(x+1))", "piecewise(x^2+2*x+1, x < 1, x^2+x)"},
		{factor, "piecewise(x^2-1, x < 1, x^2+x)", "piecewise((x+1)*(x-1), x < 1, x*(x+1))"},
		{apart, "piecewise(1/(x^2-1), x < 1, x)", "piecewise(1/(2*(x-1))-1/(2*(x+1)), x < 1, x)"},
		{trig, "piecewise(sin(x)^2+cos(x)^2, x < 1, 2*sin(x)*cos(x))", "piecewise(1, x < 1, sin(2*x))"},
	} {
		got, err := MapCasesString(tc.f, tc.operation)
		if err != nil || got != tc.want {
			t.Errorf("%s: %q, %v, want %q", tc.f, got, err, tc.want)
			continue
		}
		for x := -2.95; x < 3; x += 0.37 {
			if a, b := valueAt(t, got, []string{"x"}, x), valueAt(t, tc.f, []string{"x"}, x); !near(a, b, 1e-12) {
				t.Errorf("%s at %v: %v, want %v", got, x, a, b)
			}
		}
	}
}
