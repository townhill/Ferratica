package cmd

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-3cyz1: the "smaller observations" of the Sunday CLI probe.

// A circular function at a pole is reported undefined, like 1/0; it is never rewritten to a 0/0 form.
func TestAlgebraCLISimplifyTrigPoles(t *testing.T) {
	for _, expr := range []string{
		"tan(pi/2)", "tan(3*pi/2)", "tan(-pi/2)", "sec(pi/2)", "sec(3*pi/2)", "sec(-pi/2)",
		"cot(0)", "cot(pi)", "csc(0)", "csc(pi)", "cot(-3*pi)", "1 + x*tan(5*pi/2)", "sin(pi)/(1+cos(pi))",
	} {
		run := runAlgebraJSON(t, "simplify", "--output", "json", "--", expr)
		if run.obj.Status != "error" || !strings.Contains(run.obj.Error, "undefined input") {
			t.Errorf("simplify %q: status %q, result %q, error %q; want an undefined-input error", expr, run.obj.Status, run.obj.Result, run.obj.Error)
		}
	}
}

func TestAlgebraCLISimplifyTrigExactValues(t *testing.T) {
	for expr, want := range map[string]string{
		"tan(pi/4)": "1", "tan(5*pi/4)": "1", "tan(-pi/4)": "-1", "cot(pi/2)": "0", "cot(3*pi/4)": "-1",
		"sec(pi)": "-1", "sec(0)": "1", "csc(pi/2)": "1", "csc(-pi/2)": "-1", "1+cos(pi)": "0",
		"sin(pi/2)+cos(3*pi)": "0", "x*tan(pi/4)": "x",
	} {
		if got := runAlgebraOK(t, "simplify", "--output", "json", "--", expr).Result; got != want {
			t.Errorf("simplify %q = %q, want %q", expr, got, want)
		}
	}
	// Not at a pole and not a rational value: whatever is printed has the value of the input and
	// no zero divisor.
	for _, expr := range []string{"tan(pi/3)", "tan(pi/8)", "sin(pi/6)", "cos(pi/3)", "tan(pi/6)", "sec(pi/3)", "cot(pi/12)"} {
		got := runAlgebraOK(t, "simplify", "--output", "json", "--", expr).Result
		g, w := algebraValue(t, got, nil), algebraValue(t, expr, nil)
		if cmplx.Abs(g-w) > 1e-12 {
			t.Errorf("simplify %q = %q, value %v, want %v", expr, got, g, w)
		}
	}
	// A pole that depends on x is not a constant pole: the function is kept.
	for _, expr := range []string{"tan(pi/2 + x)", "cot(x)", "sec(x - pi/2)"} {
		got := runAlgebraOK(t, "simplify", "--output", "json", "--", expr).Result
		p := map[string]complex128{"x": 0.37}
		if g, w := algebraValue(t, got, p), algebraValue(t, expr, p); cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("simplify %q = %q, value %v, want %v", expr, got, g, w)
		}
	}
}

// Complex constants are evaluated exactly in Q(i) and printed in the notation the parser reads.
func TestAlgebraCLISimplifyGaussianConstants(t *testing.T) {
	for expr, want := range map[string]string{
		"(1+i)^2": "2*i", "(1+i)^6": "-8*i", "abs(i)": "1", "abs(3+4*i)": "5", "abs(1+i)": "sqrt(2)",
		"i^2": "-1", "(1+i)*(1-i)": "2", "1/i": "-i", "(1+i)/(1-i)": "i", "(1+i)^(-3)": "(-1/4)*i - (1/4)",
	} {
		if got := runAlgebraOK(t, "simplify", "--output", "json", "--", expr).Result; got != want {
			t.Errorf("simplify %q = %q, want %q", expr, got, want)
		}
	}
	p := map[string]complex128{"x": complex(0.4, 0.7)}
	for _, expr := range []string{
		"1+i", "3-2*i", "2*i", "0.5i", "(1/2+i/3)^2", "x*(1+i)", "(1+i)^2*x + sqrt(x)", "sqrt(1+i)", "exp(1+i)",
		"(2-i)^2/x", "x*(0-i)", "(1+i)^x", "(3-2*i)*sin(x)", "(1+2*i)^5/(3-i)",
	} {
		got := runAlgebraOK(t, "simplify", "--output", "json", "--", expr).Result
		if strings.Contains(got, "i)") && strings.ContainsAny(got, "0123456789") && strings.Contains(got, "1i") {
			t.Errorf("simplify %q = %q: complex literal in (a+bi) notation", expr, got)
		}
		g, w := algebraValue(t, got, p), algebraValue(t, expr, p)
		if cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("simplify %q = %q, value %v, want %v", expr, got, g, w)
		}
		// Round trip: the output is an input of simplify and of expand, with the same value.
		again := runAlgebraOK(t, "simplify", "--output", "json", "--", got).Result
		if g2 := algebraValue(t, again, p); cmplx.Abs(g2-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("simplify %q = %q, then %q with value %v, want %v", expr, got, again, g2, w)
		}
	}
	for expr, want := range map[string]string{"(1+i)^6": "-8*i", "(1+i)^2": "2*i", "(2-3*i)*(x+i)": "-3*i*x + 2*i + 2*x + 3"} {
		if got := runAlgebraOK(t, "expand", "--output", "json", "--", expr).Result; got != want {
			t.Errorf("expand %q = %q, want %q", expr, got, want)
		}
	}
}

// Polynomial summands with affine symbolic limits, checked against the sum itself.
func TestAlgebraCLISumPolynomialSummands(t *testing.T) {
	type sumCase struct{ term, lo, hi, want string }
	cases := []sumCase{
		{"2*k+1", "0", "n-1", "n^2"}, {"1", "1", "n", "n"}, {"3", "0", "n-1", "3*n"}, {"a", "1", "n", "a*n"},
		{"k^2", "1", "n+1", ""}, {"2*k+1", "m", "n", ""}, {"k", "2", "2*n", ""}, {"k^3", "m", "2*n+1", ""},
		{"(2*k+1)^2", "0", "n", ""}, {"5*k-3", "m", "n+2", ""}, {"1/2", "m", "n", ""}, {"a*k+b", "1", "n", ""},
		{"1/((2*k-1)*(2*k+1))", "1", "n", ""}, {"3*k^2-k/2+7", "0", "n", ""}, {"k", "1", "n", ""},
	}
	for _, c := range cases {
		got := runAlgebraOK(t, "sum", c.term, "k", c.lo, c.hi, "--output", "json").Result
		if c.want != "" && got != c.want {
			t.Errorf("sum %q k %s %s = %q, want %q", c.term, c.lo, c.hi, got, c.want)
		}
		for _, p := range []map[string]complex128{{"n": 3, "m": 1, "a": 2.5, "b": -0.75}, {"n": 6, "m": -2, "a": -1.5, "b": 4}} {
			lo := int(math.Round(real(algebraValue(t, c.lo, p))))
			hi := int(math.Round(real(algebraValue(t, c.hi, p))))
			var brute complex128
			for k := lo; k <= hi; k++ {
				q := map[string]complex128{"k": complex(float64(k), 0)}
				for name, v := range p {
					q[name] = v
				}
				brute += algebraValue(t, c.term, q)
			}
			if g := algebraValue(t, got, p); cmplx.Abs(g-brute) > 1e-9*(1+cmplx.Abs(brute)) {
				t.Errorf("sum %q k %s %s = %q: value %v at %v, the sum is %v", c.term, c.lo, c.hi, got, g, p, brute)
			}
		}
	}
	// The stated convention for an upper limit below the lower one.
	if got := runAlgebraOK(t, "sum", "k", "k", "5", "3", "--output", "json").Result; got != "-4" {
		t.Errorf("sum k k 5 3 = %q, want -4", got)
	}
	if got := runAlgebraOK(t, "sum", "k", "k", "5", "4", "--output", "json").Result; got != "0" {
		t.Errorf("sum k k 5 4 = %q, want 0", got)
	}
	if help := findAlgebraCommandLong(t, "sum"); !strings.Contains(help, "sum(lo..hi) = -sum(hi+1..lo-1)") {
		t.Errorf("the sum help does not state the convention for hi < lo:\n%s", help)
	}
}

func findAlgebraCommandLong(t *testing.T, name string) string {
	t.Helper()
	for _, c := range rootCmd.Commands() {
		if c.Name() == name {
			return c.Long
		}
	}
	t.Fatalf("no command %q", name)
	return ""
}

// A verdict of the integrator ("Non-elementary integral") is never part of a solution or of a
// message about one; an answer is a solution of the equation.
func TestAlgebraCLIDSolveNonElementaryIntegrals(t *testing.T) {
	for _, args := range [][]string{
		{"y'=abs(y)", "y", "t", "--ic", "y(0) = -1"}, {"y'=abs(y)", "y", "t"}, {"y'=exp(t^2)", "y", "t"},
		{"y'=y*exp(t^2)", "y", "t"}, {"y'=sin(t)/t*y", "y", "t"}, {"y'=1/log(t)", "y", "t"}, {"y'=t^t", "y", "t"},
		{"y'=exp(exp(t))*y", "y", "t"}, {"y'=t^t*y", "y", "t"}, {"y'=1/(t^t)", "y", "t"}, {"y'=y^y", "y", "t"},
		{"y'+y/t=t^t", "y", "t"},
	} {
		run := runAlgebraJSON(t, append(append([]string{"dsolve"}, args...), "--output", "json")...)
		text := run.obj.Result + " | " + run.obj.Error
		if strings.Contains(text, "Non") || strings.Contains(text, "elementary") {
			t.Errorf("dsolve %q: a verdict text inside the output: %s", args[0], text)
		}
		switch run.obj.Status {
		case "unsupported":
		case "ok":
			rhs := strings.TrimPrefix(args[0], "y'=")
			checkFirstOrderSolution(t, args[0], run.obj.Result, rhs)
		default:
			t.Errorf("dsolve %q: status %q (%s)", args[0], run.obj.Status, run.obj.Error)
		}
	}
	// Controls: elementary integrating factors still solve.
	for _, ode := range []string{"y'=y", "y'=2*t*y", "y'=cos(t)"} {
		got := runAlgebraOK(t, "dsolve", ode, "y", "t", "--output", "json")
		checkFirstOrderSolution(t, ode, got.Result, strings.TrimPrefix(ode, "y'="))
	}
}

// checkFirstOrderSolution checks y' = rhs(t, y) for the printed solution by a central difference.
func checkFirstOrderSolution(t *testing.T, ode, solution, rhs string) {
	t.Helper()
	const h = 1e-5
	for _, t0 := range []float64{0.4, 0.8} {
		at := func(x float64) complex128 {
			return algebraValue(t, solution, map[string]complex128{"t": complex(x, 0), "C1": 0.7})
		}
		derivative := (at(t0+h) - at(t0-h)) / (2 * h)
		want := algebraValue(t, rhs, map[string]complex128{"t": complex(t0, 0), "y": at(t0)})
		if cmplx.Abs(derivative-want) > 1e-6*(1+cmplx.Abs(want)) {
			t.Errorf("dsolve %q = %q: y' = %v but the right side is %v at t = %v", ode, solution, derivative, want, t0)
		}
	}
}

// REPL lcm and gcd are normalised: primitive with a positive leading term.
func TestReplLCMGCDNormalised(t *testing.T) {
	for input, want := range map[string]string{
		"lcm(x^2-1,x^2+2*x+1)":       "x^3 + x^2 - x - 1",
		"lcm(4,6)":                   "12",
		"lcm(2*x^2-2,3*x+3)":         "x^2 - 1",
		"lcm(x/2+1,x^2-4)":           "x^2 - 4",
		"lcm(x^2-y^2,x^2+2*x*y+y^2)": "x^3 + x^2*y - x*y^2 - y^3",
		"lcm(-x,x^2)":                "x^2",
		"lcm(x,0)":                   "0",
		"gcd(x^2-1,x^2+2*x+1)":       "x + 1",
		"gcd(2*x^2-2,4*x+4)":         "x + 1",
		"gcd(x^3-1,x^2-1)":           "x - 1",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil || !handled {
			t.Errorf("%s: handled %v, error %v", input, handled, err)
			continue
		}
		if got := strings.TrimSpace(out[strings.LastIndex(out, "=")+1:]); got != want {
			t.Errorf("%s = %q, want %q (%s)", input, got, want, out)
		}
	}
}
