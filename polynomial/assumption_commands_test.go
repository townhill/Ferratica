package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// Integrals, limits, sums and differential equations under assumptions. Each answer is compared with a
// numerical value of the problem itself at random points that satisfy the assumptions
// (assumptionPoints), computed with the evaluator of assumption_simplify_test.go.

// assumedPoints returns up to n points for the symbols of the texts, except the variable.
func assumedPoints(t *testing.T, assume, variable string, n int, texts ...string) []map[string]complex128 {
	t.Helper()
	var exprs []ast.Expr
	for _, text := range texts {
		if isInfiniteBound(text) || text == "undefined" {
			continue
		}
		exprs = append(exprs, sampleParse(t, text))
	}
	points := assumptionPoints(t, assume, exprs...)
	for _, p := range points {
		delete(p, variable)
	}
	return points[:min(n, len(points))]
}

func sampleParse(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	return e
}

// sampleAt is the value of e with the variable at x.
func sampleAt(e ast.Expr, point map[string]complex128, variable string, x complex128) (complex128, bool) {
	at := map[string]complex128{variable: x}
	for name, z := range point {
		if name != variable {
			at[name] = z
		}
	}
	return sampleValue(e, at)
}

// sampleIntegral is a composite midpoint rule, with x = lo + s/(1-s) for an infinite upper bound.
func sampleIntegral(e ast.Expr, point map[string]complex128, variable string, lo, hi float64) (complex128, bool) {
	const n = 20000
	sum := complex(0, 0)
	for i := 0; i < n; i++ {
		s := (float64(i) + 0.5) / n
		x, w := lo+s*(hi-lo), hi-lo
		if math.IsInf(hi, 1) {
			x, w = lo+s/(1-s), 1/((1-s)*(1-s))
		}
		f, ok := sampleAt(e, point, variable, complex(x, 0))
		if !ok && math.IsInf(hi, 1) && x > 1000 {
			break // exp(-a*x) has underflowed
		}
		if !ok {
			return 0, false
		}
		sum += f * complex(w/n, 0)
	}
	return sum, true
}

func TestDefiniteIntegralsUnderAssumptions(t *testing.T) {
	for _, tc := range []struct{ expr, lower, upper, assume, want, conditions string }{
		{"exp(-a*x)", "0", "oo", "a > 0", "1/a", ""},
		{"abs(x-a)", "0", "1", "a < 0", "1/2 - a", ""},
		{"abs(x-a)", "0", "1", "0 < a < 1", "", ""},
		{"abs(x-a)", "0", "1", "a > 1", "a - 1/2", ""},
		{"sin(n*x)^2", "0", "pi", "n integer; n != 0", "(1/2)*pi", ""},
		{"sin(n*x)^2", "0", "pi", "n integer", "(1/2)*pi", "n != 0"},
		{"sin(m*x)*sin(n*x)", "0", "pi", "m integer; m > 0; n integer; n > 0; m != n", "0", ""},
		{"cos(m*x)*cos(n*x)", "0", "2*pi", "m integer; m > 0; n integer; n > m", "0", ""},
		{"x*sin(n*x)", "-pi", "pi", "n integer; n > 0", "-2*(-1)^n*pi/n", ""},
		{"x^2*cos(n*x)", "-pi", "pi", "n integer; n > 0", "4*(-1)^n*pi/n^2", ""},
		{"x*cos(n*x)^2", "0", "pi", "n integer; n != 0", "", ""},
		{"exp(x)*sin(n*x)", "-pi", "pi", "n integer; n > 0", "", ""},
		{"exp(x)*cos(n*x)", "0", "pi", "n integer; n > 0", "", ""},
		{"sin(n*x)", "0", "pi/2", "n integer; n != 0", "", ""},
		{"cos(x)*cos(n*x)", "0", "pi", "n integer; n > 1", "0", ""},
		{"x*sin(2*n*x)", "0", "pi/2", "n integer; n > 0", "", ""},
		{"1/(x+a)", "0", "1", "a > 1", "log(1 + a) - log(a)", ""},
		{"x", "0", "a", "0 < a < 2", "(1/2)*a^2", ""},
		{"x^n", "0", "1", "n > 1", "1/(n + 1)", ""},
	} {
		withAssumed(t, strings.Split(tc.assume, ";")...)
		report, err := DefiniteIntegrateReport(tc.expr, "x", tc.lower, tc.upper)
		if err != nil {
			t.Errorf("%s assuming %s: %v", tc.expr, tc.assume, err)
			continue
		}
		value, conditions := TidyDisplayString(report.Value), strings.Join(report.Conditions, ", ")
		if tc.want != "" && value != tc.want || conditions != tc.conditions {
			t.Errorf("%s assuming %s = %s for %q, want %s for %q", tc.expr, tc.assume, value, conditions, tc.want, tc.conditions)
		}
		f, answer := sampleParse(t, tc.expr), sampleParse(t, value)
		assume := tc.assume
		if tc.conditions != "" {
			assume += ";" + tc.conditions
		}
		compared := 0
		for _, point := range assumedPoints(t, assume, "x", 6, tc.expr, value, tc.upper) {
			lo, _ := sampleValue(sampleParse(t, tc.lower), point)
			hi := complex(math.Inf(1), 0)
			if !isInfiniteBound(tc.upper) {
				hi, _ = sampleValue(sampleParse(t, tc.upper), point)
			}
			got, ok := sampleValue(answer, point)
			want, okWant := sampleIntegral(f, point, "x", real(lo), real(hi))
			if !ok || !okWant {
				t.Errorf("%s assuming %s: no value at %v", tc.expr, assume, point)
				continue
			}
			if compared++; cmplx.Abs(got-want) > 1e-4*(1+cmplx.Abs(want)) {
				t.Errorf("%s assuming %s: %s is %v at %v, and the integral is %v", tc.expr, assume, value, got, point, want)
			}
		}
		if compared == 0 {
			t.Errorf("%s assuming %s: no point was compared", tc.expr, assume)
		}
	}
}

func TestIteratedIntegralUnderAssumptions(t *testing.T) {
	withAssumed(t, "a > 0", "b > 0")
	report, err := IteratedIntegrateReport("exp(-a*x-b*y)", []IntegrationRange{{"x", "0", "oo"}, {"y", "0", "oo"}})
	if err != nil || report.Value != "1/(a*b)" || len(report.Conditions) > 0 {
		t.Errorf("the product of two exponential integrals: %+v, %v", report, err)
	}
	withAssumed(t, "m integer", "m > 0", "n integer", "n > 0")
	report, err = IteratedIntegrateReport("sin(m*x)*sin(n*y)", []IntegrationRange{{"x", "0", "pi"}, {"y", "0", "pi"}})
	if err != nil || len(report.Conditions) > 0 {
		t.Fatalf("%+v, %v", report, err)
	}
	sampleAssumption(t, "(1-(-1)^m)*(1-(-1)^n)/(m*n)", report.Value, "m integer; m > 0; n integer; n > 0")
}

func TestLimitsUnderAssumptions(t *testing.T) {
	for _, tc := range []struct{ expr, point, dir, assume, want string }{
		{"exp(-a*x)", "oo", "", "a > 0", "0"},
		{"exp(-a*x)", "oo", "", "a < 0", limitPositiveInfinity},
		{"exp(-a*x)", "-oo", "", "a > 0", limitPositiveInfinity},
		{"x^n", "oo", "", "n > 0", limitPositiveInfinity},
		{"x^n", "oo", "", "n < 0", "0"},
		{"x^n", "0", "+", "n > 0", "0"},
		{"a^x", "oo", "", "a > 1", limitPositiveInfinity},
		{"a^x", "-oo", "", "a > 1", "0"},
		{"a^x", "oo", "", "0 < a < 1", "0"},
		{"x^2*exp(-a*x)", "oo", "", "a > 0", "0"},
		{"sqrt(a*x^2+1)/x", "oo", "", "a > 0", "sqrt(a)"},
		{"sqrt(a*x^2+1)/x", "-oo", "", "a > 0", "-sqrt(a)"},
		{"tanh(a*x)", "oo", "", "a > 0", "1"},
		{"tanh(a*x)", "oo", "", "a < 0", "-1"},
		{"arctan(a*x)", "oo", "", "a > 0", "(1/2)*pi"},
		{"1/(x-a)^2", "a", "", "a > 0", limitPositiveInfinity},
		{"abs(x-a)/(x-a)", "a", "", "a > 0", limitDoesNotExist},
		{"(sqrt(x)-sqrt(a))/(x-a)", "a", "", "a > 0", ""},
		{"x^a*log(x)", "0", "+", "a > 0", "0"},
	} {
		withAssumed(t, strings.Split(tc.assume, ";")...)
		got, err := LimitString(tc.expr, "x", tc.point, tc.dir)
		if err != nil || tc.want != "" && got != tc.want {
			t.Errorf("the limit of %s at %s assuming %s = %s, %v, want %s", tc.expr, tc.point, tc.assume, got, err, tc.want)
			continue
		}
		if got == limitDoesNotExist {
			continue
		}
		f, compared := sampleParse(t, tc.expr), 0
		for _, point := range assumedPoints(t, tc.assume, "x", 60, tc.expr) {
			if cmplx.Abs(point["a"]) < 0.4 && cmplx.Abs(point["n"]) < 0.4 || math.Abs(real(point["a"])-1) < 0.2 || strings.Contains(tc.expr, "log") && real(point["a"]) < 1 {
				continue // too slow for the points below
			}
			at := func(step float64) complex128 { // step is large
				switch tc.point {
				case "oo":
					return complex(step, 0)
				case "-oo":
					return complex(-step, 0)
				case "0":
					return complex(1/step, 0)
				}
				return point["a"] + complex(1/step, 0)
			}
			if got == limitPositiveInfinity {
				near, ok := sampleAt(f, point, "x", at(6))
				far, okFar := sampleAt(f, point, "x", at(12))
				if ok && okFar {
					if compared++; real(far) < 1.05*real(near) || imag(far) != 0 {
						t.Errorf("%s assuming %s does not grow at %v: %v, %v", tc.expr, tc.assume, point, near, far)
					}
				}
				continue
			}
			limit, ok := sampleValue(sampleParse(t, got), point)
			near, okNear := sampleAt(f, point, "x", at(50))
			far, okFar := sampleAt(f, point, "x", at(1e4))
			if !ok || !okNear || !okFar {
				continue
			}
			if compared++; cmplx.Abs(far-limit) > 0.2 || cmplx.Abs(far-limit) > cmplx.Abs(near-limit)+1e-9 {
				t.Errorf("%s assuming %s: the limit %s at %v, where the values are %v, %v", tc.expr, tc.assume, got, point, near, far)
			}
		}
		if compared == 0 {
			t.Errorf("%s at %s assuming %s: no point was compared", tc.expr, tc.point, tc.assume)
		}
	}
}

// A limit that needs a sign that was not assumed is declined, and names it.
func TestLimitUnderAssumptionsNeedsNoOtherCondition(t *testing.T) {
	withAssumed(t, "a > 0")
	for _, expr := range []string{"exp(-b*x)", "x^b", "a^x", "x^(a-1)"} {
		if got, err := LimitString(expr, "x", "oo"); err == nil {
			t.Errorf("the limit of %s = %s", expr, got)
		} else if !strings.Contains(err.Error(), "condition") {
			t.Errorf("%s: %v", expr, err)
		}
	}
	// What is assumed about the variable speaks of the symbol outside.
	withAssumed(t, "x > 0")
	if got, err := LimitString("abs(x)/x", "x", "0"); err != nil || got != limitDoesNotExist {
		t.Errorf("abs(x)/x at 0: %s, %v", got, err)
	}
	if got := AssumptionsString(); got != "assumptions = x: real, positive" {
		t.Errorf("after a limit: %s", got)
	}
}

func TestSumConditionsUnderAssumptions(t *testing.T) {
	for _, tc := range []struct{ expr, hi, assume, want string }{
		{"r^k", "oo", "0 < r < 1", ""},
		{"r^k", "oo", "abs(r) < 1", ""},
		{"r^k", "oo", "-1/2 < r < 1/2", ""},
		{"r^k", "oo", "r > 0", "abs(r) < 1"},
		{"r^k", "oo", "", "abs(r) < 1"},
		{"r^k", "n", "r > 1; n integer; n > 0", ""},
		{"r^k", "n", "r != 1; n integer; n > 0", ""},
		{"r^k", "n", "", "r != 1"},
		{"k*r^k", "oo", "0 < r < 1", ""},
	} {
		withAssumed(t, strings.FieldsFunc(tc.assume, func(r rune) bool { return r == ';' })...)
		report, err := SumClosedFormString(tc.expr, "k", "0", tc.hi)
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		open, err := OpenConditions(report.Conditions)
		if got := strings.Join(open, ", "); err != nil || got != tc.want {
			t.Errorf("the sum of %s to %s assuming %q needs %q, %v, want %q", tc.expr, tc.hi, tc.assume, got, err, tc.want)
		}
		if tc.want != "" {
			continue
		}
		term, compared := sampleParse(t, tc.expr), 0
		for _, point := range assumedPoints(t, tc.assume, "k", 40, tc.expr, report.Result) {
			terms := 5000
			if tc.hi == "n" {
				terms = int(real(point["n"])) + 1
			}
			total := complex(0, 0)
			for k := 0; k < terms; k++ {
				if z, ok := sampleAt(term, point, "k", complex(float64(k), 0)); ok {
					total += z
				}
			}
			value, ok := sampleValue(sampleParse(t, report.Result), point)
			if !ok || point["r"] == 0 { // 0^0
				continue
			}
			if compared++; cmplx.Abs(total-value) > 1e-6*(1+cmplx.Abs(total)) {
				t.Errorf("the sum of %s assuming %s: %s is %v at %v, and the sum is %v", tc.expr, tc.assume, report.Result, value, point, total)
			}
		}
		if compared == 0 {
			t.Errorf("%s assuming %s: no point was compared", tc.expr, tc.assume)
		}
	}
	withAssumed(t, "r > 1")
	if open, err := OpenConditions([]string{"abs(r) < 1"}); err == nil {
		t.Errorf("abs(r) < 1 with r > 1: %v", open)
	}
}

func TestOpenConditions(t *testing.T) {
	for _, tc := range []struct{ assume, condition, want string }{
		{"a > 0", "a > 0", ""}, {"a > 0", "a >= 0", ""}, {"a > 0", "a != 0", ""}, {"a > 1", "a > 0", ""},
		{"a >= 0", "a > 0", "a > 0"}, {"a real", "a > 0", "a > 0"}, {"a != 0", "a != 0", ""},
		{"m != n", "n != m", ""}, {"m != n", "m - n != 0", ""}, {"m != n", "m + n != 0", "m + n != 0"},
		{"a > b; b > 0", "a > 0", ""}, {"a < 0", "a > 0", "contradiction"}, {"a = 0", "a != 0", "contradiction"},
		{"a > 0", "b > 0", "b > 0"}, {"0 < a < 1", "abs(a) < 1", ""}, {"a > 0", "no relation", "no relation"},
	} {
		withAssumed(t, strings.Split(tc.assume, ";")...)
		open, err := OpenConditions([]string{tc.condition})
		got := strings.Join(open, ", ")
		if err != nil {
			got = "contradiction"
		}
		if got != tc.want {
			t.Errorf("%s assuming %s: %q, %v, want %q", tc.condition, tc.assume, got, err, tc.want)
		}
	}
}

func TestDSolveUnderAssumptions(t *testing.T) {
	for _, tc := range []struct {
		ode, assume, holds, lacks string
		// p, q with y'' + p*y' + q*y = 0 for the numerical check
		p, q string
	}{
		{"y'' - a*y = 0", "a > 0", "exp(sqrt(a)*t)", "cos", "0", "-a"},
		{"y'' - a*y = 0", "a < 0", "cos(sqrt(-a)*t)", "exp", "0", "-a"},
		{"y'' + a*y = 0", "a < 0", "exp(sqrt(-a)*t)", "cos", "0", "a"},
		{"y'' + w^2*y = 0", "w > 0", "cos(w*t)", "sqrt", "0", "w^2"},
		{"y'' + w^2*y = 0", "w < 0", "cos(", "sqrt", "0", "w^2"},
		{"y'' - (a-1)*y = 0", "a > 1", "exp(sqrt(a - 1)*t)", "cos", "0", "1-a"},
		{"y'' + 2*b*y' + a*y = 0", "b^2 < a", "cos(", "", "2*b", "a"},
		{"y'' + 2*b*y' + a*y = 0", "b^2 > a", "exp(", "cos", "2*b", "a"},
		{"y'' - a*y = 0", "a = 4", "exp(2*t)", "a", "0", "-4"},
	} {
		withAssumed(t, strings.Split(tc.assume, ";")...)
		got, err := DSolveExplicitString(tc.ode, "y", "t", nil)
		if err != nil || len(got.Solutions) != 1 {
			t.Errorf("%s assuming %s: %+v, %v", tc.ode, tc.assume, got, err)
			continue
		}
		s := got.Solutions[0]
		if !strings.Contains(s, tc.holds) || tc.lacks != "" && strings.Contains(s, tc.lacks) {
			t.Errorf("%s assuming %s: %s, want %s and no %s", tc.ode, tc.assume, s, tc.holds, tc.lacks)
		}
		y, compared := sampleParse(t, s), 0
		for _, point := range assumedPoints(t, tc.assume+"; C1 real; C2 real", "t", 20, s, tc.p, tc.q) {
			const h = 1e-3
			below, ok1 := sampleAt(y, point, "t", 0.5-h)
			here, ok2 := sampleAt(y, point, "t", 0.5)
			above, ok3 := sampleAt(y, point, "t", 0.5+h)
			p, ok4 := sampleValue(sampleParse(t, tc.p), point)
			q, ok5 := sampleValue(sampleParse(t, tc.q), point)
			if !(ok1 && ok2 && ok3 && ok4 && ok5) {
				continue
			}
			if math.Abs(imag(here)) > 1e-9*(1+cmplx.Abs(here)) {
				t.Errorf("%s assuming %s: %s is not real at %v", tc.ode, tc.assume, s, point)
			}
			second, first := (above-2*here+below)/(h*h), (above-below)/(2*h)
			if compared++; cmplx.Abs(second+p*first+q*here) > 1e-3*(1+cmplx.Abs(second)+cmplx.Abs(here)+cmplx.Abs(p*first)) {
				t.Errorf("%s assuming %s: %s does not solve it at %v", tc.ode, tc.assume, s, point)
			}
		}
		if compared == 0 {
			t.Errorf("%s assuming %s: no point was compared", tc.ode, tc.assume)
		}
	}
	// Conditions choose the constants of the same basis.
	withAssumed(t, "w > 0")
	got, err := DSolveExplicitString("y'' + w^2*y = 0", "y", "t", []ODECondition{{0, "0", "1"}, {1, "0", "0"}})
	if err != nil || len(got.Solutions) != 1 || got.Solutions[0] != "cos(w*t)" {
		t.Errorf("with conditions: %+v, %v", got, err)
	}
}

func TestRewriteUnderAssumptions(t *testing.T) {
	for _, tc := range []struct{ expr, assume, want string }{
		{"sqrt(a^2)*x", "a > 0", "a*x"},
		{"a*x + 1", "a = 3", "3*x + 1"},
		{"sin(n*pi) + x", "n integer", "x"},
		{"a * x", "a > 0", "a * x"}, // nothing to do: as it was written
		{"f(", "a > 0", "f("},
	} {
		withAssumed(t, tc.assume)
		if got := RewriteUnderAssumptions(tc.expr); got != tc.want {
			t.Errorf("%s assuming %s = %s, want %s", tc.expr, tc.assume, got, tc.want)
		}
	}
	withAssumed(t, "a > x", "x > 0", "b > 0")
	ForgetAssumptions("x")
	if got := AssumptionsString(); strings.Contains(got, "x") {
		t.Errorf("after x was forgotten: %s", got)
	}
}

// The values of the curated families that take symbols to be positive without saying so: under
// assumptions they say it, and are not used where it is false. truth holds for all real symbols.
func TestCuratedFamiliesUnderAssumptions(t *testing.T) {
	const poisson, both = "pi*exp(-abs(a*b))/(2*abs(a))", "pi*(exp(-abs(c*(a+b))) + exp(-abs(c*(a-b))))/(4*abs(c))"
	for _, tc := range []struct{ expr, upper, assume, truth, conditions string }{
		{"cos(b*x)/(x^2+a^2)", "oo", "a > 0; b > 0", poisson, ""},
		{"cos(b*x)/(x^2+a^2)", "oo", "a > 0", poisson, "b > 0"},
		{"cos(b*x)/(x^2+a^2)", "oo", "y > 0", poisson, "b > 0, a > 0"},
		{"cos(b*x)/(x^2+a^2)", "oo", "a > 0; b < 0", poisson, "declined"},
		{"cos(b*x)/(x^2+a^2)", "oo", "a < 0; b > 0", poisson, "declined"},
		{"cos(a*x)*cos(b*x)/(x^2+c^2)", "oo", "a > b; b > 0; c > 0", both, ""},
		{"cos(a*x)*cos(b*x)/(x^2+c^2)", "oo", "0 < a < b; c > 0", both, "declined"},
		{"arctan(a*x)/(x*(x^2+c^2))", "oo", "a > 0; c > 0", "sgn(a)*pi*log(1+abs(a*c))/(2*c^2)", ""},
		{"arctan(a*x)/(x*(x^2+c^2))", "oo", "a < 0; c > 0", "sgn(a)*pi*log(1+abs(a*c))/(2*c^2)", "declined"},
		{"arctan(a*x)/(x*(x^2+c^2))", "oo", "a > 0; c < 0", "sgn(a)*pi*log(1+abs(a*c))/(2*c^2)", "declined"},
		{"sin(a*x^2)", "oo", "a > 1", "sgn(a)*sqrt(pi/(8*abs(a)))", ""},
		{"sin(a*x^2)", "oo", "a < 0", "sgn(a)*sqrt(pi/(8*abs(a)))", "declined"},
		{"cos(a*x^2)", "oo", "a < 0", "sqrt(pi/(8*abs(a)))", "declined"},
	} {
		withAssumed(t, strings.Split(tc.assume, ";")...)
		report, err := DefiniteIntegrateReport(tc.expr, "x", "0", tc.upper)
		if err != nil {
			if tc.conditions != "declined" {
				t.Errorf("%s assuming %s: %v", tc.expr, tc.assume, err)
			}
			continue
		}
		conditions := strings.Join(report.Conditions, ", ")
		if tc.conditions != "declined" && conditions != tc.conditions {
			t.Errorf("%s assuming %s: %s for %q, want %q", tc.expr, tc.assume, report.Value, conditions, tc.conditions)
		}
		assume := strings.Join(append([]string{tc.assume}, report.Conditions...), ";")
		sampleAssumption(t, tc.truth, report.Value, assume)
	}
	// Not for these: a pole on the interval, and a negative exponent.
	for _, tc := range [][3]string{
		{"log(x)/(x^2-2*a*x+1)", "1", "a > 1"}, {"log(1+x)/((1+x)^p*x)", "oo", "p < 0"},
	} {
		withAssumed(t, tc[2])
		if report, err := DefiniteIntegrateReport(tc[0], "x", "0", tc[1]); err == nil && report.Method == DefiniteMethodCuratedFamily {
			t.Errorf("%s assuming %s: %+v", tc[0], tc[2], report)
		}
	}
	// Without an assumption the values are as they were.
	ClearAssumptions()
	report, err := DefiniteIntegrateReport("cos(b*x)/(x^2+a^2)", "x", "0", "oo")
	if err != nil || TidyDisplayString(report.Value) != "pi*exp(-b*a)/(2*a)" || len(report.Conditions) > 0 {
		t.Errorf("without an assumption: %+v, %v", report, err)
	}
}
