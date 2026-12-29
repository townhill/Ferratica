package polynomial

import (
	"fmt"
	"math/cmplx"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"ferratica/ast"
)

// The steps of diff (diff_rule_steps.go): what each rule states, that the steps lead to the result of diff,
// and where there are none.

func diffStepsOf(t *testing.T, expr string, variables ...string) (steps []*DiffStep, result string) {
	t.Helper()
	res, err := DiffPartialString(expr, variables)
	if err != nil {
		t.Fatalf("diff %s: %v", expr, err)
	}
	return DiffSteps(expr, variables, res.Text), res.Text
}

func stepExpr(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("a step has the text %q: %v", text, err)
	}
	return e
}

// checkDiffStep reads a step and everything below it from its texts alone, and checks that they are true:
// each result by the central difference of what it is the derivative of, at a point where both have a value.
func checkDiffStep(t *testing.T, s *DiffStep, variable string) {
	t.Helper()
	if s.Rule == DiffRuleSimplify {
		if !sameDerivative(stepExpr(t, s.Of), stepExpr(t, s.Result)) {
			t.Errorf("simplify: %s is not %s", s.Of, s.Result)
		}
		return
	}
	checkDerivativeNumerically(t, s.Of, s.Result, variable)
	if s.Rewritten != "" {
		checkDerivativeNumerically(t, s.Rewritten, s.Result, variable)
	}
	if s.OfLaTeX == "" || s.ResultLaTeX == "" {
		t.Errorf("%s of %s has no LaTeX: %+v", s.Rule, s.Of, s)
	}
	if (s.Rule == DiffRuleChain) != (s.Outer != nil && s.Inner != nil && s.InnerName != "") {
		t.Errorf("%s of %s: outer %v, inner %v", s.Rule, s.Of, s.Outer, s.Inner)
	}
	if s.Outer != nil {
		checkDerivativeNumerically(t, s.Outer.Function, s.Outer.Derivative, s.InnerName)
		composed := substituteSymbolAST(stepExpr(t, s.Outer.Function), s.InnerName, stepExpr(t, s.Inner.Function))
		if !sameDerivative(composed, stepExpr(t, s.Of)) {
			t.Errorf("%s at %s = %s is not %s", s.Outer.Function, s.InnerName, s.Inner.Function, s.Of)
		}
		if s.Children[0].Of != s.Inner.Function || s.Children[0].Result != s.Inner.Derivative {
			t.Errorf("chain of %s: the child %s is not the inner function %s", s.Of, s.Children[0].Of, s.Inner.Function)
		}
	}
	for _, c := range s.Children {
		checkDiffStep(t, c, variable)
	}
}

func checkDerivativeNumerically(t *testing.T, function, derivative, variable string) {
	t.Helper()
	f, err := NewAnswerEvaluator(function, "")
	if err != nil {
		t.Fatalf("%s: %v", function, err)
	}
	d, err := NewAnswerEvaluator(derivative, "")
	if err != nil {
		t.Fatalf("%s: %v", derivative, err)
	}
	f.EvaluateSteps() // abs
	d.EvaluateSteps()
	const h = 1e-5
	compared := 0
	for _, x := range []float64{0.83, 1.37, 2.21, 0.31, -0.71} {
		point := func(at float64) map[string]complex128 {
			p := map[string]complex128{"x": 0.9, "y": 1.3, "u": 0.7, "v": 1.1, "w": 0.6, "a": 1.7, "b": 0.8, "n": 2.3}
			p[variable] = complex(at, 0)
			return p
		}
		low, okLow := answerComplex(f.Eval(point(x - h)))
		high, okHigh := answerComplex(f.Eval(point(x + h)))
		want, ok := answerComplex(d.Eval(point(x)))
		if !okLow || !okHigh || !ok {
			continue
		}
		slope := (high - low) / complex(2*h, 0)
		size := 1 + cmplx.Abs(want) + cmplx.Abs(high)
		if size > 1e6 {
			continue // the difference quotient has no digits left
		}
		if cmplx.Abs(slope-want) > 1e-3*size {
			t.Errorf("d/d%s %s at %v is %v, and %s is %v", variable, function, x, slope, derivative, want)
			return
		}
		compared++
	}
	if compared == 0 {
		t.Errorf("d/d%s %s = %s was not compared", variable, function, derivative)
	}
}

func answerComplex(v AnswerValue) (complex128, bool) {
	if v.Err != "" || v.Re == nil || v.Im == nil {
		return 0, false
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im), true
}

// outline is the rules of a step, with those of its children in parentheses.
func outline(s *DiffStep) string {
	if len(s.Children) == 0 {
		return s.Rule
	}
	inner := make([]string, len(s.Children))
	for i, c := range s.Children {
		inner[i] = outline(c)
	}
	return s.Rule + "(" + strings.Join(inner, " ") + ")"
}

func TestDiffStepsRules(t *testing.T) {
	for expr, want := range map[string]string{
		"7": "constant", "a*sin(b)+n": "constant", "x": "variable",
		"3*x": "constant_factor(variable)", "-x": "constant_factor(variable)", "x/a": "constant_factor(variable)",
		"2*x*a/3":                  "constant_factor(variable)",
		"x^2 + 5 - a + sin(x) + b": "sum(power constant table)",
		"x - (x^2 - 3)":            "sum(variable power constant)",
		"x*sin(x)":                 "product(variable table)",
		"2*x*sin(x)":               "constant_factor(product(variable table))",
		"x*sin(x)*exp(x)":          "product(variable table exponential)",
		"sin(x)/x":                 "quotient(table variable)",
		"1/(x+1)":                  "quotient(constant sum(variable constant))",
		"x^5":                      "power", "x^a": "power", "x^(-1/2)": "power", "1/x": "quotient(constant variable)",
		"exp(x)": "exponential", "2^x": "exponential", "e^x": "exponential", "a^x": "exponential",
		"sin(x^3)": "chain(power)", "(x+1)^4": "chain(sum(variable constant))", "exp(-x^2)": "chain(constant_factor(power))",
		"2^(3*x)": "chain(constant_factor(variable))", "sqrt(x+1)": "chain(sum(variable constant))", "sqrt(x)": "table",
		"sin(cos(x^2))": "chain(chain(power))", "x^x": "chain(product(variable table))", "cbrt(x)": "power",
		"cbrt(x^2+1)": "chain(sum(power constant))", "log(x)": "table", "besselj(0, x)": "table", "erf(2*x)": "chain(constant_factor(variable))",
		"abs(x)": "table", "abs(x^2-1)": "chain(sum(power constant))",
		"piecewise(x^2, x < 0, sin(x)*x)":      "cases(power product(table variable))",
		"piecewise(x^2, x < 0, 1-x, x < 2, 5)": "cases(power sum(constant variable) constant)",
		"max(x, 1)":                            "cases(variable constant)",
		"x^2*sin(x^3)":                         "product(power chain(power))",
	} {
		steps, result := diffStepsOf(t, expr, "x")
		if len(steps) != 1 {
			t.Errorf("%s: %d entries, want one", expr, len(steps))
			continue
		}
		if got := outline(steps[0]); got != want {
			t.Errorf("%s: %s, want %s", expr, got, want)
		}
		if steps[0].Result != result || steps[0].Variable != "x" {
			t.Errorf("%s: the steps lead to %s (%s), diff gives %s", expr, steps[0].Result, steps[0].Variable, result)
		}
		if steps[0].Rule != DiffRuleCases {
			checkDiffStep(t, steps[0], "x")
			continue
		}
		for _, c := range steps[0].Children {
			checkDiffStep(t, c, "x")
		}
	}
}

func TestDiffStepsFields(t *testing.T) {
	steps, _ := diffStepsOf(t, "u*sin(3*x)", "x")
	s := steps[0]
	if s.Factor != "u" || s.FactorLaTeX != "u" {
		t.Errorf("the factor is %q", s.Factor)
	}
	chain := s.Children[0]
	if chain.InnerName != "v" || chain.Outer.Function != "sin(v)" || chain.Outer.Derivative != "cos(v)" || chain.Inner.Function != "3*x" || chain.Inner.Derivative != "3" {
		t.Errorf("chain beside the symbol u: %s, %+v, %+v", chain.InnerName, chain.Outer, chain.Inner)
	}
	if steps, _ = diffStepsOf(t, "x^x", "x"); steps[0].Rewritten != "exp(x*log(x))" {
		t.Errorf("x^x was rewritten as %q", steps[0].Rewritten)
	}
	steps, _ = diffStepsOf(t, "piecewise(x^2, x < 0, x)", "x")
	if c := steps[0].Children; c[0].Condition != "x < 0" || c[1].Condition != "" {
		t.Errorf("conditions %q and %q", c[0].Condition, c[1].Condition)
	}
}

// Without steps: where diff used no such rules.
func TestDiffStepsAbsent(t *testing.T) {
	for _, expr := range []string{
		"f(x)", "x + f(x)", "f(a)*x", "floor(x)", "x*frac(x)", "sign(x)", "heaviside(x)*x", "abs(log(x))", "re(x+i)",
		"x*max(x,1)", "x*piecewise(x, x < 0, 1)", "piecewise(f(x), x < 0, 1)", "[x, x^2]", "[[x, 1], [2, x]]",
	} {
		if steps, _ := diffStepsOf(t, expr, "x"); steps != nil {
			t.Errorf("%s has the steps\n%s", expr, RenderDiffSteps(steps))
		}
	}
	if steps, _ := diffStepsOf(t, "piecewise(x*y, x < 0, y)", "x", "y"); steps != nil {
		t.Errorf("cases in two variables have the steps\n%s", RenderDiffSteps(steps))
	}
	if steps := DiffSteps("x^2", []string{"x"}, "3*x"); steps != nil {
		t.Errorf("a result that is not that of diff has steps\n%s", RenderDiffSteps(steps))
	}
	var many strings.Builder
	for i := range diffStepsMaxNodes {
		fmt.Fprintf(&many, "+x^%d", i+2)
	}
	if steps := DiffSteps(many.String()[1:], []string{"x"}, ""); steps != nil {
		t.Error("an expression past the bound has steps")
	}
}

// Several variables: an entry for each derivative in the order given, with a last form that is diff's.
func TestDiffStepsInSeveralVariables(t *testing.T) {
	for _, c := range []struct {
		expr      string
		variables []string
	}{
		{"exp(x*y)*sin(y)", []string{"x", "x", "y"}}, {"exp(x*y)*sin(y)", []string{"y", "x"}},
		{"x^3*y^2", []string{"y", "x", "x"}}, {"sin(x)", []string{"x", "x", "x", "x"}}, {"x^2", []string{"x", "x", "x", "x"}},
		{"sqrt(x^2+y^2)", []string{"x", "y"}}, {"x/y", []string{"y", "y"}},
	} {
		steps, result := diffStepsOf(t, c.expr, c.variables...)
		var order []string
		before := ""
		for _, s := range steps {
			checkDiffStep(t, s, s.Variable)
			if s.Rule != DiffRuleSimplify {
				order = append(order, s.Variable)
			}
			if before != "" && s.Of != before && !sameDerivative(stepExpr(t, s.Of), stepExpr(t, before)) {
				t.Errorf("%s: after %s comes the derivative of %s", c.expr, before, s.Of)
			}
			before = s.Result
		}
		if !slices.Equal(order, c.variables) {
			t.Errorf("%s: derivatives in %v, want %v", c.expr, order, c.variables)
		}
		if before != result {
			t.Errorf("%s in %v: the steps lead to %s, diff gives %s", c.expr, c.variables, before, result)
		}
	}
}

// randomExpression is an expression in x with a, b and numbers in it.
func randomExpression(r *rand.Rand, depth int) string {
	if depth == 0 {
		return []string{"x", "x", "x", "a", "b", "2", "3", "1/2", "x^2", "x^3"}[r.IntN(10)]
	}
	sub := func() string { return randomExpression(r, depth-1) }
	switch r.IntN(9) {
	case 0, 1:
		return "(" + sub() + " + " + sub() + ")"
	case 2:
		return "(" + sub() + " - " + sub() + ")"
	case 3, 4:
		return sub() + "*" + sub()
	case 5:
		return "(" + sub() + ")/(" + sub() + " + 5)"
	case 6:
		return "(" + sub() + ")^" + []string{"2", "3", "(-1)", "(1/2)", "a"}[r.IntN(5)]
	case 7:
		return "(-" + sub() + ")"
	}
	return []string{"sin", "cos", "tan", "exp", "log", "sqrt", "arctan", "tanh", "erf", "cbrt"}[r.IntN(10)] + "(" + sub() + ")"
}

// Every random expression that diff answers has steps, they are true, and they lead to its result.
func TestDiffStepsOfRandomExpressions(t *testing.T) {
	const count, parts = 200, 4
	for part := range parts {
		t.Run(fmt.Sprint(part), func(t *testing.T) {
			t.Parallel()
			r := rand.New(rand.NewPCG(27, uint64(part)))
			for done := 0; done < count/parts; {
				expr := randomExpression(r, 1+r.IntN(3))
				res, err := DiffPartialString(expr, []string{"x"})
				if err != nil {
					continue // undefined, such as a power of 0
				}
				done++
				steps := DiffSteps(expr, []string{"x"}, res.Text)
				if len(steps) != 1 {
					t.Errorf("%s has no steps to %s", expr, res.Text)
					continue
				}
				if steps[0].Result != res.Text {
					t.Errorf("%s: the steps lead to %s, diff gives %s", expr, steps[0].Result, res.Text)
				}
				checkDiffStep(t, steps[0], "x")
			}
		})
	}
}
