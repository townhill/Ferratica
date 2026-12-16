package polynomial

import (
	"testing"

	"ferratica/ast"
)

// Ferratica-g9bqr: sqrt(c*Q^2) is lambda*Q with lambda = 1 or -1 on the real line. Where a degree of the image drops
// at one of the two values, the antiderivative for a generic lambda may have no vanishing denominator and still be wrong.

// checkBetweenRealRoots requires D(answer) = integrand between any two neighbouring real roots of the factors and beyond the
// outermost ones, also for an answer with a root sum.
func checkBetweenRealRoots(t *testing.T, expr, answer string, factors []string, binding map[string]complex128) {
	t.Helper()
	intervals := realLineSamples(parseAll(t, factors), "x", binding)
	if len(intervals) == 0 {
		t.Fatalf("%s: no intervals for %v", expr, factors)
	}
	for _, interval := range intervals {
		if answerHasRootSum(answer) {
			if hasValue, refuted := rootSumOn(answer, numericComponentsParse(t, expr), "x", binding, interval); !hasValue || refuted {
				t.Errorf("%s near x=%v, %v: value %v, refuted %v: %s", expr, interval[1], binding, hasValue, refuted, answer)
			}
			continue
		}
		for _, x := range interval {
			v, err := verifyByComplexADAtRealAxis(answer, expr, "x", binding, []complex128{complex(x, 0)})
			if err != nil || v.checked != 1 || v.worst > 1e-6 {
				t.Errorf("%s at x=%v, %v: checked %d, worst %g, %v: %s", expr, x, binding, v.checked, v.worst, err, answer)
				break
			}
		}
	}
}

func TestDegreeDropAtASignIsIntegratedOnEveryInterval(t *testing.T) {
	for _, c := range []struct {
		expr    string
		factors []string
		params  []string
	}{
		{"1/(2+x^2+x*sqrt((x+1)^2))", []string{"x+1"}, nil},
		{"1/(2+x^2+x*sqrt((x+sqrt(2))^2))", []string{"x+sqrt(2)"}, nil},
		{"1/(2+x^2+sqrt((x+1)^2)*sqrt((x-2)^2))", []string{"x+1", "x-2"}, nil},
		{"1/(2+x^2+sqrt((x+sqrt(2))^2)*sqrt((x-sqrt(3))^2))", []string{"x+sqrt(2)", "x-sqrt(3)"}, nil},
		{"1/(2+x^2+sqrt((x-13*sqrt(2))^2)*sqrt((x-2*sqrt(3))^2))", []string{"x-13*sqrt(2)", "x-2*sqrt(3)"}, nil},
		// 2-sqrt(2)^2 is a zero under a square root of the answer for free constants.
		{"1/(2+x^2+sqrt((x+sqrt(2))^2)*sqrt((x-sqrt(2))^2))", []string{"x+sqrt(2)", "x-sqrt(2)"}, nil},
		{"1/(2+x^2+sqrt((x+sqrt(2))^2*(x-sqrt(3))^2))", []string{"x+sqrt(2)", "x-sqrt(3)"}, nil},
		{"1/(x+sqrt((x+sqrt(2))^2*(x+sqrt(3))^2*(x-sqrt(5))^2))", []string{"x+sqrt(2)", "x+sqrt(3)", "x-sqrt(5)"}, nil},
		{"1/(x^3+2+x^2*sqrt((x+sqrt(2))^2))", []string{"x+sqrt(2)"}, nil},
		// The answer of a component is a sum over the roots of a quadratic with parameters.
		{"1/(1+x^2+x*sqrt((x+a)^2))", []string{"x+a"}, []string{"a"}},
		{"1/(b+x^2+x*sqrt((x+a)^2))", []string{"x+a"}, []string{"a", "b"}},
		{"1/(3+x^2+sqrt((x-a)^2)*sqrt((x+13*sqrt(3))^2))", []string{"x-a", "x+13*sqrt(3)"}, []string{"a"}},
	} {
		t.Run(c.expr, func(t *testing.T) {
			out := g9bqrIntegrateWithParams(t, c.expr, c.params)
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("status %s, %s: %s", out.Status, out.Semantics, out.Formatted)
			}
			if c.params == nil {
				checkBetweenRealRoots(t, c.expr, out.Formatted, c.factors, nil)
				return
			}
			for _, binding := range []map[string]complex128{{"a": 1.7, "b": 2.3}, {"a": -0.6, "b": 3.1}} {
				checkBetweenRealRoots(t, c.expr, out.Formatted, c.factors, binding)
			}
		})
	}
}

// A radical of another index has no component route, and neither has a component with a root sum of degree above 2. The
// constant-ratio answer is then checked between the real roots of Q and dropped when it is wrong or undefined on one interval.
func TestDegreeDropWithoutASplitIsNoSuccess(t *testing.T) {
	for _, expr := range []string{
		"1/(3+x^4+x^2*sqrt((x-sqrt(2))^2)*sqrt((x+13*sqrt(3))^2))", // a term 0*log(0) between the roots
		"1/(2+x^2-x*((x+1)^3)^(1/3))",
		"1/(2+x^2-x*((x+13*sqrt(2))^3)^(1/3))",
		"1/(2+x^2+x*((x+sqrt(2))^4)^(1/4))",
	} {
		out := g9bqrIntegrateWithParams(t, expr, nil)
		if out.Status == IntegrationStatusNonElementary {
			t.Errorf("%s: %s", expr, out.Formatted)
		}
		if out.Status == IntegrationStatusSuccess {
			checkBetweenRealRoots(t, expr, out.Formatted, []string{"x+1", "x+sqrt(2)", "x-sqrt(2)", "x+13*sqrt(2)"}, nil)
		}
	}
}

func TestRefutedBetweenRealRoots(t *testing.T) {
	const quintic = "x^5+x^2+1"
	const rootSum = "Σ_{z: z^5 + z^2 + 1 = 0} (1/(5*z^4 + 2*z))*log(x - z)" // an antiderivative of 1/quintic
	for _, c := range []struct {
		name, expr, answer string
		factors            []string
		refuted            bool
	}{
		{"right on both sides", "sqrt((x-40)^2)", "(x-40)*sqrt((x-40)^2)/2", []string{"x-40"}, false},
		{"wrong beyond 40", "sqrt((x-40)^2)", "-(x-40)^2/2", []string{"x-40"}, true},
		{"wrong on the middle interval", "sqrt((x-30)^2*(x-40)^2)", "x^3/3-35*x^2+1200*x", []string{"(x-30)*(x-40)"}, true},
		{"undefined beyond 40", "1/(x-sqrt((x-40)^2))", "log(2*x-40)/(1+sqrt((x-40)^2)/(x-40))", []string{"x-40"}, true},
		{"undefined where the integrand is", "1/(x-40+sqrt((x-40)^2))", "log(x-40)/(1+sqrt((x-40)^2)/(x-40))", []string{"x-40"}, false},
		{"no real root", "1/(x^2+1)", "x", []string{"x^2+1"}, false},
		{"root sum, right", "1/(" + quintic + ")", rootSum, []string{"x-40"}, false},
		{"root sum, right below 40 only", "sqrt((x-40)^2)/((40-x)*(" + quintic + "))", rootSum, []string{"x-40"}, true},
		{"root sum, log(0) beyond 40", "1/(" + quintic + ")+1/(x-sqrt((x-40)^2))",
			rootSum + "+log(2*x-40)/(1+sqrt((x-40)^2)/(x-40))", []string{"x-40"}, true},
	} {
		why := refutedBetweenRealRoots(c.answer, c.expr, numericComponentsParse(t, c.expr), "x", parseAll(t, c.factors))
		if (why != "") != c.refuted {
			t.Errorf("%s: %q, want refuted=%v", c.name, why, c.refuted)
		}
	}
}

func parseAll(t *testing.T, texts []string) []ast.Expr {
	t.Helper()
	var parsed []ast.Expr
	for _, text := range texts {
		parsed = append(parsed, numericComponentsParse(t, text))
	}
	return parsed
}

// The answer for free constants is an identity in them. It is not taken when the constants make it degenerate.
func TestComponentAnswerForFreeConstants(t *testing.T) {
	root := func(text string) ast.Expr { return numericComponentsParse(t, text) }
	for _, c := range []struct {
		free, component string
		values          map[string]ast.Expr
		ok              bool
	}{
		{"1/(2*x+kq1)", "1/(2*x+sqrt(2))", map[string]ast.Expr{"kq1": root("sqrt(2)")}, true},
		{"sqrt(x^2+1)/(x+kq1)", "sqrt(x^2+1)/(x+sqrt(2))", map[string]ast.Expr{"kq1": root("sqrt(2)")}, true},
		{"1/(1+(kq1^2-2)*x)", "1/(1+(sqrt(2)^2-2)*x)", map[string]ast.Expr{"kq1": root("sqrt(2)")}, false}, // log(1+c*x)/c, c = 0
		{"1/(2+x^2-(x+kq1)*(x-kq1))", "1/(2+x^2-(x+sqrt(2))*(x-sqrt(2)))", map[string]ast.Expr{"kq1": root("sqrt(2)")}, true},
		{"exp(-x^2)*(x+kq1)", "exp(-x^2)*(x+sqrt(2))", map[string]ast.Expr{"kq1": root("sqrt(2)")}, false}, // not elementary
		{"1/(2*x+1)", "1/(2*x+1)", nil, false},
	} {
		got, _, ok := componentAnswerForFreeConstants(root(c.free), c.component, "x", c.values, nil, DefaultIntegrateOptions(), nil)
		if ok != c.ok {
			t.Errorf("%s: %q, %v, want %v", c.component, got, ok, c.ok)
			continue
		}
		if ok && !radicalTransportVerifies(got, c.component, "x", radicalTransportBindings(nil)) {
			t.Errorf("%s: %s is not verified", c.component, got)
		}
	}
}
