package polynomial

import (
	"slices"
	"strings"

	"ferratica/ast"
)

// A definite integral by linearity: a constant factor in front, and the terms of a sum one by one.

// DefiniteMethodTerms: the sum of the integrals of the terms of the integrand, each by one of the
// other methods. Every one of them converges.
const DefiniteMethodTerms DefiniteIntegralMethod = "terms"

// definiteTakesTermsFirst reports whether the terms of a sum are integrated one by one before the sum
// as a whole is tried. That is so when they have functions of unrelated arguments, one of them not
// linear, as sin(sqrt(x)) - sin(x^2): no term helps another then, and the field of all of them together
// is much larger than that of each.
func definiteTakesTermsFirst(terms []ast.Expr, variable string) bool {
	if len(terms) < 2 {
		return false
	}
	var curved, all []string
	for _, t := range terms {
		walkCalls(t, func(call *ast.CallExpr) {
			if len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
				return
			}
			text := ast.Format(call.Args[0])
			if !slices.Contains(all, text) {
				all = append(all, text)
			}
			if _, _, linear := affineInSymbol(call.Args[0], variable); !linear && !slices.Contains(curved, text) {
				curved = append(curved, text)
			}
		})
	}
	for _, a := range curved {
		for _, b := range all {
			if a != b && !constantRatio(a, b, variable) {
				return true
			}
		}
	}
	return false
}

// walkCalls visits the function calls of an expression, except the radicals.
func walkCalls(e ast.Expr, visit func(*ast.CallExpr)) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		walkCalls(n.Expr, visit)
	case *ast.BinaryExpr:
		walkCalls(n.Left, visit)
		walkCalls(n.Right, visit)
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name != "sqrt" && n.Callee.Name != "abs" {
			visit(n)
		}
		for _, a := range n.Args {
			walkCalls(a, visit)
		}
	}
}

// constantRatio reports whether a/b does not depend on the variable, as far as cancelling shows.
func constantRatio(a, b, variable string) bool {
	ratio, err := symbolicDiv(a, b)
	if err != nil {
		return false
	}
	e, err := parseStandaloneExpr(ratio)
	return err == nil && !containsVariable(e, variable)
}

// definiteByTerms adds up the integrals of the terms. It answers only when each of them has a finite
// value: 1/x - 1/sin(x) can have an integral where its terms have none.
func definiteByTerms(terms []ast.Expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, bool) {
	tracer.PushSection("Terms")
	defer tracer.PopSection()
	parts := make([]*DefiniteIntegralReport, len(terms))
	for i, t := range terms {
		text := ast.Format(t)
		part, err := definiteIntegrateGiven(text, variable, lower, upper, given, tracer)
		if err != nil || part.Convergence == DefiniteDivergent {
			return nil, false
		}
		tracer.AddStep("The integral of "+text, "One term of the integrand.", part.Value)
		parts[i] = part
	}
	out := joinDefiniteParts(parts, 1)
	out.Method = DefiniteMethodTerms
	v := newDfEnv() // like terms of different parts
	if sum, ok := v.readForm(out.Value); ok {
		if text := v.format(sum); len(text) < len(out.Value) && v.sameValues(sum, out.Value) {
			out.Value = text
		}
	}
	return out, true
}

// definiteWithoutFactor integrates what is left of a product without the factors that do not depend on
// the variable, when the integral of the product was declined: the antiderivative of sin(20*x)^2/2 can
// have a form that is too large to analyse where that of sin(20*x)^2 has not. The product is tried
// first, so that its antiderivative is the one integrate prints.
func definiteWithoutFactor(parsed ast.Expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, bool) {
	factor, rest := pullConstantFactors(parsed, variable)
	if factor == nil || rest == nil || isOneLiteral(factor) {
		return nil, false
	}
	report, err := definiteIntegrateGiven(ast.Format(rest), variable, lower, upper, given, tracer)
	if err != nil || report.Convergence == DefiniteDivergent {
		return nil, false
	}
	times := func(text string) (string, bool) {
		simple, err := SimplifyExactString("(" + ast.Format(factor) + ")*(" + text + ")")
		return simple, err == nil && strings.TrimSpace(simple) != ""
	}
	out := *report
	var ok bool
	if out.Value, ok = times(report.Value); !ok {
		return nil, false
	}
	if report.Antiderivative != "" {
		if out.Antiderivative, ok = times(report.Antiderivative); !ok {
			return nil, false
		}
	}
	tracer.AddStep("Constant factor", "The factor "+ast.Format(factor)+" is taken out of the integral.", out.Value)
	return &out, true
}
