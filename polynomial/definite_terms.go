package polynomial

import (
	"math/big"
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
// is much larger than that of each. The same goes for sin and cos of linear arguments that are far apart
// (circularArgumentsApart).
func definiteTakesTermsFirst(terms []ast.Expr, variable string) bool {
	if len(terms) < 2 {
		return false
	}
	if circularArgumentsApart(terms, variable) {
		return true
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

// circularArgumentsApart reports whether the terms have sin and cos of linear arguments that no small
// field holds together: sin(9*x)^2 + cos(16*x)^2, where a common tangent has the degree of the largest
// multiple (trigPolynomialSmallHarmonic is the most that is still quick), or sin(2*x+1)^2 + cos(3*x)^2,
// where the constant 1 brings tangents of its own. A sum that is a polynomial in x and in sin and cos of
// rational multiples of x stays whole: integrate takes its frequencies one by one.
func circularArgumentsApart(terms []ast.Expr, variable string) bool {
	if _, ok := readTrigSum(sumTerms(terms), variable); ok {
		return false
	}
	var texts []string
	for _, t := range terms {
		walkCalls(t, func(call *ast.CallExpr) {
			if len(call.Args) != 1 || (call.Callee.Name != "sin" && call.Callee.Name != "cos") || !containsVariable(call.Args[0], variable) {
				return
			}
			if _, _, linear := affineInSymbol(call.Args[0], variable); !linear {
				return
			}
			if text := ast.Format(call.Args[0]); !slices.Contains(texts, text) {
				texts = append(texts, text)
			}
		})
	}
	if len(texts) < 2 {
		return false
	}
	shape := trigPolynomialShape{multiples: []*big.Rat{big.NewRat(1, 1)}}
	for _, a := range texts[1:] {
		ratio, err := symbolicDiv(a, texts[0])
		if err != nil {
			return false
		}
		e, err := parseStandaloneExpr(ratio)
		if err != nil {
			return false
		}
		if containsVariable(e, variable) {
			return true
		}
		if c, ok := extractNumericConstant(e); ok && c.Sign() != 0 {
			shape.multiples = append(shape.multiples, new(big.Rat).Abs(c))
		}
	}
	return shape.spread() > trigPolynomialSmallHarmonic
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
	if out.Convergence == "" && circularArgumentsApart(terms, variable) {
		if primitive, value, ok := definiteTermsAtEnds(terms, parts, variable, lower, upper, out.Value); ok {
			out.Value, out.Antiderivative, out.Method = value, primitive, DefiniteMethodFTCLimits
			return out, true
		}
	}
	v := newDfEnv() // like terms of different parts
	if sum, ok := v.readForm(out.Value); ok {
		if text := v.format(sum); len(text) < len(out.Value) && v.sameValues(sum, out.Value) {
			out.Value = text
		}
	}
	return out, true
}

// definiteTermsAtEnds is the sum as F(upper) - F(lower) for the sum F of the antiderivatives of the terms. The report
// is written as that of a sum that is taken as a whole (definiteByPieces): F as it is printed, and the value from the
// lower bound first. ok is false when a term has no antiderivative, or when the value differs from the given one.
func definiteTermsAtEnds(terms []ast.Expr, parts []*DefiniteIntegralReport, variable, lower, upper, value string) (primitive, atEnds string, ok bool) {
	sum := make([]string, len(parts))
	for i, p := range parts {
		text := p.Antiderivative
		if text == "" { // the value came from a formula for the definite integral
			found := definitePrimitive(ast.Format(terms[i]), variable)
			if !found.ok || !found.verified {
				return "", "", false
			}
			text = found.text
		}
		sum[i] = "(" + text + ")"
	}
	whole := newDfEnv()
	F, ok := whole.readForm(strings.Join(sum, "+"))
	if !ok {
		return "", "", false
	}
	primitive = whole.format(F)
	v := newDfEnv()
	F, okF := v.readForm(primitive)
	a, okA := v.readForm(lower)
	b, okB := v.readForm(upper)
	if !okF || !okA || !okB {
		return "", "", false
	}
	_, ok = dfTry(func() {
		if total := v.add(v.neg(v.substitute(F, variable, a)), v.substitute(F, variable, b)); v.sameValues(total, value) {
			atEnds = v.format(total)
		}
	})
	return primitive, atEnds, ok && atEnds != ""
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
