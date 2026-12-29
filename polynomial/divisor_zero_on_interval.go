package polynomial

// Divisors of an answer that are 0 on a half of the real line (Ferratica-55txl).
//
// log(x^2) - 2*log(x) is a constant for the engine: its derivative is 0. Its value is 0 for x > 0 and -2*pi*i for x < 0
// (Corless-Jeffrey 1996, eq. 5, p.29). An answer that divides by it, or a root sum with it as the leading coefficient,
// satisfies DF = f as an identity in the symbol, and it has no value for x > 0, where the integrand has one. The refuter
// samples such an answer at points where it is undefined, skips them, and finds nothing.
//
// So each divisor and logarithm argument with the variable and a many-valued function in it is evaluated at real points
// of either sign. One that is 0 to 200 bits at every point of one sign vanishes there; the answer is withheld unless the
// integrand has such a divisor itself. This is numerical evidence, as in constant_hidden_zero.go: it withholds an answer
// and says nothing about the integral. A divisor that vanishes only on an interval between the points is not found.

import (
	"math/cmplx"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// halfLineDistances are the distances from 0 of the points on either side.
var halfLineDistances = []float64{0.37, 1.43, 2.9, 7.3, 50.5}

// halfLinePoints binds the variable to the samples with the given sign and the other names to positive numbers.
func halfLinePoints(e ast.Expr, variable string, sign float64) []map[string]complex128 {
	points := make([]map[string]complex128, len(halfLineDistances))
	for k, distance := range halfLineDistances {
		points[k] = map[string]complex128{variable: complex(sign*distance, 0)}
		for i, name := range collectFreeParams(e, variable) {
			points[k][name] = complex(0.83+0.61*float64(i)+0.29*float64(k), 0)
		}
	}
	return points
}

// isManyValued reports a function of the variable in e whose branches can cancel: a logarithm, a root, abs, an inverse
// function or a power that is not an integer.
func isManyValued(e ast.Expr, variable string) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if found || !isConstantFunction(n) || !exprMentionsSymbol(n, variable) {
			return n
		}
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil {
			switch strings.ToLower(call.Callee.Name) {
			case "exp", "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch":
				return n
			}
		}
		found = true
		return n
	})
	return found
}

// vanishesOnHalfLine reports that d is 0 to constantZeroBits at every point of the half line.
func vanishesOnHalfLine(d ast.Expr, variable string, sign float64, params []string) bool {
	if !isManyValued(d, variable) {
		return false
	}
	d = independentSymbols(d)
	points := halfLinePoints(d, variable, sign)
	for _, point := range points { // float64 excludes nearly every divisor
		point["i"] = 1i
		v, okV := constantNumericValue(d, point)
		scale, okS := constantErrorScale(d, point)
		delete(point, "i")
		if okV && okS && cmplx.Abs(v) > 1e-9*scale {
			return false
		}
	}
	return zeroVerdictAt(evaluableConstantForm(d), points, params) == afZero
}

// answerUndefinedOnHalfLine reports a divisor or a logarithm argument of the answer parts, or one of the expressions
// divisors, that is 0 on a half of the real line where no divisor of the integrand is. "" if none.
func answerUndefinedOnHalfLine(parts, divisors []ast.Expr, integrand ast.Expr, variable string, params []string) string {
	var all []ast.Expr
	budget := hiddenZeroTotalNodes // as in answerDividesByHiddenZero: it selects what is examined, never a verdict
	collect := func(d ast.Expr) bool {
		if size := afNodeCount(d); size <= hiddenZeroMaxNodes && size <= budget {
			budget -= size
			all = append(all, d)
		}
		return budget <= 0
	}
	for _, d := range divisors {
		collect(d)
	}
	for _, part := range parts {
		visitAnswerDivisors(part, collect)
	}
	for _, side := range []struct {
		name string
		sign float64
	}{{" > 0", 1}, {" < 0", -1}} {
		sign := side.sign
		for _, d := range all {
			if !vanishesOnHalfLine(d, variable, sign, params) {
				continue
			}
			undefined := false
			visitAnswerDivisors(integrand, func(d ast.Expr) bool {
				undefined = vanishesOnHalfLine(d, variable, sign, params)
				return undefined
			})
			if undefined {
				break
			}
			return "it divides by, or takes the logarithm of, " + formatExpr(d) + ", which is 0 for " +
				variable + side.name
		}
	}
	return ""
}

// shippedAnswerUndefinedOnHalfLine is answerUndefinedOnHalfLine for the text that IntegrateExpr ships: the answer with
// its radicals transported to those of the integrand, if there is such a text, because the transport can remove the zero.
func shippedAnswerUndefinedOnHalfLine(formatted, expr string, answer, integrand ast.Expr, variable string, params []string, limits preExactRefuteLimits) string {
	why := answerUndefinedOnHalfLine([]ast.Expr{answer}, nil, integrand, variable, params)
	if why == "" || limits.skipTransport {
		return why
	}
	transported, _, ok := transportAnswerRadicalsToIntegrandCore(formatted, expr, variable, false)
	if !ok {
		return why
	}
	parsed, errs := parser.Parse(transported)
	if len(errs) > 0 || parsed == nil {
		return ""
	}
	return answerUndefinedOnHalfLine([]ast.Expr{parsed}, nil, integrand, variable, params)
}

// rootSumUndefinedAtConstants applies the two tests to an answer with root sums: its terms outside them, their
// coefficients and arguments, and the leading coefficient of each root polynomial, where a zero makes the sum run over
// fewer roots than the formula it was computed with.
func rootSumUndefinedAtConstants(body ast.Expr, blocks []numericRootSumBlock, integrand ast.Expr, variable string, params []string) string {
	names := append([]string{variable}, params...)
	parts, divisors := []ast.Expr{body}, []ast.Expr(nil)
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.coeff, b.arg, b.rootPoly} {
			if part != nil {
				parts = append(parts, part)
			}
		}
		if degree, leading, ok := leadingCoefficientIn(b.rootPoly, b.zVar); ok && degree >= 1 {
			divisors = append(divisors, leading)
		}
	}
	for _, part := range append(append([]ast.Expr(nil), parts...), divisors...) {
		if part == nil {
			continue
		}
		if why := answerHoldsZeroConstantDivisor(part, names); why != "" {
			return why
		}
	}
	for _, leading := range divisors {
		if isConstantOfNumbers(leading) && holdsConstantFunction(leading) {
			if q, ok := rationalValueOfConstant(leading); ok && q.Sign() == 0 {
				return "it sums over the roots of a polynomial with the leading coefficient " + formatExpr(leading) + ", which is 0"
			}
		}
	}
	return answerUndefinedOnHalfLine(parts, divisors, integrand, variable, params)
}
