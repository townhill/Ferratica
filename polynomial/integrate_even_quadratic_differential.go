package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateEvenQuadraticDifferential descends R(x²) dx/y, y²=a+b*x²,
// to the fixed field of (x,y) -> (-x,-y). With t=x/y we have
// x²=a*t²/(1-b*t²) and dx/y=dt/(1-b*t²). This is a descent of the
// differential, not a rational parametrization of the entire conic.
// No square roots of parameters or changes of the original root sheet are needed.
// The rational image uses Bronstein §5.3's Hermite reduction (page_154.png);
// compare Trager Ch.4 pp.264–267 for the algebraic repeated-pole reduction.
func tryIntegrateEvenQuadraticDifferential(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprHasFreeParameters(expr, variable) || hasNonSqrtCallOfVar(expr, variable) {
		return "", false
	}
	expr, _ = normalizeOddHalfIntegerPowers(expr, variable)
	if !exprContainsSqrtCall(expr) {
		return "", false
	}
	fb := NewFieldBuilder(variable)
	f, err := fb.BuildNormalized(expr)
	if err != nil || f == nil || len(fb.Field.Extensions) != 1 {
		return "", false
	}
	e := fb.Field.Extensions[0]
	if e.Type != ExtensionAlgebraic || e.MinimalPoly == nil || e.MinimalPoly.Degree() != 2 ||
		!coeffAtPolyOverField(e.MinimalPoly, 2).IsOne() || !coeffAtPolyOverField(e.MinimalPoly, 1).IsZero() {
		return "", false
	}
	q := coeffAtPolyOverField(e.MinimalPoly, 0).Neg()
	if polyMVDependsOnVar(q.Den, variable) {
		return "", false
	}
	qp := convertPolyMVToPolyOverField(q.Num, variable)
	if qp.Degree() != 2 || !coeffAtPolyOverField(qp, 1).IsZero() {
		return "", false
	}
	qd := NewRationalFunc(q.Den, polyOne)
	a := coeffAtPolyOverField(qp, 0).Div(qd).Simplify()
	b := coeffAtPolyOverField(qp, 2).Div(qd).Simplify()
	if a.IsZero() || b.IsZero() {
		return "", false
	}
	// Prove the differential is R(x²)/y, rather than assuming parity from
	// its spelling. Reduction uses the original minimal polynomial.
	r, err := ReduceRationalFuncModuloField(f.Mul(NewRationalFunc(NewPolyVar(e.Var), polyOne)), fb.Field)
	if err != nil || r == nil || polyMVDependsOnVar(r.Num, e.Var) || polyMVDependsOnVar(r.Den, e.Var) {
		return "", false
	}
	// Polynomial/branch-point primitives already have direct routes. This
	// route addresses rational coefficients with finite poles.
	if !polyMVDependsOnVar(r.Den, variable) {
		return "", false
	}
	// Origin-only poles already have real Laurent/Euler presentations.
	// Keep those routes instead of replacing real logarithms by complex atan.
	dp := convertPolyMVToPolyOverField(r.Den, variable)
	originOnly := true
	for i := 0; i < dp.Degree(); i++ {
		if !coeffAtPolyOverField(dp, i).IsZero() {
			originOnly = false
			break
		}
	}
	if originOnly {
		return "", false
	}
	t := freshVariableName("__conicT", expr)
	subs := builderConstantDisplaySubs(fb)
	display := func(c *RationalFunc) string { return applyConstantDisplaySubs(c.String(), subs) }
	// Homogenize numerator and denominator separately. Clearing the chart
	// denominator by degree avoids asking a bounded generic simplifier to
	// rediscover arbitrarily high powers of 1-b*t² as common factors.
	chart := fmt.Sprintf("(1-(%s)*%s^2)", display(b), t)
	homogenize := func(p *PolyMV) (string, int, bool) {
		pp := convertPolyMVToPolyOverField(p, variable)
		if pp.Degree()%2 != 0 {
			return "", 0, false
		}
		n := pp.Degree() / 2
		terms := []string{}
		for i := 0; i <= pp.Degree(); i++ {
			c := coeffAtPolyOverField(pp, i)
			if c.IsZero() {
				continue
			}
			if i%2 != 0 {
				return "", 0, false
			}
			terms = append(terms, fmt.Sprintf("(%s)*((%s)*%s^2)^%d*%s^%d", display(c), display(a), t, i/2, chart, n-i/2))
		}
		if len(terms) == 0 {
			return "0", 0, true
		}
		return "(" + strings.Join(terms, "+") + ")", n, true
	}
	num, n, ok := homogenize(r.Num)
	if !ok {
		return "", false
	}
	den, d, ok := homogenize(r.Den)
	if !ok {
		return "", false
	}
	// Recover factors from the original spelling only after proving that
	// they divide the normalized denominator exactly. Keeping these factors
	// lets partial fractions in t² use rational linear poles (Trager A.2).
	if factored, ok := homogenizeEvenQuadraticDenominator(r.Den, expr, variable, t, fb, a, b); ok {
		den = factored
	}
	image, errs := parser.Parse(fmt.Sprintf("%s/%s*%s^(%d)", num, den, chart, d-n-1))
	if len(errs) != 0 {
		return "", false
	}
	primitive, ok := tryIntegrateRationalOverEvenQuadraticPower(image, t)
	if !ok {
		primitive, ok = integrateEvenRationalSplit(image, t)
		if !ok {
			return "", false
		}
	}
	return substituteFreshPrimitiveVariable(primitive, t, fmt.Sprintf("%s/(%s)", variable, fb.FormatWithSubstitution(e.Var)))
}

// homogenizeEvenQuadraticDenominator retains any number of explicit even
// quadratic factors, including repeated/proportional factors and origin poles.
// AST nodes are factor candidates, not mathematical assumptions: exact division
// and reconstruction certify the entire denominator over the shared field.
func homogenizeEvenQuadraticDenominator(den *PolyMV, expr ast.Expr, variable, parameter string, fb *FieldBuilder, a, b *RationalFunc) (string, bool) {
	original := convertPolyMVToPolyOverField(den, variable)
	remaining := original
	product := NewPolyOverFieldConst(rationalOne)
	var factors []string
	subs := builderConstantDisplaySubs(fb)
	display := func(c *RationalFunc) string { return applyConstantDisplaySubs(c.String(), subs) }
	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || remaining.Degree() < 2 {
			return
		}
		if numeratorIsPolynomialInVar(node, variable) {
			candidate, err := fb.BuildNormalized(node)
			if err == nil && candidate != nil && !polyMVDependsOnVar(candidate.Den, variable) {
				q := convertPolyMVToPolyOverField(candidate.Num, variable)
				if q.Degree() == 2 && coeffAtPolyOverField(q, 1).IsZero() {
					q = scalePolyOverField(q, q.LeadingCoeff().Inv())
					multiplicity := 0
					for remaining.Degree() >= 2 {
						quotient, remainder, err := PolyDivide(remaining, q)
						if err != nil || remainder == nil || !remainder.IsZero() {
							break
						}
						remaining = quotient
						product = product.Mul(q)
						multiplicity++
					}
					if multiplicity > 0 {
						q0 := coeffAtPolyOverField(q, 0)
						factors = append(factors, fmt.Sprintf("((%s)*(1-(%s)*%s^2)+(%s)*%s^2)^%d", display(q0), display(b), parameter, display(a), parameter, multiplicity))
					}
				}
			}
		}
		switch n := node.(type) {
		case *ast.BinaryExpr:
			visit(n.Left)
			visit(n.Right)
		case *ast.UnaryExpr:
			visit(n.Expr)
		}
	}
	visit(expr)
	if len(factors) == 0 || remaining.Degree() != 0 || !product.Mul(remaining).Sub(original).IsZero() {
		return "", false
	}
	factors = append(factors, "("+display(remaining.Const)+")")
	return "(" + strings.Join(factors, "*") + ")", true
}
