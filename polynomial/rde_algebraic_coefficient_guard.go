package polynomial

import (
	"errors"
	"fmt"
	"sort"
)

// Risch differential equations whose coefficient field is an algebraic function field.
//
// Bronstein, Symbolic Integration I, Ch. 6 (p.181): "We only study equation (6.1) in the
// transcendental case, i.e. when K is a simple monomial extension of a differential subfield
// k", and Definition 3.4.1 (p.91) makes a monomial t TRANSCENDENTAL over k with Dt in k[t].
// The §6.6 cancellation cases (PolyRischDECancelPrim p.212, PolyRischDECancelExp p.213) recurse
// into "a Risch differential equation in k", so the recursion is only specified when k is
// itself a tower of monomials over the constants (§5.2 p.134; p.135 excludes algebraic
// generators, and p.214 states that an RDE in a nonconstant algebraic extension has no
// algorithm in the book). Trager's thesis integrates elements of K(x,y) but gives no RDE over
// K(x,y); its Appendix A (p.290) requires the radicand to depend on the top monomial.
//
// Measured consequence of ignoring this (Ferratica-cgs9b): for
// (a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(1/2) with symbolic p, q the coefficient equation
// Ds + (b + Dt/t)s = 1/y, y^2 = e*x, was handed to the rational solver with x as the monomial
// and y as a coefficient symbol. x is not transcendental over K(y) (x = y^2/e), y^2 = e*x is
// never reduced in that representation, and the second SPDE level produced a Bezout
// coefficient of 366,522 characters whose division ran for seven hours and 20 TB.
//
// The ONE sound in-core route for such an equation is the one RischDEGeneral already has for
// an algebraic TOP generator: with y = u + v*theta the equation splits into equations over the
// field below (rischDEQuadratic / rischDEAlgebraicGeneral). RischDEInKRecursiveWithField now
// descends to the smallest subfield containing b and c and solves over ITS top generator, so an
// algebraic generator reaches that branch. Whenever the solve would instead run Chapter 6 with
// the base variable over a coefficient field that still contains an algebraic function
// generator, the solver returns errRischDEAlgebraicCoefficientField. That error is a
// "not handled" signal (CLAUDE.md: declining is not a proof): the cancellation cases propagate
// it instead of falling back to a division or reporting "no solution", so it surfaces as an
// integration error rather than as a non-elementary verdict.

// errRischDEAlgebraicCoefficientField reports a Risch DE recursion that would have to run the
// transcendental Chapter 6 machinery over an algebraic function field. Callers must propagate it
// (errors.Is) and must never convert it into a "no solution" result.
var errRischDEAlgebraicCoefficientField = errors.New(
	"Risch differential equation over an algebraic function field is not handled: Bronstein Ch.6 (p.181) requires k(t) with t a monomial over k, and the coefficient field here contains an algebraic function generator")

// isAlgebraicFunctionGenerator reports whether v is an algebraic FUNCTION generator: an
// ExtensionAlgebraic entry of field with a nonzero derivative, or (when field does not know v)
// a variable of D whose derivative has v in its denominator. The latter is decisive because a
// monomial t has Dt in k[t] (Definition 3.4.1), so a derivative with t in its denominator cannot
// be a monomial's. Algebraic CONSTANTS (D = 0) are not function generators.
func isAlgebraicFunctionGenerator(v string, D *DiffOperator, field *DifferentialField) bool {
	if v == "" {
		return false
	}
	if field != nil {
		if v == field.BaseVar {
			return false
		}
		if ext := field.GetExtension(v); ext != nil {
			return ext.Type == ExtensionAlgebraic && ext.Deriv != nil && !ext.Deriv.IsZero()
		}
	}
	if D != nil && D.VarDeriv != nil {
		if D.ConstantVars != nil && D.ConstantVars[v] {
			return false
		}
		if dv, ok := D.VarDeriv[v]; ok && dv != nil && !dv.IsZero() && dv.Den != nil && polyMVDependsOnVar(dv.Den, v) {
			return true
		}
	}
	return false
}

// algebraicFunctionGeneratorMentioned returns the first (sorted) algebraic function generator
// that b or c depends on, or "" when there is none.
func algebraicFunctionGeneratorMentioned(b, c *RationalFunc, D *DiffOperator, field *DifferentialField) string {
	var vars []string
	seen := map[string]bool{}
	add := func(v string) {
		if v == "" || seen[v] {
			return
		}
		seen[v] = true
		vars = append(vars, v)
	}
	if field != nil {
		for _, ext := range field.Extensions {
			if ext != nil {
				add(ext.Var)
			}
		}
	}
	if D != nil && D.VarDeriv != nil {
		for v := range D.VarDeriv {
			add(v)
		}
	}
	sort.Strings(vars)
	for _, v := range vars {
		if !isAlgebraicFunctionGenerator(v, D, field) {
			continue
		}
		if (b != nil && rationalFuncDependsOnVar(b, v)) || (c != nil && rationalFuncDependsOnVar(c, v)) {
			return v
		}
	}
	return ""
}

// rdeAlgebraicCoefficientFieldError wraps the sentinel with the offending generator and the
// equation, keeping errors.Is(err, errRischDEAlgebraicCoefficientField) true.
func rdeAlgebraicCoefficientFieldError(where, gen string, b, c *RationalFunc) error {
	return fmt.Errorf("%w (%s: generator %s in Dy + (%v)y = %v)", errRischDEAlgebraicCoefficientField, where, gen, b, c)
}

// descendRDECoefficientField drops every top generator of field that neither b nor c mentions
// (Bronstein p.212/p.213: the coefficient equation is posed in the smallest field containing
// its coefficients; a generator absent from b and c cannot appear in the unique solution of a
// non-degenerate equation, and RischDEGeneral verifies every accepted solution in the full
// derivation). It stops at a generator with zero derivative (an algebraic constant kept as an
// extension), which the existing solver handles over the base variable. It returns the
// subfield and the variable to solve over: the subfield's top generator, or the base variable
// when no non-constant generator remains.
func descendRDECoefficientField(b, c *RationalFunc, field *DifferentialField) (*DifferentialField, string) {
	for field != nil && len(field.Extensions) > 0 {
		top := field.GetTopVariable()
		topExt := field.GetTopExtension()
		isConst := topExt == nil || topExt.Deriv == nil || topExt.Deriv.IsZero()
		if isConst {
			return field, field.BaseVar
		}
		if (b != nil && rationalFuncDependsOnVar(b, top)) || (c != nil && rationalFuncDependsOnVar(c, top)) {
			return field, top
		}
		sub := field.GetSubField()
		if sub == nil {
			break
		}
		field = sub
	}
	if field == nil {
		return nil, ""
	}
	return field, field.BaseVar
}
