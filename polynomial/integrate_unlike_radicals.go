package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Radicals of different radicands: 1/(sqrt(x+1)+cbrt(x+2)).
//
// The field C(x, y1, y2), y1^2 = x+1, y2^3 = x+2, has degree 6 over C(x). A primitive element of it has a
// minimal polynomial with large coefficients, and Trager's algorithm on that curve did not return in minutes
// on d/dx log(sqrt(x+1)+cbrt(x+2)). But C(x, y1) = C(y1): with y1^n = L = alpha*x + beta,
//
//	x = (y1^n - beta)/alpha,    dx = n*y1^(n-1)/alpha dy1,
//
// so the same field has degree 3 over the rational function field C(y1), and the integrand becomes one of
// C(u, w), w^3 = u^2 + 1. This is the substitution of integrate_linear_radical_reparametrization.go, which has
// the reasons why it is exact on the principal branches: L^(k/m) = u^(k*n/m) for u = L^(1/n) (Corless-Jeffrey,
// The Unwinding Number, Thm 5, integer outer exponent). Every other radical B(x)^r becomes B(x(u))^r, the same
// number raised to the same power. That route takes integrands whose radicals all disappear. Here the others
// stay, over a base of lower degree. The same holds for a root of a quotient of affine functions, and for
// sqrt(a*x^2+b*x+c) when that curve has a rational point (unlike_radical_base_change.go).
//
// The change of variable is an isomorphism of fields that multiplies the derivation by the unit dx/du. It
// keeps every relation D(t) = D(v)/v and D(t)/t = D(v), so f has an elementary antiderivative exactly when its
// image has one: an antiderivative and a proof that there is none both carry over.
//
// The route runs before the core, which does not return on these fields. It is limited to integrands on which
// the core has no better way:
//   - two or more different radicands, and a root of index 3 or more among them. Square roots alone split into
//     quadratic fields, one term at a time (integrateSqrtCompositumByIsotypicComponents);
//   - a radical inside a sum in a denominator, in the argument of a function or under another radical
//     (radicalInsideSum). Products of radicals with rational coefficients split into simple radical fields the
//     same way (integrateRadicalCompositumByIsotypicComponents, integrateRadicalTowerByComponents);
//   - in a denominator, a sum with a root of index 3 or more in it. A denominator whose sums hold square roots
//     only is cleared by their conjugates, a norm in a multiquadratic field, and that leaves the products of
//     the item above. The core does this itself (Trager App. A.1: the denominator is inverted in the algebra
//     of the radicals and the integrand is integrated term by term), and each term lies in a simple radical
//     field that can have a lower genus than the field of all the radicals. For
//     x^2*(1-x^2)^(1/4)*sqrt(1+x)/(sqrt(1-x)*(sqrt(1-x)+sqrt(1+x))) the terms are multiples of
//     (1-x)^(1/4)*(1+x)^(3/4) and (1-x)^(3/4)*(1+x)^(1/4), of genus 0, and the core answers in 3 s. This route
//     took the integrand first, changed variable twice (u = sqrt(1+x), then Euler's substitution on
//     sqrt(2-u^2)) to the field of all three radicals, of genus 1, and spent 500 s writing the logarithms of
//     the image in real form (Ferratica-gb5tw; the cost of that step is Ferratica-5hfn8).

const unlikeRadicalMethod = "unlike-radicals-base-change"

// integrateByUnlikeRadicalBaseChange integrates expr over C(u), where u generates the field of x and one of
// the radicals (unlikeRadicalBaseChange). false means that the integrand is not of the shape or that its image was not decided.
func integrateByUnlikeRadicalBaseChange(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" || opts.integrationDeadlineExpired() {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	change, ok := unlikeRadicalBaseChange(parsed, variable)
	if !ok {
		return nil, false
	}
	imageText := strings.TrimSpace(formatExpr(change.image(parsed, variable)))
	if imageText == "" {
		return nil, false
	}
	sub, ok := integrateRadicalImage(imageText, variable, opts.sameFunctionAs(expr, variable, imageText, variable), tracers)
	if !ok {
		return nil, false
	}
	written := append([]ast.Expr{ast.NewVariable(variable), change.info.radicand}, change.others...)
	push := func(answer ast.Expr) ast.Expr {
		return withWrittenRadicands(simplifyOutputAST(change.pushForward(answer, variable), variable), written)
	}
	inU := func(e ast.Expr) string {
		return formatExpr(substituteSymbolAST(cloneExprAST(e), variable, ast.NewVariable("u")))
	}
	substitution := fmt.Sprintf("u = %s, %s = %s, d%s = (%s) du", formatExpr(change.u), variable, inU(change.xOfU), variable, inU(change.dxdu))
	reason := fmt.Sprintf("the integrand has unlike radicals, and with one of them, %s, C(%s, %s) is the rational function field C(u) (%s). "+
		"The other radicals keep their values as radicals over C(u), and the change of variable multiplies the derivation by a unit, so the integrand has an elementary antiderivative exactly when the image has one. Image: %s.",
		formatExpr(change.info.display), variable, formatExpr(change.info.display), substitution, describeImageCertificate(sub))
	if outcomeProvesNonElementary(sub) {
		return &IntegrationOutcome{
			Expr:      expr,
			Variable:  variable,
			Formatted: "Non-elementary integral",
			Certificate: &IntegrationCertificate{
				Engine: "linear-radical-reparametrization",
				Method: unlikeRadicalMethod,
				Reason: reason,
			},
			Status:    IntegrationStatusNonElementary,
			Semantics: IntegrationSemanticProvedNonElementary,
		}, true
	}
	if !integrandHasTranscendentalPart(parsed, variable) {
		lexical := func(got string) string {
			return replaceFreshStandaloneIdentifier(got, variable, "("+formatExpr(change.u)+")")
		}
		formatted, evidence, pending, certificate, ok := acceptAlgebraicImage(expr, variable, imageText, variable, sub, opts, push, lexical)
		if !ok {
			return nil, false
		}
		if answerHasSpecialFunction(formatted) {
			if change.rootOfU != nil {
				return nil, false
			}
			return nestedLinearRadicalSpecialFunctionOutcome(expr, variable, formatted, change.info, substitution, certificate, sub)
		}
		out := nestedLinearRadicalOutcome(expr, variable, formatted, change.info, nil, substitution, evidence, pending, sub)
		out.Certificate.Method, out.Certificate.Reason = unlikeRadicalMethod, reason+" Evidence for the image answer: "+evidence
		return out, true
	}
	got, ok := acceptedRadicalImageAnswer(sub)
	if !ok {
		return nil, false
	}
	answer, perrs := parser.Parse(got)
	if len(perrs) > 0 || answer == nil {
		return nil, false
	}
	formatted := normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(push(answer))))
	if formatted == "" || containsExposedInternalVar(formatted, variable) {
		return nil, false
	}
	return transcendentalPullbackOutcome(expr, variable, formatted, unlikeRadicalMethod, substitution, reason, sub), true
}

// radicalInsideSum reports a sum that has a radical of the variable as a term, or as a factor of a term, and
// that the routes named in the header do not take apart: one in the argument of a function or under another
// radical, or one in a denominator with a root of index 3 or more in it.
func radicalInsideSum(e ast.Expr, variable string) bool {
	return radicalInSumBelow(e, variable, sumInTheOpen)
}

// sumPosition is where a sum stands in the integrand. The later value wins where two hold: a sum under a
// radical in a denominator is under a radical.
type sumPosition int

const (
	sumInTheOpen           sumPosition = iota // a sum of terms of the integrand, or a polynomial power of one
	sumInDenominator                          // below a quotient bar, or the base of a negative integer power
	sumInFunctionOrRadical                    // in an argument of a function, under a radical, or in an exponent
)

func (p sumPosition) orBelow(q sumPosition) sumPosition {
	if q > p {
		return q
	}
	return p
}

// radicalInSumBelow walks e, which stands at the given position.
func radicalInSumBelow(e ast.Expr, variable string, at sumPosition) bool {
	switch t := e.(type) {
	case *ast.CallExpr:
		for _, a := range t.Args {
			if radicalInSumBelow(a, variable, sumInFunctionOrRadical) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return radicalInSumBelow(t.Expr, variable, at)
	case *ast.BinaryExpr:
		switch t.Op {
		case ast.BinaryAdd, ast.BinarySub:
			if sumOfRadicalsNeedsBaseChange(t, variable, at) {
				return true
			}
		case ast.BinaryDiv:
			return radicalInSumBelow(t.Left, variable, at) || radicalInSumBelow(t.Right, variable, at.orBelow(sumInDenominator))
		case ast.BinaryPow:
			base := sumInFunctionOrRadical
			if q, numeric := evalNumericRationalConstant(t.Right); numeric && q.IsInt() {
				base = at
				if q.Sign() < 0 {
					base = at.orBelow(sumInDenominator)
				}
			}
			return radicalInSumBelow(t.Left, variable, base) || radicalInSumBelow(t.Right, variable, sumInFunctionOrRadical)
		}
		return radicalInSumBelow(t.Left, variable, at) || radicalInSumBelow(t.Right, variable, at)
	}
	return false
}

// sumOfRadicalsNeedsBaseChange reports whether the sum, standing at the given position, is one of those that
// radicalInsideSum describes.
func sumOfRadicalsNeedsBaseChange(sum *ast.BinaryExpr, variable string, at sumPosition) bool {
	if at == sumInTheOpen || !(containsRadicalOfVariable(sum.Left, variable) || containsRadicalOfVariable(sum.Right, variable)) {
		return false
	}
	return at == sumInFunctionOrRadical || containsHigherRootOfVariable(sum, variable)
}

// containsHigherRootOfVariable reports a radical of the variable of index 3 or more anywhere in e.
func containsHigherRootOfVariable(e ast.Expr, variable string) bool {
	if e == nil {
		return false
	}
	if _, _, index, _, ok := radicalOfVariable(e, variable); ok && index > 2 {
		return true
	}
	switch t := e.(type) {
	case *ast.CallExpr:
		for _, a := range t.Args {
			if containsHigherRootOfVariable(a, variable) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return containsHigherRootOfVariable(t.Expr, variable)
	case *ast.BinaryExpr:
		return containsHigherRootOfVariable(t.Left, variable) || containsHigherRootOfVariable(t.Right, variable)
	}
	return false
}

// withWrittenRadicands puts the given radicands of the request, or x, in the place of equal sums, sqrt(2*x+1)
// for sqrt((2/3)*(3*x+2)-1/3), and adds the rational numbers of the other sums. An equal radicand has the same
// root on the same branch.
func withWrittenRadicands(answer ast.Expr, radicands []ast.Expr) ast.Expr {
	return addNumericTerms(mapExprAST(answer, func(n ast.Expr) ast.Expr {
		if sum, ok := n.(*ast.BinaryExpr); ok && (sum.Op == ast.BinaryAdd || sum.Op == ast.BinarySub) {
			value, rational := pwcRationalFunc(sum)
			for _, r := range radicands {
				if w, ok := pwcRationalFunc(r); rational && ok && value.Sub(w).Simplify().IsZero() {
					return cloneExprAST(r)
				}
			}
		}
		return n
	}))
}

// addNumericTerms adds up the rational numbers among the terms of every sum: u^3-2+1 becomes u^3-1, and
// sqrt(x+2-1) in an answer that was pushed forward becomes sqrt(x+1). The other terms keep their order. No
// factor is moved, so no root changes its branch.
func addNumericTerms(e ast.Expr) ast.Expr {
	switch t := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = addNumericTerms(a)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: addNumericTerms(t.Expr)}
	case *ast.BinaryExpr:
		if t.Op != ast.BinaryAdd && t.Op != ast.BinarySub {
			return &ast.BinaryExpr{Op: t.Op, Left: addNumericTerms(t.Left), Right: addNumericTerms(t.Right)}
		}
		var out ast.Expr
		total, numbers := new(big.Rat), 0
		var walk func(ast.Expr, bool)
		walk = func(n ast.Expr, negative bool) {
			if b, ok := n.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
				walk(b.Left, negative)
				walk(b.Right, negative != (b.Op == ast.BinarySub))
				return
			}
			if q, ok := evalNumericRationalConstant(n); ok && q != nil {
				numbers++
				if negative {
					q = new(big.Rat).Neg(q)
				}
				total = new(big.Rat).Add(total, q)
				return
			}
			out = addSignedTerm(out, addNumericTerms(n), negative)
		}
		walk(t, false)
		if numbers < 2 {
			return &ast.BinaryExpr{Op: t.Op, Left: addNumericTerms(t.Left), Right: addNumericTerms(t.Right)}
		}
		if out == nil {
			return ast.NewNumberLiteral(total)
		}
		if total.Sign() != 0 {
			out = addSignedTerm(out, ast.NewNumberLiteral(new(big.Rat).Abs(total)), total.Sign() < 0)
		}
		return out
	}
	return e
}

// addSignedTerm is sum+term, or sum-term when negative; sum is nil for an empty sum.
func addSignedTerm(sum, term ast.Expr, negative bool) ast.Expr {
	switch {
	case sum == nil && negative:
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
	case sum == nil:
		return term
	case negative:
		return &ast.BinaryExpr{Op: ast.BinarySub, Left: sum, Right: term}
	}
	return &ast.BinaryExpr{Op: ast.BinaryAdd, Left: sum, Right: term}
}
