package polynomial

// The reciprocal-monomial candidate of the derivative-divides route (Ferratica-5md6u).
//
// For g = c*x^k the route rewrites every power x^m with k | m as (u/c)^(m/k)
// (derivativeDividesPieces, ddReplaceVarPowers). For k = -1 every integer power qualifies, so any
// integrand built from integer powers of x "divides": u = c/x is a birational change of variable,
// K(x) = K(u), and the image is the same integral over the same field. It is a real reduction only
// when it turns a kernel argument that was not a polynomial in x into a polynomial in u:
//
//	sinh(a + b/x)/x^2        u = b/x:  sinh(a + u),
//	1/(x^2*sqrt(1 - 1/x^2))  u = 1/x:  sqrt(1 - u^2), a polynomial radicand the algebraic core reads.
//
// Without that, the route re-posed by-parts remainders such as (K/s)*D(acsc(c*(s^2-d)/e)) once per
// spelling of the candidate (K/s, -1/s, s^(-1)), each a run of Trager's algorithm on a parametric
// genus-1 integrand with K in every coefficient: 68 to 164 s per attempt, and RUBI 5.6
// (a+b*acsc(c*x))/(x*(d+e*x)^(5/2)) went from 17 s to past the 10 minute harness limit.
//
// A candidate skipped here is a decline of this route ("not handled"), never a verdict.

import (
	"ferratica/ast"
)

// ddReciprocalMonomial reports g = c*x^(-1) with c free of x: the literal power x^(-1), or the exact
// test of derivDividesMonomialScale.
func ddReciprocalMonomial(g ast.Expr, variable string) bool {
	if p, ok := g.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
		if s, isSym := p.Left.(*ast.Symbol); isSym && s.Name == variable {
			lit, okLit := extractSimpleRationalLiteral(p.Right)
			return okLit && lit != nil && lit.IsInt() && lit.Num().IsInt64() && lit.Num().Int64() == -1
		}
	}
	k, _, ok := derivDividesMonomialScale(g, variable)
	return ok && k == -1
}

// ddPolynomialInVariable decides whether e is a polynomial in the variable over Q(params): by its
// shape, or by building it as an extension-free rational function whose denominator is free of the
// variable. A build failure is "not a polynomial".
func ddPolynomialInVariable(e ast.Expr, variable string, params []string) bool {
	if ittIsPolynomialInVar(e, variable) {
		return true
	}
	builder := NewFieldBuilderWithParams(variable, params)
	rf, err := builder.BuildNormalized(e)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return false
	}
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	return den != nil && !den.IsZero() && den.Degree() == 0
}

// ddKernelDefect counts the kernel arguments of e that depend on the variable and are not
// polynomials in it. A kernel argument is an argument of a call, the base of a power whose exponent
// is not an integer literal, or an exponent that depends on the variable. Nested kernels are counted
// too.
func ddKernelDefect(e ast.Expr, variable string, params []string) int {
	defect := 0
	kernel := func(arg ast.Expr) {
		if containsVariable(arg, variable) && !ddPolynomialInVariable(arg, variable, params) {
			defect++
		}
	}
	var walk func(x ast.Expr)
	walk = func(x ast.Expr) {
		if x == nil || !containsVariable(x, variable) {
			return
		}
		switch n := x.(type) {
		case *ast.CallExpr:
			for _, a := range n.Args {
				kernel(a)
				walk(a)
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if lit, ok := extractSimpleRationalLiteral(n.Right); !ok || lit == nil || !lit.IsInt() {
					kernel(n.Left)
					kernel(n.Right)
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(e)
	return defect
}

// ddReciprocalSubstitutionIsVacuous reports a candidate g = c/x whose image h(u) has no fewer
// non-polynomial kernel arguments than the integrand f: the birational re-posing of the file comment.
func ddReciprocalSubstitutionIsVacuous(f, g, h ast.Expr, variable, uVar string, params, imageParams []string) bool {
	if !ddReciprocalMonomial(g, variable) {
		return false
	}
	return ddKernelDefect(h, uVar, imageParams) >= ddKernelDefect(f, variable, params)
}
