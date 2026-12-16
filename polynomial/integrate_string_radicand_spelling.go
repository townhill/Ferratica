package polynomial

import (
	"fmt"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// respellRadicandsAsInIntegrand rewrites every sqrt(R) of a rendered primitive whose radicand R
// is IDENTICAL, as a rational function of variable, to a radicand the integrand spells, using the
// integrand's own spelling. Display only. The exact core prints a radicand in the canonical order
// of its minimal polynomial (sqrt(a + x*b + x^2*c) for sqrt(a+b*x+c*x^2)); the string routes it
// replaced on the parametric conic family reproduced the user's spelling, which callers and
// tests read back (Ferratica-gulq3). The identity test is exact (rationalFuncOfString),
// so a rearranged radicand is recognised and an unrelated one never is; a radicand the integrand
// does not contain, or a primitive the parser cannot read (Σ-notation), is left alone.
func respellRadicandsAsInIntegrand(expr, result, variable string) string {
	if result == "" || !strings.Contains(result, "sqrt(") {
		return result
	}
	src, errs := parser.Parse(expr)
	if len(errs) > 0 || src == nil {
		return result
	}
	type spelling struct {
		rf   *RationalFunc
		text string
	}
	var wanted []spelling
	for _, rad := range sqrtRadicandASTs(src) {
		// Only a radicand the user wrote as an expanded sum of distinct monomials is worth
		// restoring (a*x^2+b*x+c, -alpha^2+2*e*r^2-2*k*r^4): the canonical form differs from it
		// by term order alone. A repeated factor (2*x*x), a product of sums ((-a+x)*(1+x^2)) or a
		// quotient (a+b/x^4) is left in the normalized spelling the routes and their tests print.
		if !radicandIsExpandedMonomialSum(rad) {
			continue
		}
		// Numeric radicands keep the canonical order the routes print and their tests pin
		// (sqrt(x^4 - 1) for -1+x^4); only a PARAMETRIC radicand is restored to the user's
		// order (sqrt(a*x^2+b*x+c)), where the canonical x^2*a + x*b + c is an artifact of the
		// polynomial representation rather than a convention.
		if !exprHasFreeParameters(rad, variable) {
			continue
		}
		text := strings.TrimSpace(formatExpr(rad))
		if text == "" {
			continue
		}
		if rf, ok := rationalFuncOfString(text, variable); ok && rf != nil {
			wanted = append(wanted, spelling{rf: rf, text: text})
		}
	}
	if len(wanted) == 0 {
		return result
	}
	out, errs := parser.Parse(result)
	if len(errs) > 0 || out == nil {
		return result
	}
	seen := map[string]bool{}
	for _, rad := range sqrtRadicandASTs(out) {
		printed := strings.TrimSpace(formatExpr(rad))
		if printed == "" || seen[printed] {
			continue
		}
		seen[printed] = true
		got, ok := rationalFuncOfString(printed, variable)
		if !ok || got == nil {
			continue
		}
		for _, w := range wanted {
			if w.text == printed {
				break
			}
			if diff := got.Sub(w.rf).Simplify(); diff != nil && diff.IsZero() {
				result = strings.ReplaceAll(result, "sqrt("+printed+")", "sqrt("+w.text+")")
				break
			}
		}
	}
	return result
}

// radicandIsExpandedMonomialSum reports whether e is a sum (or difference) of terms, each a product
// of numbers and symbols raised to positive integer powers, with no symbol repeated inside a term
// and no monomial repeated across terms.
func radicandIsExpandedMonomialSum(e ast.Expr) bool {
	var terms []ast.Expr
	var collect func(ast.Expr)
	collect = func(n ast.Expr) {
		if b, ok := n.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
			collect(b.Left)
			collect(b.Right)
			return
		}
		terms = append(terms, n)
	}
	collect(e)
	seen := map[string]bool{}
	for _, term := range terms {
		exps := map[string]int{}
		if !monomialFactors(term, exps) {
			return false
		}
		names := make([]string, 0, len(exps))
		for v := range exps {
			names = append(names, v)
		}
		sort.Strings(names)
		var key strings.Builder
		for _, v := range names {
			fmt.Fprintf(&key, "%s^%d,", v, exps[v])
		}
		if seen[key.String()] {
			return false
		}
		seen[key.String()] = true
	}
	return len(terms) > 0
}

// monomialFactors records the symbol exponents of a product term into exps, declining a repeated
// symbol, a non-integer or non-positive power, a quotient, a call, or a nested sum.
func monomialFactors(e ast.Expr, exps map[string]int) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n.Value != nil
	case *ast.Symbol:
		if n.Name == "" || exps[n.Name] != 0 {
			return false
		}
		exps[n.Name] = 1
		return true
	case *ast.UnaryExpr:
		return monomialFactors(n.Expr, exps)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return monomialFactors(n.Left, exps) && monomialFactors(n.Right, exps)
		case ast.BinaryPow:
			sym, ok := n.Left.(*ast.Symbol)
			if !ok || sym.Name == "" || exps[sym.Name] != 0 {
				return false
			}
			exp, okE := extractSimpleRationalLiteral(n.Right)
			if !okE || exp == nil || !exp.IsInt() || exp.Sign() <= 0 {
				return false
			}
			exps[sym.Name] = int(exp.Num().Int64())
			return true
		}
	}
	return false
}
