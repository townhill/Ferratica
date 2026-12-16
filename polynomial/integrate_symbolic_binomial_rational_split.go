package polynomial

// The rational cofactor split of the symbolic binomial builders (sfbpSymbolicBinomialSpecial,
// integrate_inverse_circular_by_parts.go).
//
// A by-parts remainder such as S*D(arctan(c*x)) with S = int x^(-5-2p)*(d+e*x^2)^p dx (elementary: the
// Chebyshev case (m+1)/2 + p = -2 of the binomial differential) arrives as ONE quotient
//
//	N(x)*x^(-2p)*(d+e*x^2)^p / (x^4*(1 + c^2*x^2)*K),   K free of x,
//
// with the denominator expanded, so no term of it reads as x^m*(a+b*x^n)^p*(c+d*x^n)^q. Writing every
// x-dependent power u^q with a non-integer exponent as a symbol P_j, the rest is a rational function
// R = N/D of K(params, P)[x]; when D = x^k*(A + B*x^n) (A, B free of x and of the P_j), R is the exact sum
//
//	R = sum_i (c_i/(A + B*x^n)) * x^(i-k),   N = sum_i c_i*x^i,
//
// and every term times P is one product of the Appell F1 / 2F1 family (NIST 16.13.1, 15.2.1), which the
// caller hands to the builders term by term. The split is an identity of rational functions; the caller
// still certifies the assembled answer.

import (
	"fmt"
	"strings"

	"ferratica/ast"
)

// sfbpRationalSplitMaxDegree bounds the degree in x of N and D: the split is a coefficient read, but each
// numerator monomial becomes an Appell F1 request. A cost guard; a larger remainder is a decline.
const sfbpRationalSplitMaxDegree = 24

// sfbpRationalCofactorTerms returns the terms c_i*x^(i-k)*P/(A + B*x^n) of e, ok=false unless e has the
// shape of the file comment.
func sfbpRationalCofactorTerms(e ast.Expr, variable string) ([]ast.Expr, bool) {
	rewritten, symbols, ok := sfbpSymbolizePowers(e, variable)
	if !ok || len(symbols) == 0 {
		return nil, false
	}
	params := extractSymbolicParams(rewritten, variable)
	b := NewFieldBuilderWithParams(variable, params)
	f, err := b.BuildNormalized(rewritten)
	if err != nil || f == nil || f.IsZero() || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	f = f.Simplify()
	for name := range symbols {
		if polyMVContainsVar(f.Den, name) {
			return nil, false // a symbolic power in the denominator: not a numerator monomial times P
		}
	}
	den, ok := sfbpMonomialTimesBinomial(f.Den, variable, b)
	if !ok {
		return nil, false
	}
	numCoeffs, numDegree, ok := polyMVCoeffsByVar(f.Num, variable)
	if !ok || numDegree > sfbpRationalSplitMaxDegree {
		return nil, false
	}
	var terms []ast.Expr
	for i, c := range numCoeffs {
		if c == nil || c.IsZero() {
			continue
		}
		text := fmt.Sprintf("(%s)*%s^(%d)/(%s)", b.FormatWithSubstitution(c.String()), variable, i-den.k, den.text)
		term, okT := sfbpParse(text)
		if !okT {
			return nil, false
		}
		for name, val := range symbols {
			term = substituteSymbolAST(term, name, cloneExprAST(val))
		}
		terms = append(terms, term)
	}
	if len(terms) == 0 || len(terms) > sfbpMaxTerms {
		return nil, false
	}
	return terms, true
}

// sfbpSplitDenominator is D = x^k*(A + B*x^n), with text the AST text of A + B*x^n (or of A when B = 0).
type sfbpSplitDenominator struct {
	k    int
	text string
}

// sfbpMonomialTimesBinomial reads D = x^k*(A + B*x^n) with A != 0, or D = A*x^k.
func sfbpMonomialTimesBinomial(d *PolyMV, variable string, b *FieldBuilder) (sfbpSplitDenominator, bool) {
	coeffs, degree, ok := polyMVCoeffsByVar(d, variable)
	if !ok || degree > sfbpRationalSplitMaxDegree {
		return sfbpSplitDenominator{}, false
	}
	var nonzero []int
	for i, c := range coeffs {
		if c != nil && !c.IsZero() {
			nonzero = append(nonzero, i)
		}
	}
	switch len(nonzero) {
	case 1:
		k := nonzero[0]
		return sfbpSplitDenominator{k: k, text: b.FormatWithSubstitution(coeffs[k].String())}, true
	case 2:
		k, top := nonzero[0], nonzero[1]
		a := b.FormatWithSubstitution(coeffs[k].String())
		bb := b.FormatWithSubstitution(coeffs[top].String())
		return sfbpSplitDenominator{k: k, text: fmt.Sprintf("(%s)+(%s)*%s^(%d)", a, bb, variable, top-k)}, true
	}
	return sfbpSplitDenominator{}, false
}

// sfbpSymbolizePowers replaces every x-dependent power u^q with a non-integer exponent (and every
// sqrt(u)) by a fresh symbol, identical subexpressions by the same one. ok=false for any other
// x-dependent call or an x-dependent exponent: then e is not rational in x times such powers.
func sfbpSymbolizePowers(e ast.Expr, variable string) (ast.Expr, map[string]ast.Expr, bool) {
	symbols := map[string]ast.Expr{}
	byKey := map[string]string{}
	failed := false
	symbolFor := func(n ast.Expr) ast.Expr {
		key := sfbpKey(n)
		if name, seen := byKey[key]; seen {
			return ast.NewVar(name)
		}
		name := freshVariableName(fmt.Sprintf("Psb%d", len(symbols)+1), e)
		byKey[key], symbols[name] = name, cloneExprAST(n)
		return ast.NewVar(name)
	}
	var walk func(n ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		if failed || !containsVariable(n, variable) {
			return n
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if containsVariable(v.Right, variable) {
					failed = true
					return n
				}
				if lit, isLit := extractSimpleRationalLiteral(v.Right); isLit && lit != nil && lit.IsInt() {
					return ast.NewPower(walk(v.Left), cloneExprAST(v.Right))
				}
				return symbolFor(v)
			}
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 {
				return symbolFor(v)
			}
			failed = true
		}
		return n
	}
	out := walk(e)
	return out, symbols, !failed
}
