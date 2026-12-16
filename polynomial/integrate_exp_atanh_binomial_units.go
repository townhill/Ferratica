package polynomial

// The binomial special-function answer of an exponential of atanh beside a symbolic power of a quadratic (RUBI 7.3.4
// lines 1003, 1214, batch 25):
//
//	e^atanh(a*x)*x^m*(c - a^2*c*x^2)^p,   x^m*(c - a^2*c*x^2)^p/e^atanh(a*x).
//
// The rewrite of integrate_exp_inverse_hyperbolic_tangent.go turns e^(k*atanh(a*x)) into (1+a*x)^(k/2)*(1-a*x)^(-k/2);
// the pipeline then grinds in the Risch DE over the tower exp(m*log(x)), exp(p*log(c - a^2*c*x^2)).
//
// MATHEMATICS. A power B^q of a quadratic B = kappa*L1*L2, L1 and L2 linear bases of the same product and kappa free
// of x, is U*L1^q*L2^q with U = B^q/(L1^q*L2^q) LOCALLY CONSTANT: its logarithmic derivative is
// q*(B'/B - L1'/L1 - L2'/L2) = 0 (Corless-Jeffrey 1996, Thm 5: U = kappa^q*exp(2*pi*i*q*K) with K piecewise constant).
// Merging equal bases (z^r*z^s = z^(r+s) for principal powers) leaves x^m*L1^r1*L2^r2 times U, one Appell F1 product
// of two linear binomials (NIST Handbook 16.13.1), which the binomial builders answer
// (sfbpSymbolicBinomialSpecialTerm). U is written back; the caller checks the answer against the ORIGINAL integrand.

import (
	"fmt"

	"ferratica/ast"
)

// eabuFactor is one power base^exp of the product.
type eabuFactor struct {
	base, exp ast.Expr
}

// expAtanhBinomialUnitAnswer is the answer of the file comment, unchecked; ok=false unless the product has a
// symbolic exponent and a quadratic base that is a constant multiple of two of its linear bases.
func expAtanhBinomialUnitAnswer(merged ast.Expr, variable string) (string, bool) {
	if !sfbpHasSymbolicExponent(merged, variable) {
		return "", false
	}
	var num, den []ast.Expr
	epFlattenMul(merged, &num, &den)
	var factors []eabuFactor
	var constants []ast.Expr
	for i, f := range append(append([]ast.Expr(nil), num...), den...) {
		if !containsVariable(f, variable) {
			if i >= len(num) {
				f = ast.NewDiv(lpInt(1), cloneExprAST(f))
			}
			constants = append(constants, cloneExprAST(f))
			continue
		}
		base, exp := f, ast.Expr(lpInt(1))
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			base, exp = p.Left, p.Right
		} else if name, c := epCallName(f); c != nil && name == "sqrt" && len(c.Args) == 1 {
			base, exp = c.Args[0], ast.NewDiv(lpInt(1), lpInt(2))
		}
		if containsVariable(exp, variable) {
			return "", false
		}
		if i >= len(num) {
			exp = ast.NewMul(lpInt(-1), cloneExprAST(exp))
		}
		factors = append(factors, eabuFactor{cloneExprAST(base), cloneExprAST(exp)})
	}
	var linear []ast.Expr
	for _, f := range factors {
		if _, offset, affine := invTrigAffine(f.base, variable); affine && offset != nil && !sfbpIsZero(offset) {
			linear = append(linear, f.base)
		}
	}
	if len(linear) < 2 {
		return "", false
	}
	units := map[string]ast.Expr{}
	var split []eabuFactor
	for _, f := range factors {
		l1, l2, ok := eabuQuadraticOverLinear(f.base, linear, variable)
		if !ok {
			split = append(split, f)
			continue
		}
		name := freshVariableName(fmt.Sprintf("Ueab%d", len(units)+1), merged)
		units[name] = ast.NewDiv(ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp)),
			ast.NewMul(ast.NewPower(cloneExprAST(l1), cloneExprAST(f.exp)), ast.NewPower(cloneExprAST(l2), cloneExprAST(f.exp))))
		constants = append(constants, ast.NewVar(name))
		split = append(split, eabuFactor{cloneExprAST(l1), cloneExprAST(f.exp)}, eabuFactor{cloneExprAST(l2), cloneExprAST(f.exp)})
	}
	if len(units) == 0 {
		return "", false
	}
	// Equal bases merged, exponents summed.
	var order []string
	merge := map[string]eabuFactor{}
	for _, f := range split {
		key := sfbpKey(f.base)
		if g, seen := merge[key]; seen {
			merge[key] = eabuFactor{g.base, ast.NewAdd(g.exp, f.exp)}
			continue
		}
		order = append(order, key)
		merge[key] = f
	}
	product := ast.Expr(lpInt(1))
	for _, c := range constants {
		product = ast.NewMul(product, c)
	}
	for _, key := range order {
		f := merge[key]
		product = ast.NewMul(product, ast.NewPower(f.base, sfbpCanonicalOrder(f.exp)))
	}
	product, ok := sfbpParse(sfbpKey(product))
	if !ok {
		return "", false
	}
	ans, ok := sfbpSymbolicBinomialSpecial(product, variable)
	if !ok {
		return "", false
	}
	parsed, ok := sfbpParse(ans)
	if !ok {
		return "", false
	}
	for name, val := range units {
		parsed = substituteSymbolAST(parsed, name, val)
	}
	return sfbpKey(parsed), true
}

// eabuQuadraticOverLinear finds linear bases L1 != L2 with base/(L1*L2) free of the variable.
func eabuQuadraticOverLinear(base ast.Expr, linear []ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	if _, _, affine := invTrigAffine(base, variable); affine {
		return nil, nil, false
	}
	params := extractSymbolicParams(base, variable)
	for i := range linear {
		for j := i + 1; j < len(linear); j++ {
			if sfbpKey(linear[i]) == sfbpKey(linear[j]) {
				continue
			}
			ratio := ast.NewDiv(cloneExprAST(base), ast.NewMul(cloneExprAST(linear[i]), cloneExprAST(linear[j])))
			names := append(append([]string(nil), params...), extractSymbolicParams(ratio, variable)...)
			b := NewFieldBuilderWithParams(variable, names)
			r, err := b.BuildNormalized(ratio)
			if err != nil || r == nil || r.IsZero() || len(b.Field.Extensions) > 0 {
				continue
			}
			r = r.Simplify()
			if !polyMVContainsVar(r.Num, variable) && !polyMVContainsVar(r.Den, variable) {
				return linear[i], linear[j], true
			}
		}
	}
	return nil, nil, false
}
