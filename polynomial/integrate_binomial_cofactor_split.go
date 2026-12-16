package polynomial

// The binomial cofactor split of integrate_post_failure_rewrites.go.
//
// For f = R(x)*B^r with B = a + b*x^n, a and b free of x and R = N/D, the substitution
// t = x/B^(1/n) and the Appell F1 form both read a rational cofactor that is a function of x^n
// (the family x^m*(a+b*x^n)^p*(c+d*x^n)^q). A denominator such as 2+x or 1+x+x^2 is not one, but it
// divides one: multiplication by u = x^n on the finite K-algebra K[x]/(D) has a minimal polynomial M,
// and M(x^n) = 0 mod D says exactly that D divides M(x^n). So with C = M(x^n)/D,
//
//	f = N*C/M(x^n) * B^r = sum_{j=0}^{n-1} x^j*g_j(x^n)/M(x^n) * B^r,
//
// an identity of rational functions, and each residue class j is a piece of the family above when M is
// linear. For D = 2+x, n = 3: M = u + 8, C = x^2 - 2*x + 4; for D = 1+x+x^2: M = u - 1, C = x - 1.
//
// binomialCofactorSplitAnswer declines square roots and a longer M: see the comments there.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// binomialCofactorMaxDegree bounds deg D and n: the minimal polynomial is found by Gaussian elimination
// over Q(params), of size deg D. A cost guard; a larger integrand is a decline.
const binomialCofactorMaxDegree = 12

// binomialCofactorParts finds the one radical base B of the integrand and rewrites f as Y^e times a
// rational function, Y = B^(1/q). ok=false for anything else.
func binomialCofactorParts(parsed ast.Expr, variable string, params []string) (num, den *PolyMV, base ast.Expr, e, q int64, ok bool) {
	var key string
	denominator := int64(1)
	failed := false
	var scan func(ast.Expr)
	scan = func(x ast.Expr) {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
				lit, isLit := extractSimpleRationalLiteral(n.Right)
				if !isLit || lit == nil {
					failed = true
					return
				}
				if !lit.IsInt() {
					text := strings.TrimSpace(formatExpr(n.Left))
					if key != "" && key != text {
						failed = true
						return
					}
					key, base = text, n.Left
					d := lit.Denom().Int64()
					denominator = denominator / gcdInt64(denominator, d) * d
					return
				}
			}
			scan(n.Left)
			scan(n.Right)
		case *ast.UnaryExpr:
			scan(n.Expr)
		case *ast.CallExpr:
			if !containsVariable(n, variable) {
				return
			}
			if n.Callee == nil || !strings.EqualFold(n.Callee.Name, "sqrt") || len(n.Args) != 1 {
				failed = true
				return
			}
			text := strings.TrimSpace(formatExpr(n.Args[0]))
			if key != "" && key != text {
				failed = true
				return
			}
			key, base = text, n.Args[0]
			denominator = denominator / gcdInt64(denominator, 2) * 2
		}
	}
	scan(parsed)
	if failed || base == nil || denominator > binomialCofactorMaxDegree {
		return nil, nil, nil, 0, 0, false
	}
	y := freshVariableName("yBinomial", parsed)
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
				if lit, isLit := extractSimpleRationalLiteral(n.Right); isLit && lit != nil && !lit.IsInt() {
					power := new(big.Rat).Mul(lit, new(big.Rat).SetInt64(denominator))
					return ast.NewPower(ast.NewVar(y), ast.NewInteger(new(big.Int).Set(power.Num())))
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		case *ast.CallExpr:
			if containsVariable(n, variable) {
				return ast.NewPower(ast.NewVar(y), ast.NewInteger(big.NewInt(denominator/2)))
			}
		}
		return x
	}
	b := NewFieldBuilderWithParams(variable, append(append([]string(nil), params...), y))
	f, err := b.BuildNormalized(rewrite(parsed))
	if err != nil || f == nil || f.IsZero() || len(b.Field.Extensions) > 0 {
		return nil, nil, nil, 0, 0, false
	}
	f = f.Simplify()
	numCoeff, jn, okN := polyMVMonomialInVar(f.Num, y)
	denCoeff, jd, okD := polyMVMonomialInVar(f.Den, y)
	if !okN || !okD {
		return nil, nil, nil, 0, 0, false
	}
	return numCoeff, denCoeff, base, int64(jn - jd), denominator, true
}

// polyMVMonomialInVar writes p = c*v^d with c free of v.
func polyMVMonomialInVar(p *PolyMV, v string) (*PolyMV, int, bool) {
	if !polyMVContainsVar(p, v) {
		return p, 0, true
	}
	coeffs, degree, ok := polyMVCoeffsByVar(p, v)
	if !ok {
		return nil, 0, false
	}
	for i := 0; i < degree; i++ {
		if coeffs[i] != nil && !coeffs[i].IsZero() {
			return nil, 0, false
		}
	}
	return coeffs[degree], degree, true
}

// binomialBaseExponent returns n for a base a + b*x^n with a != 0, n >= 2.
func binomialBaseExponent(base ast.Expr, variable string, params []string) (int, bool) {
	b := NewFieldBuilderWithParams(variable, params)
	g, err := b.BuildNormalized(base)
	if err != nil || g == nil || len(b.Field.Extensions) > 0 || polyMVContainsVar(g.Den, variable) {
		return 0, false
	}
	coeffs, degree, ok := polyMVCoeffsByVar(g.Num, variable)
	if !ok || degree < 2 || degree > binomialCofactorMaxDegree || coeffs[0] == nil || coeffs[0].IsZero() {
		return 0, false
	}
	for i := 1; i < degree; i++ {
		if coeffs[i] != nil && !coeffs[i].IsZero() {
			return 0, false
		}
	}
	return degree, true
}

// polyCoeffsAsRational reads p in x as K-coefficients, index = degree.
func polyCoeffsAsRational(p *PolyMV, variable string) ([]*RationalFunc, bool) {
	if !polyMVContainsVar(p, variable) {
		return []*RationalFunc{NewRationalFunc(p, polyOne)}, true
	}
	coeffs, degree, ok := polyMVCoeffsByVar(p, variable)
	if !ok {
		return nil, false
	}
	out := make([]*RationalFunc, degree+1)
	for i := range out {
		out[i] = rationalZero
		if coeffs[i] != nil {
			out[i] = NewRationalFunc(coeffs[i], polyOne)
		}
	}
	return out, true
}

// minimalPolynomialOfPower returns the monic M with M(x^n) = 0 modulo the monic d (index = degree of
// u): the first linear dependency among 1, x^n, x^(2n), ... in K[x]/(d). It exists by Cayley-Hamilton
// with degree at most deg d.
func minimalPolynomialOfPower(d []*RationalFunc, n int) ([]*RationalFunc, bool) {
	size := len(d) - 1
	mulX := func(v []*RationalFunc) []*RationalFunc {
		out := make([]*RationalFunc, size)
		top := v[size-1]
		for i := range out {
			out[i] = d[i].Mul(top).Mul(NewRationalConst(big.NewRat(-1, 1)))
			if i > 0 {
				out[i] = out[i].Add(v[i-1])
			}
			out[i] = out[i].Simplify()
		}
		return out
	}
	power := make([]*RationalFunc, size)
	for i := range power {
		power[i] = rationalZero
	}
	power[0] = rationalOne
	// Echelon form of the powers so far; each row remembers how it combines them.
	type row struct {
		v     []*RationalFunc
		combo []*RationalFunc
		pivot int
	}
	var rows []row
	for k := 0; k <= size; k++ {
		v := append([]*RationalFunc(nil), power...)
		combo := make([]*RationalFunc, k+1)
		for i := range combo {
			combo[i] = rationalZero
		}
		combo[k] = rationalOne
		for _, r := range rows {
			if factor := v[r.pivot]; !factor.IsZero() {
				for i := range v {
					v[i] = v[i].Sub(factor.Mul(r.v[i])).Simplify()
				}
				for i := range r.combo {
					combo[i] = combo[i].Sub(factor.Mul(r.combo[i])).Simplify()
				}
			}
		}
		pivot := -1
		for i := range v {
			if !v[i].IsZero() {
				pivot = i
				break
			}
		}
		if pivot < 0 {
			return combo, true
		}
		scale := rationalOne.Div(v[pivot])
		for i := range v {
			v[i] = v[i].Mul(scale).Simplify()
		}
		for i := range combo {
			combo[i] = combo[i].Mul(scale).Simplify()
		}
		rows = append(rows, row{v, combo, pivot})
		for i := 0; i < n; i++ {
			power = mulX(power)
		}
	}
	return nil, false
}

// binomialCofactorSplitAnswer is the split of the file comment.
func binomialCofactorSplitAnswer(expr, variable string, params []string, share func(*IntegrateOptions)) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}
	num, den, base, e, q, ok := binomialCofactorParts(parsed, variable, params)
	if !ok || !polyMVContainsVar(den, variable) {
		return "", "", false
	}
	// Square roots stay with the exact core. This split answers in Appell F1, and on a hyperelliptic curve
	// Trager's certificates decide the integral: x/((x+2)*sqrt(1+x^4)) is proved non-elementary and
	// the public result is that verdict. Roots of index >= 3 have no such family of certificates, and F1
	// is the form RUBI itself gives there ((2+x)/((1+x+x^2)*(2+x^3)^(1/3))).
	if q < 3 {
		return "", "", false
	}
	n, ok := binomialBaseExponent(base, variable, params)
	if !ok {
		return "", "", false
	}
	// A denominator that is a power D0^k of a squarefree polynomial ((c+d*x)^2, RUBI 1.3.2 batch 09): the
	// split is done for D0 and the result raised to the k-th power, N*C^k/M(x^n)^k, an identity of rational
	// functions as before.
	denPower := int64(1)
	var dcPower []*RationalFunc
	dcFull, okFull := polyCoeffsAsRational(den, variable)
	if !okFull || len(dcFull) == 0 {
		return "", "", false
	}
	leadFull := dcFull[len(dcFull)-1]
	if denPoly, perr := polyMVToPolyOverFieldInVar(den, variable); perr == nil && denPoly != nil && denPoly.Degree() >= 2 {
		if sq, serr := Squarefree(denPoly); serr == nil && len(sq) >= 3 {
			only := -1
			for i := 1; i < len(sq); i++ {
				if sq[i] != nil && sq[i].Degree() >= 1 {
					if only >= 0 {
						only = -2
						break
					}
					only = i
				}
			}
			if only >= 2 {
				// The coefficients of D0 over K, read off the squarefree factor (they are rational in the parameters).
				d0 := sq[only]
				coeffs := make([]*RationalFunc, d0.Degree()+1)
				for i := range coeffs {
					coeffs[i] = rationalZero
				}
				if d0.Const != nil {
					coeffs[0] = d0.Const
				}
				for term := d0.Head; term != nil; term = term.Next {
					if term.Exp >= 0 && term.Exp < len(coeffs) && term.Coeff != nil {
						coeffs[term.Exp] = term.Coeff
					}
				}
				dcPower = coeffs
				denPower = int64(only)
			}
		}
	}
	dc, okD := polyCoeffsAsRational(den, variable)
	if denPower > 1 {
		dc, okD = dcPower, true
	}
	nc, okN := polyCoeffsAsRational(num, variable)
	if !okD || !okN || len(dc)-1 > binomialCofactorMaxDegree {
		return "", "", false
	}
	// den = leadFull * D0monic^denPower, D0monic the monic squarefree part; C below is formed against D0monic.
	lead := dc[len(dc)-1]
	monic := make([]*RationalFunc, len(dc))
	for i := range dc {
		monic[i] = dc[i].Div(lead).Simplify()
	}
	minimal, ok := minimalPolynomialOfPower(monic, n)
	if !ok {
		return "", "", false
	}
	// M linear, x^n = c modulo D, is exactly the case D | x^n - c, and only then is each residue class a member
	// of the two-binomial family x^m*(a+b*x^n)^p*(c+d*x^n)^q that the F1 form and t = x/B^(1/n) read. A
	// longer M leaves the pieces as hard as the integrand: (x^2+1)^(1/3)/(x^2+x+2) has M of degree 2, is
	// proved non-elementary over a residue field of dimension 36, and its split ran for over 40 minutes.
	if len(minimal) != 2 {
		return "", "", false
	}
	// M(x^n) as a polynomial in x, then C = M(x^n)/monic by synthetic division; the remainder is 0 by
	// the definition of M, and a nonzero one is a decline.
	product := make([]*RationalFunc, (len(minimal)-1)*n+1)
	for i := range product {
		product[i] = rationalZero
	}
	for i, c := range minimal {
		product[i*n] = c
	}
	quotient := make([]*RationalFunc, len(product)-len(monic)+1)
	remainder := append([]*RationalFunc(nil), product...)
	for i := len(quotient) - 1; i >= 0; i-- {
		top := remainder[i+len(monic)-1].Simplify()
		quotient[i] = top
		for j := range monic {
			remainder[i+j] = remainder[i+j].Sub(top.Mul(monic[j])).Simplify()
		}
	}
	for _, c := range remainder {
		if !c.IsZero() {
			return "", "", false
		}
	}
	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	mOfX := rationalZero
	for i, c := range product {
		if !c.IsZero() {
			mOfX = mOfX.Add(c.Mul(rationalFuncPow(x, i)))
		}
	}
	mOfX = rationalFuncPow(mOfX, int(denPower)).Mul(leadFull)
	// N*C^power as a coefficient list.
	cPow := []*RationalFunc{rationalOne}
	for i := int64(0); i < denPower; i++ {
		cPow = polyMulRationalCoeffs(cPow, quotient)
	}
	numC := polyMulRationalCoeffs(nc, cPow)
	classes := make([]*RationalFunc, n)
	for j := range classes {
		classes[j] = rationalZero
	}
	for i, a := range numC {
		if a == nil || a.IsZero() {
			continue
		}
		classes[i%n] = classes[i%n].Add(a.Mul(rationalFuncPow(x, i)))
	}
	power := ast.Expr(ast.NewNumberLiteral(big.NewRat(e, q)))
	var terms []ast.Expr
	for _, class := range classes {
		if class.IsZero() {
			continue
		}
		rational := mustParseOrNil(class.Div(mOfX).Simplify().String())
		if rational == nil {
			return "", "", false
		}
		terms = append(terms, ast.NewMul(rational, ast.NewPower(cloneExprAST(base), power)))
	}
	// A single class is the family itself, which the earlier routes have already declined.
	answer, _, ok := postFailureIntegrateTerms(terms, variable, params, share)
	if !ok {
		return "", "", false
	}
	return answer, fmt.Sprintf("%d residue classes modulo %d", len(terms), n), true
}

// polyMulRationalCoeffs multiplies two polynomials given as coefficient lists over K.
func polyMulRationalCoeffs(a, b []*RationalFunc) []*RationalFunc {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*RationalFunc, len(a)+len(b)-1)
	for i := range out {
		out[i] = rationalZero
	}
	for i, ai := range a {
		if ai == nil || ai.IsZero() {
			continue
		}
		for j, bj := range b {
			if bj == nil || bj.IsZero() {
				continue
			}
			out[i+j] = out[i+j].Add(ai.Mul(bj)).Simplify()
		}
	}
	return out
}
