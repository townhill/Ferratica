package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// tryIntegratePolynomialOverSymmetricQuadraticHighPole integrates
//
//	P(x) / (c+a*x^2)^(m+1/2),  m >= 1,
//
// when P has rational coefficients, a is a nonzero rational constant, and c is
// an explicit numeric algebraic constant represented outside Q (for example
// sqrt(10)). Rational and symbolic-parametric c are left to their established
// quadratic-radical routes so this theorem does not change their certificates
// or canonical output.
//
// This is the quadratic specialization of Trager's branch-factor reduction
// (Chapter 4, printed pp.266-267, page_265.png and page_266.png). Put Q=c+a*x^2 and
// J(n,m)=integral x^n/Q^(m+1/2) dx. The exact identities
//
//	J(n,m) = J(n-2,m-1)/a - c*J(n-2,m)/a       (n>=2,m>=1),
//	J(0,m) = x/((2m-1)c Q^(m-1/2))
//	         + (2m-2)J(0,m-1)/((2m-1)c)
//
// reduce every branch pole to J(0,0); the m=0 polynomial recurrence and the
// direct odd-n formulas close the reduction. Coefficients are accumulated as
// exact Laurent polynomials in c, so cancellation happens in the coefficient
// field without constructing a general algebraic tower.
func tryIntegratePolynomialOverSymmetricQuadraticHighPole(expr ast.Expr, variable string) (string, bool) {
	numerator, q, poleOrder, ok := matchSymmetricQuadraticHighPole(expr, variable)
	if !ok || poleOrder < 1 {
		return "", false
	}

	aExpr, bExpr, cExpr, ok := symbolicQuadraticCoefficients(q, variable)
	if !ok || aExpr == nil || cExpr == nil || (bExpr != nil && !isExprSyntacticZero(bExpr)) ||
		containsVariable(cExpr, variable) || isExprSyntacticZero(cExpr) {
		return "", false
	}
	a, ok := extractNumericConstant(aExpr)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}
	// Preserve the established rational and symbolic-parameter routes and their
	// stronger parameter-aware certificates. This reducer owns explicit numeric
	// algebraic constants such as sqrt(10), which are the coefficient-field gap
	// that otherwise falls through to the expensive generic algebraic search.
	if _, rationalC := extractNumericConstant(cExpr); rationalC {
		return "", false
	}
	freeSymbols := make(map[string]bool)
	collectFreeSymbols(cExpr, freeSymbols)
	if len(freeSymbols) != 0 {
		return "", false
	}

	coeffs, ok := astToRatPolynomial(numerator, variable)
	if !ok || len(coeffs) == 0 {
		return "", false
	}

	reducer := symmetricQuadraticHighPoleReducer{
		a:    new(big.Rat).Set(a),
		memo: make(map[symmetricQuadraticIntegralKey]*symmetricQuadraticPrimitive),
	}
	total := newSymmetricQuadraticPrimitive()
	for degree, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		part := reducer.reduce(degree, poleOrder)
		if part == nil {
			return "", false
		}
		total.addScaled(part, coeff, 0)
	}
	if total.isZero() {
		return "0", true
	}

	result := total.toAST(q, cExpr, a, variable)
	if result == nil {
		return "", false
	}
	formatted := strings.TrimSpace(formatExpr(rewriteNeutralElements(result)))
	if formatted == "" {
		return "", false
	}
	return normalizeKeptPatternResult(formatted), true
}

// matchSymmetricQuadraticHighPole extracts a single odd half-integer
// denominator power. It accepts both P/Q^(m+1/2) and P*Q^(-(m+1/2)); all other
// denominator factors must be constant in x and are folded into P; callers
// validate their own coefficient domain (rational or rational-parametric).
func matchSymmetricQuadraticHighPole(expr ast.Expr, variable string) (ast.Expr, ast.Expr, int, bool) {
	nums, dens, ok := collectMulDivFactorsForCancellation(expr, false)
	if !ok {
		return nil, nil, 0, false
	}

	var q ast.Expr
	poleOrder := -1
	keptNum := make([]ast.Expr, 0, len(nums))
	keptDen := make([]ast.Expr, 0, len(dens))
	for _, factor := range dens {
		base, m, matched := positiveOddHalfPowerFactor(factor)
		if matched {
			if q != nil {
				return nil, nil, 0, false
			}
			q, poleOrder = base, m
			continue
		}
		keptDen = append(keptDen, factor)
	}
	for _, factor := range nums {
		base, m, matched := negativeOddHalfPowerFactor(factor)
		if matched {
			if q != nil {
				return nil, nil, 0, false
			}
			q, poleOrder = base, m
			continue
		}
		keptNum = append(keptNum, factor)
	}
	if q == nil || poleOrder < 0 {
		return nil, nil, 0, false
	}
	for _, factor := range keptDen {
		if containsVariable(factor, variable) {
			return nil, nil, 0, false
		}
		if value, ok := extractNumericConstant(factor); ok && (value == nil || value.Sign() == 0) {
			return nil, nil, 0, false
		}
	}
	return rebuildMulDivExpr(keptNum, keptDen), q, poleOrder, true
}

func positiveOddHalfPowerFactor(expr ast.Expr) (ast.Expr, int, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call.Callee != nil &&
		strings.EqualFold(call.Callee.Name, "sqrt") && len(call.Args) == 1 {
		return call.Args[0], 0, true
	}
	power, ok := expr.(*ast.BinaryExpr)
	if !ok || power.Op != ast.BinaryPow {
		return nil, 0, false
	}
	exponent, ok := evalNumericRationalConstant(power.Right)
	if !ok || exponent == nil || exponent.Sign() <= 0 || exponent.Denom().Cmp(big.NewInt(2)) != 0 || exponent.Num().Bit(0) == 0 {
		return nil, 0, false
	}
	mBig := new(big.Int).Sub(exponent.Num(), big.NewInt(1))
	mBig.Quo(mBig, big.NewInt(2))
	m, err := bigIntToIntChecked(mBig, "symmetric quadratic pole order")
	if err != nil || m < 0 {
		return nil, 0, false
	}
	return power.Left, m, true
}

func negativeOddHalfPowerFactor(expr ast.Expr) (ast.Expr, int, bool) {
	power, ok := expr.(*ast.BinaryExpr)
	if !ok || power.Op != ast.BinaryPow {
		return nil, 0, false
	}
	exponent, ok := evalNumericRationalConstant(power.Right)
	if !ok || exponent == nil || exponent.Sign() >= 0 {
		return nil, 0, false
	}
	absExponent := new(big.Rat).Neg(exponent)
	if absExponent.Denom().Cmp(big.NewInt(2)) != 0 || absExponent.Num().Bit(0) == 0 {
		return nil, 0, false
	}
	mBig := new(big.Int).Sub(absExponent.Num(), big.NewInt(1))
	mBig.Quo(mBig, big.NewInt(2))
	m, err := bigIntToIntChecked(mBig, "symmetric quadratic pole order")
	if err != nil || m < 0 {
		return nil, 0, false
	}
	return power.Left, m, true
}

type symmetricQuadraticIntegralKey struct {
	degree    int
	poleOrder int
}

type symmetricQuadraticBasisTerm struct {
	xPower int
	qPower int
}

// symmetricQuadraticLaurent is an exact Laurent polynomial in the constant c.
type symmetricQuadraticLaurent map[int]*big.Rat

type symmetricQuadraticPrimitive struct {
	terms map[symmetricQuadraticBasisTerm]symmetricQuadraticLaurent
	base  symmetricQuadraticLaurent
}

func newSymmetricQuadraticPrimitive() *symmetricQuadraticPrimitive {
	return &symmetricQuadraticPrimitive{
		terms: make(map[symmetricQuadraticBasisTerm]symmetricQuadraticLaurent),
		base:  make(symmetricQuadraticLaurent),
	}
}

func (p *symmetricQuadraticPrimitive) addBasis(term symmetricQuadraticBasisTerm, coeff *big.Rat, cShift int) {
	if p == nil || coeff == nil || coeff.Sign() == 0 {
		return
	}
	if p.terms[term] == nil {
		p.terms[term] = make(symmetricQuadraticLaurent)
	}
	p.terms[term].add(cShift, coeff)
}

func (p *symmetricQuadraticPrimitive) addScaled(other *symmetricQuadraticPrimitive, scale *big.Rat, cShift int) {
	if p == nil || other == nil || scale == nil || scale.Sign() == 0 {
		return
	}
	for term, coeff := range other.terms {
		if p.terms[term] == nil {
			p.terms[term] = make(symmetricQuadraticLaurent)
		}
		p.terms[term].addScaled(coeff, scale, cShift)
	}
	p.base.addScaled(other.base, scale, cShift)
}

func (p *symmetricQuadraticPrimitive) isZero() bool {
	if p == nil {
		return true
	}
	if !p.base.isZero() {
		return false
	}
	for _, coeff := range p.terms {
		if !coeff.isZero() {
			return false
		}
	}
	return true
}

func (p symmetricQuadraticLaurent) add(exponent int, coeff *big.Rat) {
	if coeff == nil || coeff.Sign() == 0 {
		return
	}
	if p[exponent] == nil {
		p[exponent] = new(big.Rat)
	}
	p[exponent].Add(p[exponent], coeff)
	if p[exponent].Sign() == 0 {
		delete(p, exponent)
	}
}

func (p symmetricQuadraticLaurent) addScaled(other symmetricQuadraticLaurent, scale *big.Rat, shift int) {
	for exponent, coeff := range other {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		p.add(exponent+shift, new(big.Rat).Mul(coeff, scale))
	}
}

func (p symmetricQuadraticLaurent) isZero() bool {
	for _, coeff := range p {
		if coeff != nil && coeff.Sign() != 0 {
			return false
		}
	}
	return true
}

type symmetricQuadraticHighPoleReducer struct {
	a    *big.Rat
	memo map[symmetricQuadraticIntegralKey]*symmetricQuadraticPrimitive
}

func (r *symmetricQuadraticHighPoleReducer) reduce(degree, poleOrder int) *symmetricQuadraticPrimitive {
	if r == nil || r.a == nil || r.a.Sign() == 0 || degree < 0 || poleOrder < 0 {
		return nil
	}
	key := symmetricQuadraticIntegralKey{degree: degree, poleOrder: poleOrder}
	if cached := r.memo[key]; cached != nil {
		return cached
	}
	out := newSymmetricQuadraticPrimitive()
	switch {
	case degree == 0 && poleOrder == 0:
		out.base.add(0, big.NewRat(1, 1))
	case degree == 0:
		odd := int64(2*poleOrder - 1)
		out.addBasis(symmetricQuadraticBasisTerm{xPower: 1, qPower: poleOrder}, big.NewRat(1, odd), -1)
		out.addScaled(r.reduce(0, poleOrder-1), big.NewRat(int64(2*poleOrder-2), odd), -1)
	case degree == 1 && poleOrder == 0:
		out.addBasis(symmetricQuadraticBasisTerm{xPower: 0, qPower: 0}, new(big.Rat).Inv(r.a), 0)
	case degree == 1:
		den := new(big.Rat).Mul(big.NewRat(int64(2*poleOrder-1), 1), r.a)
		out.addBasis(symmetricQuadraticBasisTerm{xPower: 0, qPower: poleOrder}, new(big.Rat).Neg(new(big.Rat).Inv(den)), 0)
	case poleOrder == 0:
		den := new(big.Rat).Mul(big.NewRat(int64(degree), 1), r.a)
		out.addBasis(symmetricQuadraticBasisTerm{xPower: degree - 1, qPower: 0}, new(big.Rat).Inv(den), 0)
		scale := new(big.Rat).Quo(big.NewRat(int64(1-degree), 1), den)
		out.addScaled(r.reduce(degree-2, 0), scale, 1)
	default:
		invA := new(big.Rat).Inv(r.a)
		out.addScaled(r.reduce(degree-2, poleOrder-1), invA, 0)
		out.addScaled(r.reduce(degree-2, poleOrder), new(big.Rat).Neg(invA), 1)
	}
	r.memo[key] = out
	return out
}

func (p *symmetricQuadraticPrimitive) toAST(q, c ast.Expr, a *big.Rat, variable string) ast.Expr {
	if p == nil || q == nil || c == nil || a == nil || a.Sign() == 0 {
		return nil
	}
	keys := make([]symmetricQuadraticBasisTerm, 0, len(p.terms))
	for key, coeff := range p.terms {
		if !coeff.isZero() {
			keys = append(keys, key)
		}
	}
	sort.Slice(keys, func(i, j int) bool {
		if keys[i].qPower != keys[j].qPower {
			return keys[i].qPower > keys[j].qPower
		}
		return keys[i].xPower > keys[j].xPower
	})

	var result ast.Expr
	for _, key := range keys {
		coeff := p.terms[key].toAST(c)
		basis := symmetricQuadraticBasisAST(q, variable, key)
		if coeff == nil || basis == nil {
			return nil
		}
		result = addExpr(result, mulExpr(coeff, basis))
	}
	if !p.base.isZero() {
		coeff := p.base.toAST(c)
		base := symmetricQuadraticBaseIntegralAST(q, c, a, variable)
		if coeff == nil || base == nil {
			return nil
		}
		result = addExpr(result, mulExpr(coeff, base))
	}
	return rewriteNeutralElements(result)
}

func symmetricQuadraticBasisAST(q ast.Expr, variable string, term symmetricQuadraticBasisTerm) ast.Expr {
	if q == nil || term.xPower < 0 || term.qPower < 0 {
		return nil
	}
	xPart := powExpr(ast.NewVariable(variable), int64(term.xPower))
	radical := ast.NewCall("sqrt", cloneExprAST(q))
	numerator := mulExpr(xPart, radical)
	if term.qPower == 0 {
		return numerator
	}
	return ast.NewDiv(numerator, powExpr(cloneExprAST(q), int64(term.qPower)))
}

func symmetricQuadraticBaseIntegralAST(q, c ast.Expr, a *big.Rat, variable string) ast.Expr {
	if q == nil || c == nil || a == nil || a.Sign() == 0 {
		return nil
	}
	x := ast.NewVariable(variable)
	if a.Sign() < 0 {
		absA := new(big.Rat).Neg(a)
		sqrtA := ast.NewCall("sqrt", ast.NewNumberLiteral(absA))
		arg := ast.NewDiv(mulExpr(x, sqrtA), ast.NewCall("sqrt", cloneExprAST(c)))
		return ast.NewDiv(ast.NewCall("arcsin", arg), ast.NewCall("sqrt", ast.NewNumberLiteral(absA)))
	}
	sqrtA := ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).Set(a)))
	arg := ast.NewDiv(mulExpr(x, sqrtA), ast.NewCall("sqrt", cloneExprAST(c)))
	return ast.NewDiv(ast.NewCall("asinh", arg), ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).Set(a))))
}

func (p symmetricQuadraticLaurent) toAST(c ast.Expr) ast.Expr {
	if c == nil || p.isZero() {
		return nil
	}
	if square, ok := exactSquareOfQuadraticConstant(c); ok {
		p = p.reduceByQuadraticConstant(square)
	}
	exponents := make([]int, 0, len(p))
	for exponent, coeff := range p {
		if coeff != nil && coeff.Sign() != 0 {
			exponents = append(exponents, exponent)
		}
	}
	sort.Sort(sort.Reverse(sort.IntSlice(exponents)))
	var out ast.Expr
	for _, exponent := range exponents {
		coeff := p[exponent]
		term := ast.Expr(ast.NewNumberLiteral(new(big.Rat).Set(coeff)))
		if exponent > 0 {
			term = mulExpr(term, powExpr(cloneExprAST(c), int64(exponent)))
		} else if exponent < 0 {
			term = ast.NewDiv(term, powExpr(cloneExprAST(c), int64(-exponent)))
		}
		out = addExpr(out, term)
	}
	return rewriteNeutralElements(out)
}

// exactSquareOfQuadraticConstant recognizes the common coefficient-field
// presentation c=sqrt(r). Laurent coefficients can then be reduced modulo
// c^2-r, keeping every coefficient in the exact basis {1,c}.
func exactSquareOfQuadraticConstant(expr ast.Expr) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "sqrt") || len(call.Args) != 1 {
		return nil, false
	}
	square, ok := extractNumericConstant(call.Args[0])
	if !ok || square == nil || square.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Set(square), true
}

func (p symmetricQuadraticLaurent) reduceByQuadraticConstant(square *big.Rat) symmetricQuadraticLaurent {
	if square == nil || square.Sign() == 0 {
		return p
	}
	out := make(symmetricQuadraticLaurent)
	for exponent, coeff := range p {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		quotient, remainder := floorDivByTwo(exponent)
		scale := rationalIntegerPower(square, quotient)
		out.add(remainder, new(big.Rat).Mul(coeff, scale))
	}
	return out
}

func floorDivByTwo(value int) (quotient, remainder int) {
	quotient = value / 2
	remainder = value % 2
	if remainder < 0 {
		quotient--
		remainder += 2
	}
	return quotient, remainder
}

func rationalIntegerPower(base *big.Rat, exponent int) *big.Rat {
	if exponent == 0 {
		return big.NewRat(1, 1)
	}
	absExponent := exponent
	if absExponent < 0 {
		absExponent = -absExponent
	}
	result := big.NewRat(1, 1)
	factor := new(big.Rat).Set(base)
	for absExponent > 0 {
		if absExponent&1 == 1 {
			result.Mul(result, factor)
		}
		absExponent >>= 1
		if absExponent > 0 {
			factor.Mul(factor, factor)
		}
	}
	if exponent < 0 {
		result.Inv(result)
	}
	return result
}
