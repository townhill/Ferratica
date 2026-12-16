package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// rationalTrigAlgebraicPoles performs partial fractions over K, then computes
// each principal part in K[z]/D(z). This avoids arithmetic in the compositum of
// all radical roots, including the artificial sqrt(a^2) sign choices that a
// direct quadratic factorization introduces for rational poles.
//
// The computation is independent of kind: the principal parts and the explicit roots
// are those of the rational cofactor alone, and kind (sin, cos, sinh or cosh) enters only
// through rationalTrigPolynomialPrimitive and rationalTrigPolePrimitive, with
// phase = offset + slope*root for the pole factor w = x - root (beta = 1).
func rationalTrigAlgebraicPoles(numAST, denAST, theta, slope, offset ast.Expr, kind, variable string) (string, bool) {
	fb := NewFieldBuilder(variable)
	num, numOK := polynomialNumeratorOverSharedParameterField(numAST, variable, fb)
	den, denOK := polynomialNumeratorOverSharedParameterField(denAST, variable, fb)
	if !numOK || !denOK || num == nil || den == nil || den.IsZero() {
		return "", false
	}
	pf, ok := rationalTrigExplicitPartialFractions(num, denAST, variable, fb)
	if !ok {
		var err error
		pf, err = fullPartialFractionFromNumDen(num, den)
		if err != nil || pf == nil {
			return "", false
		}
	}
	factors := make([]*PolyOverField, len(pf.Terms))
	for i, term := range pf.Terms {
		factors[i] = term.Denominator
	}
	if !certifyHyperexpAffinePartialFractions(num, den, pf, factors) {
		return "", false
	}
	var terms []ast.Expr
	if poly := pf.PolynomialPart; poly != nil {
		for degree := 0; degree <= poly.Degree(); degree++ {
			coeff := coeffAtPolyOverField(poly, degree)
			if coeff.IsZero() {
				continue
			}
			c, ok := rationalFuncDisplayAST(coeff)
			if !ok {
				return "", false
			}
			terms = append(terms, ast.NewMul(c, rationalTrigPolynomialPrimitive(kind, theta, slope, degree, variable)))
		}
	}
	for _, term := range pf.Terms {
		roots, ok := rationalTrigFactorRoots(term.Denominator)
		if !ok {
			return "", false
		}
		for j, numerator := range term.Numerators {
			if numerator == nil || numerator.IsZero() {
				continue
			}
			coefficients, ok := rationalTrigPrincipalParts(numerator, term.Denominator, j+1)
			if !ok {
				return "", false
			}
			for _, root := range roots {
				w := ast.NewSub(ast.NewVariable(variable), cloneExprAST(root))
				phase := ast.NewAdd(cloneExprAST(offset), ast.NewMul(cloneExprAST(slope), cloneExprAST(root)))
				for k, coefficient := range coefficients {
					if coefficient.IsZero() {
						continue
					}
					c, ok := polyOverFieldEvalAST(coefficient, root)
					if !ok {
						return "", false
					}
					terms = append(terms, ast.NewMul(c, rationalTrigPolePrimitive(kind, theta, slope, ast.NewNumberLiteral(big.NewRat(1, 1)), phase, w, j+1-k)))
				}
			}
		}
	}
	if len(terms) == 0 {
		return "", false
	}
	return fb.FormatWithSubstitution(formatExpr(rewriteNeutralElements(joinAdditiveExprs(terms)))), true
}

// Written factors need not be factored over Q(params): the polynomial
// factorizer over Q deliberately rejects symbolic coefficients. Preserve the
// supplied factorization, merging proportional bases and accounting for units.
func rationalTrigExplicitPartialFractions(num *PolyOverField, denAST ast.Expr, variable string, fb *FieldBuilder) (*PartialFractionResult, bool) {
	var factors []*PolyOverField
	var orders []int
	unit := rationalOne
	register := func(p *PolyOverField, order int) {
		for i, factor := range factors {
			if factor.Sub(p).IsZero() {
				orders[i] += order
				return
			}
		}
		factors = append(factors, p)
		orders = append(orders, order)
	}
	appendSimple := func(p *PolyOverField, order int) bool {
		p = scalePolyOverField(p, p.LeadingCoeff().Inv())
		if p.Degree() == 0 {
			return true
		}
		if coeffAtPolyOverField(p, 0).IsZero() {
			min := p.Degree()
			for term := p.Head; term != nil; term = term.Next {
				if term.Exp < min {
					min = term.Exp
				}
			}
			xPower := NewPolyOverFieldMonomial(variable, rationalOne, min)
			q, rem, err := PolyDivide(p, xPower)
			if err != nil || !rem.IsZero() {
				return false
			}
			register(NewPolyOverFieldVar(variable), min*order)
			p = q
			if p.Degree() == 0 {
				return true
			}
		}
		if _, ok := rationalTrigFactorRoots(p); !ok {
			return false
		}
		register(p, order)
		return true
	}
	var collect func(ast.Expr, int) bool
	collect = func(e ast.Expr, order int) bool {
		if b, ok := e.(*ast.BinaryExpr); ok {
			if b.Op == ast.BinaryMul {
				return collect(b.Left, order) && collect(b.Right, order)
			}
			if b.Op == ast.BinaryPow {
				if n, ok := extractNumericConstant(b.Right); ok && n.IsInt() && n.Sign() > 0 && n.Num().IsInt64() {
					return collect(b.Left, order*int(n.Num().Int64()))
				}
			}
		}
		p, ok := polynomialNumeratorOverSharedParameterField(e, variable, fb)
		if !ok || p == nil || p.IsZero() {
			return false
		}
		lc := p.LeadingCoeff()
		unit = unit.Mul(powRationalFunc(lc, order))
		if p.Degree() == 0 {
			return true
		}
		p = scalePolyOverField(p, lc.Inv())
		// Normalizing a substitution image expands its denominator. Recover
		// multiplicity layers with Yun, without asking the Q-only factorizer
		// to factor symbolic coefficients. A monomial times a binomial can
		// then be split exactly by polynomial division.
		if _, ok := rationalTrigFactorRoots(p); ok {
			return appendSimple(p, order)
		}
		layers, err := Squarefree(p)
		if err != nil {
			return false
		}
		for i := 1; i < len(layers); i++ {
			if layers[i] == nil || layers[i].IsZero() {
				return false
			}
			if !appendSimple(layers[i], order*i) {
				return false
			}
		}
		return true
	}
	if !collect(denAST, 1) || len(factors) == 0 {
		return nil, false
	}
	pf, err := PartialFraction(scalePolyOverField(num, unit.Inv()), factors, orders)
	return pf, err == nil && pf != nil
}

// Principal parts of N(x)/D(x)^order at every simple root z of D. In the
// quotient ring, D(z+t)=t*Q(t), so the first order coefficients of
// N(z+t)*Q(t)^(-order) give all negative Laurent coefficients exactly.
func rationalTrigPrincipalParts(num, den *PolyOverField, order int) ([]*PolyOverField, bool) {
	reduce := func(p *PolyOverField) (*PolyOverField, bool) {
		r, err := polyReduceMod(p, den)
		return r, err == nil && r != nil
	}
	q := make([]*PolyOverField, order)
	d := den
	for j := 0; j < order; j++ {
		var err error
		d, err = d.Differentiate()
		if err != nil {
			return nil, false
		}
		var ok bool
		q[j], ok = reduce(scalePolyOverField(d, factorialRationalFunc(j+1).Inv()))
		if !ok {
			return nil, false
		}
	}
	inv0, err := PolyModInverse(q[0], den)
	if err != nil {
		return nil, false
	}
	if check, ok := reduce(q[0].Mul(inv0).Sub(NewPolyOverFieldConst(rationalOne))); !ok || !check.IsZero() {
		return nil, false
	}
	inv := make([]*PolyOverField, order)
	inv[0] = inv0
	for j := 1; j < order; j++ {
		sum := NewPolyOverFieldZero()
		for k := 1; k <= j; k++ {
			sum = sum.Add(q[k].Mul(inv[j-k]))
		}
		var ok bool
		inv[j], ok = reduce(scalePolyOverField(sum.Mul(inv0), NewRationalConst(big.NewRat(-1, 1))))
		if !ok {
			return nil, false
		}
	}
	mul := func(a, b []*PolyOverField) ([]*PolyOverField, bool) {
		out := make([]*PolyOverField, order)
		for j := range out {
			sum := NewPolyOverFieldZero()
			for k := 0; k <= j; k++ {
				sum = sum.Add(a[k].Mul(b[j-k]))
			}
			var ok bool
			out[j], ok = reduce(sum)
			if !ok {
				return nil, false
			}
		}
		return out, true
	}
	nseries := make([]*PolyOverField, order)
	d = num
	for j := range nseries {
		var ok bool
		nseries[j], ok = reduce(scalePolyOverField(d, factorialRationalFunc(j).Inv()))
		if !ok {
			return nil, false
		}
		d, err = d.Differentiate()
		if err != nil {
			return nil, false
		}
	}
	out := nseries
	for j := 0; j < order; j++ {
		var ok bool
		out, ok = mul(out, inv)
		if !ok {
			return nil, false
		}
	}
	return out, true
}

func rationalTrigFactorRoots(p *PolyOverField) ([]ast.Expr, bool) {
	n := p.Degree()
	if n < 1 {
		return nil, false
	}
	constant, ok := rationalFuncDisplayAST(coeffAtPolyOverField(p, 0))
	if !ok {
		return nil, false
	}
	leading, ok := rationalFuncDisplayAST(p.LeadingCoeff())
	if !ok {
		return nil, false
	}
	if n == 1 {
		return []ast.Expr{rewriteNeutralElements(ast.NewDiv(negateExprAST(constant), leading))}, true
	}
	binomial := true
	for j := 1; j < n; j++ {
		binomial = binomial && coeffAtPolyOverField(p, j).IsZero()
	}
	if binomial {
		base := ast.NewDiv(negateExprAST(constant), leading)
		root := ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(1, int64(n))))
		roots := make([]ast.Expr, n)
		for j := range roots {
			var unity ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
			if j != 0 {
				// Principal (-1)^(2*j/n) is exp(2*pi*i*j/n), an exact
				// root of unity. Unlike cos(float64(pi)*2*j/n), its
				// defining algebraic relation survives precision refinement.
				unity = ast.NewPower(ast.NewNumberLiteral(big.NewRat(-1, 1)), ast.NewNumberLiteral(big.NewRat(int64(2*j), int64(n))))
			}
			roots[j] = rewriteNeutralElements(ast.NewMul(cloneExprAST(root), unity))
		}
		return roots, true
	}
	if n == 2 {
		linear, ok := rationalFuncDisplayAST(coeffAtPolyOverField(p, 1))
		if !ok {
			return nil, false
		}
		disc := ast.NewSub(positiveIntegerPowerAST(linear, 2), ast.NewMul(ast.NewNumberLiteral(big.NewRat(4, 1)), ast.NewMul(cloneExprAST(constant), cloneExprAST(leading))))
		sq := ast.NewCall("sqrt", disc)
		den := ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), leading)
		return []ast.Expr{ast.NewDiv(ast.NewAdd(negateExprAST(cloneExprAST(linear)), cloneExprAST(sq)), cloneExprAST(den)), ast.NewDiv(ast.NewSub(negateExprAST(linear), sq), den)}, true
	}
	return nil, false
}
