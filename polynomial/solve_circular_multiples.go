package polynomial

import (
	"math/big"
	"slices"

	"ferratica/ast"
)

// Equations in sin, cos and tan of several multiples of one argument, cos(2*x) = sin(x).
//
// With g the common part of the arguments, sin(n*g) and cos(n*g) are polynomials in sin(g) and cos(g), and
// tan(n*g) is their quotient. Modulo sin^2 + cos^2 = 1 the numerator is written in one of the two functions
// where that is possible, and otherwise its irreducible factors are solved one by one. The expansions are
// identities, so only the denominators of tan remain to be checked, as the guards cos(n*g) of the equation.

const maxCircularMultiple = 12

// solveCircularMultiples solves f = 0 when its kernels ks are circular functions of integer multiples of one
// argument. handled is false for any other equation.
func (s *eqSolver) solveCircularMultiples(f ast.Expr, x string, ks []int, kernels map[int]ast.Expr, depth int) (solutions []string, handled bool, err error) {
	g := newSpGens()
	var base *spPoly
	ratios := map[int]*big.Rat{}
	for _, gi := range ks {
		p, err := spFromAST(kernels[gi].(*ast.CallExpr).Args[0], g, true)
		if err != nil {
			return nil, false, nil
		}
		if base == nil {
			base = p
		}
		q, ok := spRationalRatio(p, base)
		if !ok {
			return nil, false, nil
		}
		ratios[gi] = q
	}
	// The ratios are integer multiples of their greatest common divisor.
	common := new(big.Rat)
	for _, q := range ratios {
		common = ratGCD(common, q)
	}
	unit := base.clone()
	unit.scaleBy(common)
	unitText, _ := unit.format(g)
	arg, err := parseStandaloneExpr(unitText)
	if err != nil {
		return nil, false, nil
	}
	sine, cosine := s.freshSymbol("solveSine"), s.freshSymbol("solveCosine")
	forms := map[string]ast.Expr{}
	for _, gi := range ks {
		n := new(big.Rat).Quo(ratios[gi], common)
		if new(big.Int).Abs(n.Num()).Cmp(big.NewInt(maxCircularMultiple)) > 0 {
			return nil, false, nil
		}
		call := kernels[gi].(*ast.CallExpr)
		sin, cos := multipleAngle(int(n.Num().Int64()), ast.NewVariable(sine), ast.NewVariable(cosine))
		forms[ast.Format(call)] = map[string]ast.Expr{"sin": sin, "cos": cos, "tan": ast.NewDiv(sin, cos), "cot": ast.NewDiv(cos, sin)}[call.Callee.Name]
	}
	expanded := mapExprAST(f, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok {
			if form := forms[ast.Format(call)]; form != nil {
				return form
			}
		}
		return n
	})
	h := newSpGens()
	frac, err := spFractionFromAST(expanded, solveSymbolLeaf(h))
	if err != nil {
		return nil, false, nil
	}
	if frac.den.hasGenerator(h, sine, cosine) {
		s.clearedPole = true
	}
	num, _ := spCancelCommonFactor(frac.num, frac.den, h)
	inSine, inCosine := num.reduceSquare(h, cosine, sine), num.reduceSquare(h, sine, cosine)
	num = inSine
	if inSine.hasGenerator(h, cosine) && !inCosine.hasGenerator(h, sine) {
		num = inCosine
	}
	if num.isZero() {
		return nil, true, errSolveReducesToZero
	}
	factors := []spPolyFactor{{poly: num, mult: 1}}
	if num.hasGenerator(h, sine) && num.hasGenerator(h, cosine) {
		if _, factors, err = spFactorize(num, h); err != nil {
			return nil, false, nil
		}
	}
	for _, factor := range factors {
		if !factor.poly.hasGenerator(h, sine, cosine) {
			continue
		}
		text, _ := factor.poly.format(h)
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, false, nil
		}
		e = substituteSymbolAST(e, sine, ast.NewCall("sin", arg))
		e = substituteSymbolAST(e, cosine, ast.NewCall("cos", arg))
		found, err := s.solve(e, x, depth+1)
		if err != nil {
			return nil, true, err
		}
		for _, solution := range found {
			if !slices.Contains(solutions, solution) {
				solutions = append(solutions, solution)
			}
		}
	}
	return solutions, true, nil
}

// multipleAngle gives sin(n*g) and cos(n*g) from s = sin(g) and c = cos(g).
func multipleAngle(n int, s, c ast.Expr) (sin, cos ast.Expr) {
	number := func(k int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(k, 1)) }
	sin, cos = number(0), number(1)
	for range max(n, -n) {
		sin, cos = ast.NewAdd(ast.NewMul(sin, c), ast.NewMul(cos, s)), ast.NewSub(ast.NewMul(cos, c), ast.NewMul(sin, s))
	}
	if n < 0 {
		sin = ast.NewMul(number(-1), sin)
	}
	return sin, cos
}

func (p *spPoly) hasGenerator(g *spGens, names ...string) bool {
	for _, name := range names {
		if gi, ok := g.index[name]; ok {
			if _, degree := spCoefficientsIn(p, gi); degree > 0 {
				return true
			}
		}
	}
	return false
}

// reduceSquare replaces name^2 by 1 - other^2.
func (p *spPoly) reduceSquare(g *spGens, name, other string) *spPoly {
	gi, ok := g.index[name]
	if !ok {
		return p
	}
	oi, err := g.intern(other, false, true)
	if err != nil {
		return p
	}
	square, _ := spGen(oi).pow(2)
	square = spConst(big.NewRat(1, 1)).add(square, -1)
	parts, _ := spCoefficientsIn(p, gi)
	out := spZero()
	for d, c := range parts {
		power, err := square.pow(d / 2)
		if err != nil {
			return p
		}
		term, err := c.mul(power)
		if err == nil && d%2 == 1 {
			term, err = term.mul(spGen(gi))
		}
		if err != nil {
			return p
		}
		out = out.add(term, 1)
	}
	return out
}
