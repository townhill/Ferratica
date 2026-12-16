package polynomial

// Case of three symbolic bases in the Moebius reduction (see integrate_sympow_b20_mobius.go):
//
//	LA^m * L2^n * LB^p * (integer-exponent linear factors),  m+n+p = -k.
//
// With LA = t*LB, L2 = (alpha+beta*t)/(b-f*t) and LB = Delta/(b-f*t) the three locally constant units are
//
//	rho1 = LA^m/(t^m*LB^m),  rho2 = L2^n/((alpha+beta*t)^n*(b-f*t)^(-n)),  rho3 = LB^(m+p)/(Delta^(m+p)*(b-f*t)^(-(m+p)))
//
// (each a ratio of powers of equal-valued bases, hence zero logarithmic derivative), and
// (b-f*t)^(-n)*(b-f*t)^(-(m+p)) = (b-f*t)^k exactly. So the integrand is
// rho1*rho2*rho3*Delta^(m+p+1) t^m (alpha+beta*t)^n (b-f*t)^(k-2-sum k_j) prod (gamma_j+delta_j*t)^k_j * t'.
// A polynomial cofactor (exponent k-2-sum k_j >= 0 and every k_j >= 0) is expanded in t and each term
// t^(m+i)*(alpha+beta*t)^n integrated by the generalized binomial route; a pole in t (an Appell F1 case)
// is declined, "not handled".

import (
	"math/big"

	"ferratica/ast"
)

func mobiusThreeSymbolic(factors []spFactor, sp mobiusSplit, variable string, params []string, eng *sfbpEngine) []string {
	var out []string
	perms := [][3]int{{0, 1, 2}, {1, 0, 2}, {0, 2, 1}, {2, 0, 1}, {1, 2, 0}, {2, 1, 0}}
	for _, pm := range perms {
		i1, i2, i3 := sp.sym[pm[0]], sp.sym[pm[1]], sp.sym[pm[2]]
		if ans, ok := mobiusThreeAnswer(factors, sp, i1, i2, i3, variable, params, eng); ok {
			out = append(out, ans)
		}
		if len(out) > 0 {
			break
		}
	}
	return out
}

// mobiusPolyCofactor expands (b-f*t)^s prod (c0+c1*t)^k with nonnegative exponents.
func mobiusPolyCofactor(g *mobiusGeometry, pieces []mobiusIntPiece, s int64, eng *sfbpEngine) ([]ast.Expr, bool) {
	if s < 0 {
		return nil, false
	}
	negF := eng.tidy(ast.NewMul(spMinusOne(), cloneExprAST(g.f)))
	poly := mobiusPolyPow(cloneExprAST(g.b), negF, s)
	for _, p := range pieces {
		if p.k < 0 {
			return nil, false
		}
		poly = spPolyMul(poly, mobiusPolyPow(p.c0, p.c1, p.k))
	}
	if len(poly) > maxMobiusPolyDegree+1 {
		return nil, false
	}
	out := make([]ast.Expr, len(poly))
	for i, c := range poly {
		out[i] = eng.tidy(c)
	}
	return out, true
}

func mobiusThreeAnswer(factors []spFactor, sp mobiusSplit, i1, i2, i3 int, variable string, params []string, eng *sfbpEngine) (string, bool) {
	m, n, p := factors[i1].exponent(), factors[i2].exponent(), factors[i3].exponent()
	kSum, ok := exprInt(ast.NewAdd(ast.NewAdd(cloneExprAST(m), cloneExprAST(n)), cloneExprAST(p)), eng)
	if !ok {
		return "", false
	}
	g, okG := newMobiusGeometry(factors[i1].base, factors[i3].base, variable, eng)
	if !okG {
		return "", false
	}
	pieces, sumK, okP := mobiusIntFactors(factors, sp, g)
	if !okP {
		return "", false
	}
	s := -kSum - 2 - sumK
	var poleTerm ast.Expr // r/(b-f*t) when s = -1
	var poly []ast.Expr
	var okC bool
	if s == -1 {
		poly, poleTerm, okC = mobiusSimplePole(g, pieces, eng)
	} else {
		poly, okC = mobiusPolyCofactor(g, pieces, s, eng)
	}
	if !okC {
		return "", false
	}
	c0, c1, okI := g.image(factors[i2].base)
	if !okI {
		return "", false
	}
	tv := freshVariableName("t", ast.NewMul(g.la, g.lb))
	var total ast.Expr
	if poleTerm != nil {
		f3, okF := mobiusPolePiece(g, tv, m, n, c0, c1)
		if !okF {
			return "", false
		}
		total = ast.NewMul(poleTerm, f3)
	}
	for i, coef := range poly {
		if sfbpIsZero(coef) {
			continue
		}
		piece, okPiece := mobiusBinomialPiece(tv, m, n, c0, c1, int64(i), params, g.tExpr)
		if !okPiece {
			return "", false
		}
		term := ast.NewMul(coef, piece)
		if total == nil {
			total = term
		} else {
			total = ast.NewAdd(total, term)
		}
	}
	if total == nil {
		return "", false
	}
	return formatExpr(mobiusAssemble3(g, sp, factors[i2].base, m, n, p, c0, c1, total)), true
}

// mobiusBinomialPiece integrates t^(m+i)*(c0+c1*t)^n by the generalized binomial route and writes it in x.
func mobiusBinomialPiece(tv string, m, n, c0, c1 ast.Expr, i int64, params []string, tExpr ast.Expr) (ast.Expr, bool) {
	t := ast.NewVar(tv)
	exp := ast.NewAdd(cloneExprAST(m), ast.NewInteger(big.NewInt(i)))
	piece := ast.NewMul(ast.NewPower(t, exp), ast.NewPower(ast.NewAdd(cloneExprAST(c0), ast.NewMul(cloneExprAST(c1), ast.NewVar(tv))), cloneExprAST(n)))
	pieceText := formatExpr(piece)
	for _, cand := range sympowBinomialCandidates(piece, tv, append(append([]string(nil), params...), tv)) {
		if !verifyHypergeometricAnswerByComplexAD(pieceText, cand, tv).Certifies() {
			continue
		}
		parsed, ok := sfbpParse(cand)
		if !ok {
			continue
		}
		return substituteSymbolAST(parsed, tv, cloneExprAST(tExpr)), true
	}
	return nil, false
}

func mobiusAssemble3(g *mobiusGeometry, sp mobiusSplit, l2, m, n, p, c0, c1, total ast.Expr) ast.Expr {
	t := g.tExpr
	mp := ast.NewAdd(cloneExprAST(m), cloneExprAST(p))
	bft := g.bMinusFT(cloneExprAST(t))
	rho1 := ast.NewDiv(ast.NewPower(cloneExprAST(g.la), cloneExprAST(m)),
		ast.NewMul(ast.NewPower(cloneExprAST(t), cloneExprAST(m)), ast.NewPower(cloneExprAST(g.lb), cloneExprAST(m))))
	rho2 := ast.NewDiv(ast.NewPower(cloneExprAST(l2), cloneExprAST(n)),
		ast.NewMul(ast.NewPower(ast.NewAdd(cloneExprAST(c0), ast.NewMul(cloneExprAST(c1), cloneExprAST(t))), cloneExprAST(n)),
			ast.NewPower(cloneExprAST(bft), ast.NewMul(spMinusOne(), cloneExprAST(n)))))
	rho3 := ast.NewDiv(ast.NewPower(cloneExprAST(g.lb), cloneExprAST(mp)),
		ast.NewMul(ast.NewPower(cloneExprAST(g.delta), cloneExprAST(mp)), ast.NewPower(cloneExprAST(bft), ast.NewMul(spMinusOne(), cloneExprAST(mp)))))
	scale := ast.NewPower(cloneExprAST(g.delta), ast.NewAdd(cloneExprAST(mp), sfbpOne()))
	return ast.NewMul(mobiusConst(sp), ast.NewMul(ast.NewMul(ast.NewMul(rho1, rho2), ast.NewMul(rho3, scale)), total))
}

// mobiusSimplePole writes prod (c0+c1*t)^k / (b-f*t) = polynomial + r/(b-f*t): with rho0 = b/f,
// P(t) = (t-rho0)*Q0(t) + r (synthetic division), so P/(b-f*t) = -Q0/f + r/(b-f*t).
func mobiusSimplePole(g *mobiusGeometry, pieces []mobiusIntPiece, eng *sfbpEngine) ([]ast.Expr, ast.Expr, bool) {
	p := []ast.Expr{sfbpOne()}
	for _, pc := range pieces {
		if pc.k < 0 {
			return nil, nil, false
		}
		p = spPolyMul(p, mobiusPolyPow(pc.c0, pc.c1, pc.k))
	}
	d := len(p) - 1
	if d > maxMobiusPolyDegree {
		return nil, nil, false
	}
	rho0 := ast.NewDiv(cloneExprAST(g.b), cloneExprAST(g.f))
	q := make([]ast.Expr, d)
	acc := ast.Expr(cloneExprAST(p[d]))
	for i := d - 1; i >= 0; i-- {
		q[i] = acc
		acc = ast.NewAdd(cloneExprAST(p[i]), ast.NewMul(cloneExprAST(rho0), cloneExprAST(q[i])))
	}
	out := make([]ast.Expr, 0, d)
	for _, c := range q {
		out = append(out, eng.tidy(ast.NewDiv(ast.NewMul(spMinusOne(), c), cloneExprAST(g.f))))
	}
	if len(out) == 0 {
		out = []ast.Expr{sfbpZero()}
	}
	return out, eng.tidy(acc), true
}

// mobiusPolePiece integrates t^m*(c0+c1*t)^n/(b-f*t) by the three-linear Appell F1 route.
func mobiusPolePiece(g *mobiusGeometry, tv string, m, n, c0, c1 ast.Expr) (ast.Expr, bool) {
	t := ast.NewVar(tv)
	piece := ast.NewDiv(ast.NewMul(ast.NewPower(t, cloneExprAST(m)), ast.NewPower(ast.NewAdd(cloneExprAST(c0), ast.NewMul(cloneExprAST(c1), ast.NewVar(tv))), cloneExprAST(n))),
		g.bMinusFT(ast.NewVar(tv)))
	text, ok := appellF1ThreeLinearCandidate(piece, tv)
	if !ok {
		return nil, false
	}
	parsed, okP := sfbpParse(text)
	if !okP {
		return nil, false
	}
	return substituteSymbolAST(parsed, tv, cloneExprAST(g.tExpr)), true
}
