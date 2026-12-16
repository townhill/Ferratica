package polynomial

// Moebius reduction of powers of linear forms with symbolic exponents whose sum is an integer
// (RUBI 1.1.1.1 lines 3149-3157, 1.1.1.2 lines 131-147):
//
//	(a+b*x)^m*(c+d*x)^n*(e+f*x)^(-3-m-n),  (a+b*x)^3*(c+d*x)^(-4-m)*(e+f*x)^m*(g+h*x),  (a+b*x)^m*(A+B*x)/((c+d*x)^m*(e+f*x)).
//
// Let LA = a+b*x, LB = e+f*x, Delta = b*e-a*f (nonzero) and t = LA/LB. Exactly, as rational identities in x,
//
//	x = (e*t-a)/(b-f*t),  LB = Delta/(b-f*t),  dx = Delta/(b-f*t)^2 dt,
//	c+d*x = (alpha+beta*t)/(b-f*t),  alpha = b*c-a*d, beta = d*e-c*f,   A+B*x = (gamma+delta*t)/(b-f*t).
//
// Powers of those equal quantities differ only by a locally constant unit (Corless-Jeffrey, The Unwinding
// Number, Thm 1 p.30): each ratio such as LA^m/(t^m*LB^m) has zero logarithmic derivative. The answer keeps
// every such ratio rho explicitly, so d/dx[rho*G(t(x))] = rho*G'(t)*t' and the integrand equals
// rho*J(t)*t' where J is the image below. With LA = t*LB:
//
//   - two symbolic bases LA^eA*LB^eB, eA+eB = j0 an integer, integer-exponent factors M_j^k_j:
//     J = Delta^(j0+1) t^eA (b-f*t)^(-j0-sum k_j-2) prod (gamma_j+delta_j*t)^k_j, with rho = LA^eA/(t^eA*LB^eA).
//   - three symbolic bases LA^m*(c+d*x)^n*LB^p, m+n+p = -k an integer: J = Delta^(m+p+1) t^m (alpha+beta*t)^n
//     (b-f*t)^(k-2-sum k_j) prod (gamma_j+delta_j*t)^k_j, with rho = rho1*rho2*rho3 as in mobiusRho3.
//
// The image integrates (a) for t^eA times a rational function with integer exponents, by the Gauss engine
// gauss2F1RationalSymbolicPowerCandidate (partial fractions, DLMF 15.2.1 termwise, NIST 15.5.1); (b) for
// t^m (alpha+beta*t)^n times a polynomial in t, term by term by the generalized binomial route
// (integrate_sympow_b20_binomial.go). Everything ships only on the certificate against the ORIGINAL integrand.

import (
	"math/big"

	"ferratica/ast"
)

// maxMobiusPolyDegree bounds the degree of the polynomial cofactor expanded in t (a cost guard, CLAUDE.md §7).
const maxMobiusPolyDegree = 8

type mobiusLinear struct{ a, b ast.Expr } // a + b*x

func spPolyMul(p, q []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(p)+len(q)-1)
	for i := range out {
		out[i] = sfbpZero()
	}
	for i, x := range p {
		for j, y := range q {
			out[i+j] = ast.NewAdd(out[i+j], ast.NewMul(cloneExprAST(x), cloneExprAST(y)))
		}
	}
	return out
}

// mobiusPolyPow returns lin^k as coefficients in t, lin = c0 + c1*t.
func mobiusPolyPow(c0, c1 ast.Expr, k int64) []ast.Expr {
	out := []ast.Expr{sfbpOne()}
	for i := int64(0); i < k; i++ {
		out = spPolyMul(out, []ast.Expr{c0, c1})
	}
	return out
}

func spMinusOne() ast.Expr { return ast.NewInteger(big.NewInt(-1)) }

// mobiusSplit classifies the factors: symbolic linear bases, integer-exponent linear factors, a constant.
type mobiusSplit struct {
	sym    []int
	ints   []int
	const_ ast.Expr
}

func mobiusClassify(factors []spFactor, variable string, eng *sfbpEngine) (mobiusSplit, bool) {
	var sp mobiusSplit
	for i, f := range factors {
		if !containsVariable(f.base, variable) {
			term := cloneExprAST(f.base)
			if f.exp != nil {
				term = ast.NewPower(term, cloneExprAST(f.exp))
			}
			if sp.const_ == nil {
				sp.const_ = term
			} else {
				sp.const_ = ast.NewMul(sp.const_, term)
			}
			continue
		}
		if _, _, ok := spLinearParts(f.base, variable, eng); !ok {
			return sp, false
		}
		if spIsIntegerExponent(f.exp) {
			sp.ints = append(sp.ints, i)
		} else {
			sp.sym = append(sp.sym, i)
		}
	}
	return sp, true
}

// mobiusGeometry holds the exact change of variable for LA = a+b*x, LB = e+f*x.
type mobiusGeometry struct {
	variable string
	eng      *sfbpEngine
	la, lb   ast.Expr
	a, b     ast.Expr
	e, f     ast.Expr
	delta    ast.Expr
	tExpr    ast.Expr
}

func newMobiusGeometry(la, lb ast.Expr, variable string, eng *sfbpEngine) (*mobiusGeometry, bool) {
	a, b, okA := spLinearParts(la, variable, eng)
	e, f, okB := spLinearParts(lb, variable, eng)
	if !okA || !okB {
		return nil, false
	}
	delta := eng.tidy(ast.NewSub(ast.NewMul(cloneExprAST(b), cloneExprAST(e)), ast.NewMul(cloneExprAST(a), cloneExprAST(f))))
	if sfbpIsZero(delta) {
		return nil, false
	}
	return &mobiusGeometry{variable: variable, eng: eng, la: la, lb: lb, a: a, b: b, e: e, f: f, delta: delta,
		tExpr: ast.NewDiv(cloneExprAST(la), cloneExprAST(lb))}, true
}

// image returns (c0, c1) with (c0 + c1*t)/(b-f*t) = A+D*x, i.e. gamma = A*b-D*a and delta = D*e-A*f.
func (g *mobiusGeometry) image(base ast.Expr) (c0, c1 ast.Expr, ok bool) {
	a, d, ok := spLinearParts(base, g.variable, g.eng)
	if !ok {
		return nil, nil, false
	}
	c0 = g.eng.tidy(ast.NewSub(ast.NewMul(cloneExprAST(a), cloneExprAST(g.b)), ast.NewMul(cloneExprAST(d), cloneExprAST(g.a))))
	c1 = g.eng.tidy(ast.NewSub(ast.NewMul(cloneExprAST(d), cloneExprAST(g.e)), ast.NewMul(cloneExprAST(a), cloneExprAST(g.f))))
	return c0, c1, true
}

// bMinusFT is b - f*t.
func (g *mobiusGeometry) bMinusFT(t ast.Expr) ast.Expr {
	return ast.NewSub(cloneExprAST(g.b), ast.NewMul(cloneExprAST(g.f), t))
}

// unitRatio is X^p / (Y^p) written as a ratio of two powers of equal-valued bases.
func unitRatio(x, y, p ast.Expr) ast.Expr {
	return ast.NewDiv(ast.NewPower(cloneExprAST(x), cloneExprAST(p)), ast.NewPower(cloneExprAST(y), cloneExprAST(p)))
}

func exprInt(e ast.Expr, eng *sfbpEngine) (int64, bool) {
	return sfbpSmallInteger(eng.tidy(e))
}

// sympowMobiusCandidates returns candidate answers (see the file comment).
func sympowMobiusCandidates(factors []spFactor, variable string, params []string) []string {
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	sp, ok := mobiusClassify(factors, variable, eng)
	if !ok || sp.const_ != nil && containsVariable(sp.const_, variable) {
		return nil
	}
	switch len(sp.sym) {
	case 2:
		return mobiusTwoSymbolic(factors, sp, variable, params, eng)
	case 3:
		return mobiusThreeSymbolic(factors, sp, variable, params, eng)
	}
	return nil
}

func mobiusConst(sp mobiusSplit) ast.Expr {
	if sp.const_ == nil {
		return sfbpOne()
	}
	return sp.const_
}

// mobiusIntegerFactors folds the integer-exponent factors into the exponent of (b-f*t) and a list of
// (gamma+delta*t)^k pieces.
type mobiusIntPiece struct {
	c0, c1 ast.Expr
	k      int64
}

func mobiusIntFactors(factors []spFactor, sp mobiusSplit, g *mobiusGeometry) ([]mobiusIntPiece, int64, bool) {
	var pieces []mobiusIntPiece
	var sumK int64
	for _, i := range sp.ints {
		k, ok := sfbpSmallInteger(factors[i].exponent())
		if !ok {
			return nil, 0, false
		}
		c0, c1, okI := g.image(factors[i].base)
		if !okI {
			return nil, 0, false
		}
		pieces = append(pieces, mobiusIntPiece{c0: c0, c1: c1, k: k})
		sumK += k
	}
	return pieces, sumK, true
}

func mobiusTwoSymbolic(factors []spFactor, sp mobiusSplit, variable string, params []string, eng *sfbpEngine) []string {
	var out []string
	for _, order := range [][2]int{{0, 1}, {1, 0}} {
		iA, iB := sp.sym[order[0]], sp.sym[order[1]]
		eA, eB := factors[iA].exponent(), factors[iB].exponent()
		j0, ok := exprInt(ast.NewAdd(cloneExprAST(eA), cloneExprAST(eB)), eng)
		if !ok {
			continue
		}
		g, okG := newMobiusGeometry(factors[iA].base, factors[iB].base, variable, eng)
		if !okG {
			continue
		}
		pieces, sumK, okP := mobiusIntFactors(factors, sp, g)
		if !okP {
			continue
		}
		if ans, ok := mobiusTwoAnswer(g, pieces, eA, mobiusConst(sp), j0, -j0-sumK-2, params); ok {
			out = append(out, ans)
		}
	}
	return out
}

// mobiusTwoAnswer integrates J = t^eA (b-f*t)^s prod (c0+c1*t)^k and assembles rho*Delta^(j0+1)*G(t).
func mobiusTwoAnswer(g *mobiusGeometry, pieces []mobiusIntPiece, eA, cst ast.Expr, j0, s int64, params []string) (string, bool) {
	tv := freshVariableName("t", ast.NewMul(g.la, g.lb))
	t := ast.NewVar(tv)
	image := ast.Expr(ast.NewPower(t, cloneExprAST(eA)))
	if s != 0 {
		image = ast.NewMul(image, ast.NewPower(g.bMinusFT(ast.NewVar(tv)), ast.NewInteger(big.NewInt(s))))
	}
	for _, p := range pieces {
		if p.k != 0 {
			image = ast.NewMul(image, ast.NewPower(ast.NewAdd(cloneExprAST(p.c0), ast.NewMul(cloneExprAST(p.c1), ast.NewVar(tv))), ast.NewInteger(big.NewInt(p.k))))
		}
	}
	text, ok := gauss2F1RationalSymbolicPowerCandidate(image, tv)
	if !ok {
		return "", false
	}
	parsed, okP := sfbpParse(text)
	if !okP {
		return "", false
	}
	G := substituteSymbolAST(parsed, tv, cloneExprAST(g.tExpr))
	rho := ast.NewDiv(ast.NewPower(cloneExprAST(g.la), cloneExprAST(eA)),
		ast.NewMul(ast.NewPower(cloneExprAST(g.tExpr), cloneExprAST(eA)), ast.NewPower(cloneExprAST(g.lb), cloneExprAST(eA))))
	scale := ast.NewPower(cloneExprAST(g.delta), ast.NewInteger(big.NewInt(j0+1)))
	return formatExpr(ast.NewMul(ast.NewMul(cst, rho), ast.NewMul(scale, G))), true
}
