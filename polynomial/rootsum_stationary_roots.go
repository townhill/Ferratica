package polynomial

// Root sums whose defining polynomial mentions the integration variable through a LOCALLY CONSTANT
// coefficient (Ferratica-ewku2).
//
// THE SHAPE. After the exponent-lattice normalisation of dependent symbolic powers, the primitive of
// (c*x)^(-1-5/4*n)/(a+b*x^n) is printed as a rational part plus
//
//	Σ_{z: n^4*c^4*a^9*z^4 + K^20*b^5 = 0} z*log(...),   K = exp(((1/4)*n)*(log(x) - log(x*c))).
//
// K is a constant of the differential field, D(K) = K*(n/4)*(1/x - c/(x*c)) = 0, but it is not a
// constant FUNCTION: on principal branches log(x*c) = log(x) + log(c) + 2*pi*i*K0(log(x) + log(c)) with
// K0 the unwinding number (Corless-Jeffrey 1996, eq. 5 p.29 and Theorem 1 p.30), so
// K = c^(-n/4)*exp(-2*pi*i*(n/4)*K0) takes a different constant value on each region of the x-plane
// where K0 does. It therefore cannot be rendered as c^(-n/4), and the polynomial really does mention x.
//
// WHY THE VERIFIER DECLINED. Its derivative formula holds each root fixed (INVARIANT 1 of
// rsEnv.evalBlock), which it guaranteed syntactically: a defining polynomial that mentions the variable
// declined, at every layer. That is sufficient and far from necessary.
//
// WHAT IS PROVED HERE, PER SAMPLE. Let P(z; x) be the printed polynomial and z_i(x) its roots near a
// sample x0, all simple. The implicit function theorem gives z_i'(x0) = -P_x/P_z at (z_i(x0), x0). If
// P_x vanishes at every root, every z_i'(x0) = 0 and
//
//	d/dx Σ_i c(z_i(x), x)*log(v(z_i(x), x)) at x0  =  Σ_i d/dx [c(z_i(x0), x)*log(v(z_i(x0), x))] at x0,
//
// which is exactly the derivative at x0 of the root sum over the FROZEN polynomial P(z; x0). So the
// sample is evaluated with the block's polynomial frozen at x0 (the variable replaced by the sample's
// exact value), and every existing evaluator, guard and tolerance applies to it unchanged: the frozen
// polynomial does not mention the variable.
//
// HOW THE PREMISE IS CHECKED. A sufficient condition is used, which is also what makes the freeze cheap:
// every maximal subexpression of P that mentions the variable and not z (K^20*b^5 above) is evaluated
// once at 256 bits as a dual number in x, must have a vanishing derivative there (rsRootStationaryBits),
// and is replaced by its value. Then P_x = 0 identically in z at x0, in particular at every root. A
// polynomial whose roots really move, Σ_{z: z^2 - x = 0}, has the subexpression x with derivative 1 and
// fails by 190 bits; its samples are unusable, never a match. The replaced values are the ones the
// 256-bit evaluator would compute at every evaluation of P, so the frozen polynomial is the printed one
// at x0, bit for bit, and its roots are validated against it as always (rsRecoverRoots).
//
// The roots are recovered per sample and not per binding, because they differ between the regions
// where the unwinding number differs. Only blocks that mention the variable pay for that.

import (
	"math/big"

	"ferratica/ast"
)

// rsRootStationaryBits: a subexpression u of P counts as locally constant at the sample x when
// |u'|*|x| <= 2^-this * |u|, i.e. when a relative change of x moves it by less than 2^-this of itself.
// A locally constant coefficient misses zero by the rounding of its own derivative only (2^-250 or so
// at 256 bits).
const rsRootStationaryBits = 190

// rsBlocksMentionVariable reports whether any block's defining polynomial mentions the variable.
func rsBlocksMentionVariable(blocks []numericRootSumBlock, variable string) bool {
	if variable == "" {
		return false
	}
	for _, b := range blocks {
		if exprMentionsSymbol(b.rootPoly, variable) {
			return true
		}
	}
	return false
}

// rsFrozenPolynomialsForSymbolCheck returns the blocks with the variable of every defining polynomial
// replaced by 1, for rsCheckSymbols only: that check refuses a polynomial that mentions the variable,
// and all its other rules are about names, which the replacement does not touch.
func rsFrozenPolynomialsForSymbolCheck(blocks []numericRootSumBlock, variable string) []numericRootSumBlock {
	out := make([]numericRootSumBlock, len(blocks))
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	for i, b := range blocks {
		if exprMentionsSymbol(b.rootPoly, variable) {
			b.rootPoly = substituteSymbolAST(cloneExprAST(b.rootPoly), variable, one)
		}
		out[i] = b
	}
	return out
}

// rsFreezeBlocksAt returns, for one binding and one sample x, the blocks with every defining polynomial
// that mentions the variable frozen at x, and the validated roots of every block. static holds the
// per-binding roots of the blocks that do not mention the variable (nil entries for the others).
//
// ok=false makes the sample unusable. It is returned when a frozen polynomial's roots cannot be
// recovered and validated (rsRecoverRoots), when P_x does not vanish at some root (the roots move
// with x: the fixed-root derivative formula would be wrong), or when a branch-sensitive function
// inside the polynomial is evaluated within rsCutTol of its cut (the sheet, and with it the constant,
// would be decided by rounding).
func rsFreezeBlocksAt(blocks []numericRootSumBlock, static []rsBlockRoots, binding map[string]complex128,
	variable string, x complex128) (frozen []numericRootSumBlock, roots []rsBlockRoots, ok bool) {
	defer func() {
		if recover() != nil {
			frozen, roots, ok = nil, nil, false
		}
	}()
	xb, okX := rsBigFromComplex(x)
	if !okX {
		return nil, nil, false
	}
	env, okEnv := newRsBigEnv(binding)
	if !okEnv {
		return nil, nil, false
	}
	env.syms[variable] = rsBigDual{xb, rsBigOne()}
	frozen = make([]numericRootSumBlock, len(blocks))
	roots = make([]rsBlockRoots, len(blocks))
	for i, b := range blocks {
		if !exprMentionsSymbol(b.rootPoly, variable) {
			if i >= len(static) || len(static[i].r64) == 0 {
				return nil, nil, false
			}
			frozen[i], roots[i] = b, static[i]
			continue
		}
		fb := b
		var okF bool
		if fb.rootPoly, okF = rsFreezeExprAt(b.rootPoly, b.zVar, variable, env, rsBigAbs(xb)); !okF {
			return nil, nil, false
		}
		r64, r256, okR := rsRecoverRoots(fb, binding, variable)
		if !okR || !rsPolynomialOffCutsAt(b, r64, binding, variable, x) {
			return nil, nil, false
		}
		frozen[i], roots[i] = fb, rsBlockRoots{r64: r64, r256: r256}
	}
	return frozen, roots, true
}

// rsFreezeExprAt returns e with every maximal subexpression that mentions the variable and not zVar
// replaced by its 256-bit value at the sample (env binds the variable as the dual number (x, 1)).
// ok=false when such a subexpression does not evaluate, is not locally constant at the sample
// (rsRootStationaryBits), or when the variable and zVar meet in a node that is not arithmetic.
func rsFreezeExprAt(e ast.Expr, zVar, variable string, env *rsBigEnv, xAbs *big.Float) (ast.Expr, bool) {
	if e == nil || !exprMentionsSymbol(e, variable) {
		return e, true
	}
	if !exprMentionsSymbol(e, zVar) {
		u, ok := env.evalTop(e)
		if !ok {
			return nil, false
		}
		moved := rsBFloat().Mul(rsBigAbs(u.d), xAbs)
		allowed := rsBFloat().Mul(rsBigAbs(u.v), rsPow2(rsRootStationaryBits))
		if moved.Cmp(allowed) > 0 {
			return nil, false
		}
		return &ast.ComplexLiteral{Real: rsBFloat().Set(u.v.re), Imag: rsBFloat().Set(u.v.im)}, true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		x, ok := rsFreezeExprAt(n.Expr, zVar, variable, env, xAbs)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: x}, true
	case *ast.BinaryExpr:
		l, ok1 := rsFreezeExprAt(n.Left, zVar, variable, env, xAbs)
		r, ok2 := rsFreezeExprAt(n.Right, zVar, variable, env, xAbs)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	}
	// A function of both z and the variable is not a polynomial coefficient.
	return nil, false
}

// rsPolynomialOffCutsAt evaluates blk's printed polynomial in float64 at the sample, at one root, and
// reports whether every branch-sensitive function inside it stayed rsCutTol away from its principal
// cut. The coefficients do not depend on z, so one root sees every cut they can meet.
func rsPolynomialOffCutsAt(blk numericRootSumBlock, roots []complex128, binding map[string]complex128,
	variable string, x complex128) bool {
	if len(roots) == 0 {
		return false
	}
	env := newRsEnv([]numericRootSumBlock{blk}, nil, variable)
	for k, v := range binding {
		env.syms[k] = rsConst(v)
	}
	env.syms[variable] = rsDual{x, 1}
	env.syms[blk.zVar] = rsConst(roots[0])
	if v, ok := env.rsEval(blk.rootPoly); !ok || !rsFinite(v) {
		return false
	}
	return env.minCut >= rsCutTol
}
