package polynomial

import (
	"math/big"

	"ferratica/ast"
	"ferratica/parser"
)

// The radical that integrateByUnlikeRadicalBaseChange takes as the new variable u, with C(x, radical) = C(u):
//
//	affine      u = L^(1/n), L = alpha*x+beta:          x = (u^n-beta)/alpha
//	Moebius     u = (P/Q)^(1/n), P and Q affine:        x = (delta*u^n-beta)/(alpha-gamma*u^n)
//	quadratic   sqrt(Q), Q = a*x^2+b*x+c, by Euler's substitutions:
//	            a = r^2:                                u = r*x+sqrt(Q), x = (u^2-c)/(2*r*u+b)
//	            Q(p) = g^2 for a rational p:            u = (sqrt(Q)-g)/(x-p),
//	                                                    x = (2*g*u-p*u^2-a*p-b)/(a-u^2)
//
// In the quadratic case sqrt(Q) = u-r*x, or g+u*(x-p), by the definition of u, so its powers are rational in u
// and no branch is chosen. These are the curves of genus 0 with a rational point; without such a point
// (sqrt(3-x^2)) there is no change of variable over C(params).
//
// The first two kinds substitute as integrate_linear_radical_reparametrization.go does, the quadratic one here.
type radicalBaseChange struct {
	info *linearRadicandRadicals // radicand, root index n and the radical as written
	u    ast.Expr                // u in terms of x
	// In the image the new variable has the name of the old one.
	xOfU, dxdu ast.Expr
	rootOfU    ast.Expr // sqrt(Q) in terms of u; nil for the first two kinds
	others     []ast.Expr
}

// unlikeRadicalBaseChange chooses the radical, or reports that e does not have the shape described in
// integrate_unlike_radicals.go. The first kind that occurs is taken, in the order above, which is the order of
// the degrees of x in u; within a kind the highest root index, which leaves the extension of lowest degree over
// C(u); and of those the first in the text.
func unlikeRadicalBaseChange(e ast.Expr, variable string) (*radicalBaseChange, bool) {
	if !radicalInsideSum(e, variable) {
		return nil, false
	}
	radicands, indices, spellings, _ := collectInnermostRadicals(e, variable)
	byRadicand := map[string][]int64{}
	var order []ast.Expr
	higherRoot := false
	for i, r := range radicands {
		key := formatExpr(r)
		if _, seen := byRadicand[key]; !seen {
			order = append(order, r)
		}
		byRadicand[key] = append(byRadicand[key], indices[i])
		higherRoot = higherRoot || indices[i] > 2
	}
	if len(order) < 2 || !higherRoot {
		return nil, false
	}
	for _, kind := range []func(ast.Expr, string, []int64, map[string]bool) (*radicalBaseChange, bool){
		affineBaseChange, moebiusBaseChange, quadraticBaseChange,
	} {
		var best *radicalBaseChange
		for _, r := range order {
			c, ok := kind(r, variable, byRadicand[formatExpr(r)], spellings)
			if ok && (best == nil || c.info.n > best.info.n) {
				best = c
			}
		}
		if best != nil {
			for _, r := range order {
				if r != best.info.radicand {
					best.others = append(best.others, r)
				}
			}
			return best, true
		}
	}
	return nil, false
}

func affineBaseChange(radicand ast.Expr, variable string, indices []int64, spellings map[string]bool) (*radicalBaseChange, bool) {
	info, ok := newLinearRadicandRadicals(radicand, variable, indices, spellings)
	if !ok {
		return nil, false
	}
	x, dx := linearRadicalSubstitution(info, variable)
	return &radicalBaseChange{info: info, u: info.display, xOfU: x, dxdu: dx}, true
}

func moebiusBaseChange(radicand ast.Expr, variable string, indices []int64, spellings map[string]bool) (*radicalBaseChange, bool) {
	quotient, ok := radicand.(*ast.BinaryExpr)
	if !ok || quotient.Op != ast.BinaryDiv {
		return nil, false
	}
	n, ok := commonRootIndex(indices)
	if !ok {
		return nil, false
	}
	m, ok := newMobiusRadicalReparam(quotient.Left, quotient.Right, variable, n)
	if !ok {
		return nil, false
	}
	x, dx, _ := m.substitution(variable)
	info := &linearRadicandRadicals{radicand: radicand, n: n, display: radicandRootDisplay(radicand, n, spellings)}
	return &radicalBaseChange{info: info, u: info.display, xOfU: x, dxdu: dx}, true
}

// commonRootIndex is the lcm of the indices, bounded by maxLinearRadicalReparametrizationIndex.
func commonRootIndex(indices []int64) (int64, bool) {
	n := int64(1)
	for _, m := range indices {
		n = n / gcdInt64(n, m) * m
		if n > maxLinearRadicalReparametrizationIndex {
			return 0, false
		}
	}
	return n, true
}

func quadraticBaseChange(radicand ast.Expr, variable string, indices []int64, spellings map[string]bool) (*radicalBaseChange, bool) {
	if n, ok := commonRootIndex(indices); !ok || n != 2 {
		return nil, false
	}
	value, ok := pwcRationalFunc(radicand)
	if !ok || polyMVDependsOnVar(value.Den, variable) {
		return nil, false
	}
	q := PolyMVToPolyOverField(value.Num, variable)
	if q == nil || q.Degree() != 2 {
		return nil, false
	}
	den := NewRationalFunc(value.Den, polyOne)
	coefficient := func(j int) *RationalFunc { return coeffAtPolyOverField(q, j).Div(den).Simplify() }
	a, b, c := coefficient(2), coefficient(1), coefficient(0)
	if b.Mul(b).Sub(NewRationalFuncFromInt(4).Mul(a).Mul(c)).Simplify().IsZero() {
		return nil, false // a square: sqrt(Q)/(x-p) is a constant
	}
	u := NewRationalFunc(NewPolyVar(variable), polyOne)
	root := ast.Expr(ast.NewCall("sqrt", cloneExprAST(radicand)))
	if !spellings["sqrt"] {
		root = radicandRootDisplay(radicand, 2, spellings)
	}
	two := NewRationalFuncFromInt(2)

	var x, s, dx *RationalFunc
	var inX ast.Expr
	if r, square := rationalSquareRootOf(a); square {
		// x = (u^2-c)/d, s = u-r*x = (r*u^2+b*u+r*c)/d, dx/du = 2*s/d, with d = 2*r*u+b.
		d := two.Mul(r).Mul(u).Add(b)
		x = u.Mul(u).Sub(c).Div(d)
		s = u.Sub(r.Mul(x))
		dx = two.Mul(s).Div(d)
		inX = ast.NewAdd(ast.NewMul(rationalFuncAST(r), ast.NewVariable(variable)), root)
	} else {
		qa, okA := ratValueIfConstant(a)
		qb, okB := ratValueIfConstant(b)
		qc, okC := ratValueIfConstant(c)
		if !okA || !okB || !okC {
			return nil, false
		}
		p0, g0, ok := findBoundedExactRationalPointOnQuadratic(qa, qb, qc)
		if !ok {
			return nil, false
		}
		// x-p = (2*g*u-2*a*p-b)/d, s = g+u*(x-p), dx/du = 2*s/d, with d = a-u^2.
		p, g := NewRationalConst(p0), NewRationalConst(g0)
		d := a.Sub(u.Mul(u))
		shift := two.Mul(g).Mul(u).Sub(two.Mul(a).Mul(p)).Sub(b).Div(d)
		x = p.Add(shift)
		s = g.Add(u.Mul(shift))
		dx = two.Mul(s).Div(d)
		inX = ast.NewDiv(ast.NewSub(root, rationalFuncAST(g)), ast.NewSub(ast.NewVariable(variable), rationalFuncAST(p)))
	}
	x, s, dx = x.Simplify(), s.Simplify(), dx.Simplify()
	// s^2 = Q(x(u)), exactly.
	if !a.Mul(x).Add(b).Mul(x).Add(c).Sub(s.Mul(s)).Simplify().IsZero() {
		return nil, false
	}
	out := &radicalBaseChange{
		info: &linearRadicandRadicals{radicand: radicand, n: 2, display: root},
		u:    addNumericTerms(simplifyOutputAST(inX, variable)),
		xOfU: rationalFuncAST(x), dxdu: rationalFuncAST(dx), rootOfU: rationalFuncAST(s),
	}
	if out.xOfU == nil || out.dxdu == nil || out.rootOfU == nil {
		return nil, false
	}
	return out, true
}

// rationalSquareRootOf is the nonnegative square root of a rational number that is a square.
func rationalSquareRootOf(r *RationalFunc) (*RationalFunc, bool) {
	q, ok := ratValueIfConstant(r)
	if !ok || q.Sign() == 0 {
		return nil, false
	}
	root, ok := rationalSquareRoot(q)
	if !ok {
		return nil, false
	}
	return NewRationalConst(root), true
}

// rationalFuncAST reads the printed form of r, or returns nil.
func rationalFuncAST(r *RationalFunc) ast.Expr {
	e, errs := parser.Parse(r.String())
	if len(errs) > 0 {
		return nil
	}
	return e
}

// image writes f(x) dx in terms of u.
func (c *radicalBaseChange) image(f ast.Expr, variable string) ast.Expr {
	pulled := ast.Expr(nil)
	if c.rootOfU == nil {
		pulled = pullBackToRadicalVariable(f, variable, c.info, variable, c.xOfU)
	} else {
		pulled = c.pullBackQuadratic(f, variable)
	}
	return addNumericTerms(ast.NewMul(pulled, cloneExprAST(c.dxdu)))
}

// pullBackQuadratic replaces Q^(k/2) by s(u)^k and every other x by x(u).
func (c *radicalBaseChange) pullBackQuadratic(e ast.Expr, variable string) ast.Expr {
	if rad, k, _, _, ok := radicalOfVariable(e, variable); ok && formatExpr(rad) == formatExpr(c.info.radicand) {
		if k == 1 {
			return cloneExprAST(c.rootOfU)
		}
		return ast.NewPower(cloneExprAST(c.rootOfU), ast.NewNumberLiteral(big.NewRat(k, 1)))
	}
	pull := func(n ast.Expr) ast.Expr { return c.pullBackQuadratic(n, variable) }
	switch t := e.(type) {
	case *ast.Symbol:
		if t.Name == variable {
			return cloneExprAST(c.xOfU)
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = pull(a)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: pull(t.Left), Right: pull(t.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: pull(t.Expr)}
	}
	return e
}

// pushForward writes an answer in u in terms of x. A radical of B(x(u)) for another radicand B of the request
// is the radical of B(x): the same number.
func (c *radicalBaseChange) pushForward(answer ast.Expr, variable string) ast.Expr {
	if c.rootOfU == nil {
		return pushForwardRadicalVariable(answer, variable, c.info)
	}
	values := make([]*RationalFunc, len(c.others))
	for i, b := range c.others {
		values[i], _ = pwcRationalFunc(substituteSymbolAST(cloneExprAST(b), variable, c.xOfU))
	}
	var push func(ast.Expr) ast.Expr
	push = func(e ast.Expr) ast.Expr {
		if rad, k, n, _, ok := radicalOfVariable(e, variable); ok {
			if r, rational := pwcRationalFunc(rad); rational {
				for i, v := range values {
					if v != nil && r.Sub(v).Simplify().IsZero() {
						return ast.NewPower(cloneExprAST(c.others[i]), ast.NewNumberLiteral(big.NewRat(k, n)))
					}
				}
			}
		}
		switch t := e.(type) {
		case *ast.Symbol:
			if t.Name == variable {
				return cloneExprAST(c.u)
			}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = push(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: push(t.Left), Right: push(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: push(t.Expr)}
		}
		return e
	}
	return push(answer)
}
