// Half-angle and shifted-mode setup: the decomposition of the integrand and the radical prepass.

package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

type ellipticParts struct {
	cx       *ekCtx
	mode     ellipticMode
	F        talg
	T        ekPoly
	TAST     ast.Expr // T as written; sqrt(TAST) is the radical of the answer
	lc       ast.Expr // locally constant factor, nil for 1
	arg      ast.Expr
	wExpr    ast.Expr
	phi      ast.Expr
	jac      ast.Expr
	basis    [4]ast.Expr
	m, t0    *RationalFunc
	variable string
	// rename maps stand-in symbols of K (the branch points of the two-radical route) back to expressions of the
	// caller's parameters; applied to the finished answer (integrate_trig_elliptic_tworad.go).
	rename map[string]ast.Expr
}

func ellipticProductAST(atoms []ellipticAtom) ast.Expr {
	var prod ast.Expr
	for _, a := range atoms {
		if prod == nil {
			prod = cloneExprAST(a.base)
		} else {
			prod = ast.NewMul(prod, cloneExprAST(a.base))
		}
	}
	return prod
}

func ellipticDecompose(cx *ekCtx, expr ast.Expr, variable string, mode ellipticMode) (*ellipticParts, error) {
	cx.e1 = mode == ellipticModeCos || mode == ellipticModeSin
	if mode == ellipticModeShift && cx.tower == nil {
		cx.tower = ekSigmaTower() // sigma = 1/sqrt(2) with its relation: normal forms a + b sigma
	}
	if err := ellipticRadicalPrepass(cx, expr, variable, mode); err != nil {
		return nil, err
	}
	ev := &ellipticEval{cx: cx, variable: variable, mode: mode}
	val, err := ev.eval(expr)
	if err != nil {
		return nil, err
	}
	if ev.arg == nil || len(ev.atoms) == 0 {
		return nil, errEllipticDecline
	}
	// sqrt(X_i)^m_i = X_i^((m_i - par_i)/2) sqrt(X_i)^par_i: the integer part joins the value, and the
	// atoms with odd m_i form the joint radicand X = prod X_i, sqrt(X) being the radical of the answer.
	// The joint radicand X decides the mode (X or 1/X linear in w), so it is formed first and the
	// integer powers of the atoms, whose negative ones are inversions through the norm over
	// Q(parameters), are computed only for a mode that can succeed (RUBI 4.7.6
	// sec(u)^(1/2)/(a+b*sec(u)+c*tan(u))^(1/2) spent minutes inverting a radicand of a mode that then
	// declined on X).
	var odd []ellipticAtom
	var xprod talg
	for i, at := range ev.atoms {
		m := val.rad[i]
		if ((m%2)+2)%2 != 1 {
			continue
		}
		if len(odd) == 0 {
			xprod = at.x
		} else {
			pr, err := algMul(cx, xprod, at.x)
			if err != nil {
				return nil, err
			}
			xprod = pr
		}
		odd = append(odd, at)
	}
	if len(odd) == 0 {
		return nil, errEllipticDecline
	}
	bprod := ellipticProductAST(odd)
	var T ekPoly
	var tAST ast.Expr
	var tInv *talg
	if lin, ok := xprod.linearOf(cx); ok {
		T, tAST = lin, bprod
	} else if !xprod.inKW() {
		return nil, errEllipticDecline // 1/X is then outside K(w), never linear (talg.inKW)
	} else if inv, err := algInv(cx, xprod); err == nil {
		lin, ok := inv.linearOf(cx)
		if !ok {
			return nil, errEllipticDecline
		}
		// sqrt(X) = sqrt(1/T) = T^-1 sqrt(T)
		ti, err := algInv(cx, algFromKW(ekwPoly(lin)))
		if err != nil {
			return nil, err
		}
		tInv = &ti
		T, tAST = lin, ast.NewDiv(sfbpOne(), bprod)
	} else {
		return nil, errEllipticDecline
	}
	inverted := tInv != nil
	// sqrt(X_i)^m_i = X_i^((m_i - par_i)/2) sqrt(X_i)^par_i: the integer part joins the value.
	f := val.a
	for i, at := range ev.atoms {
		m := val.rad[i]
		par := ((m % 2) + 2) % 2
		if m == par {
			continue
		}
		pw, err := algPow(cx, at.x, (m-par)/2)
		if err != nil {
			return nil, err
		}
		if f, err = algMul(cx, f, pw); err != nil {
			return nil, err
		}
	}
	if inverted {
		var err error
		if f, err = algMul(cx, f, *tInv); err != nil {
			return nil, err
		}
	}
	if len(T) != 2 {
		return nil, errEllipticDecline
	}
	t0, t1 := ev.reduceSigma(T[0]), ev.reduceSigma(T[1])
	T = ekPoly{t0, t1}
	if t0.IsZero() || t1.IsZero() {
		return nil, errEllipticDecline
	}
	inv0, err := ekInv(cx, t0)
	if err != nil {
		return nil, err
	}
	m := ekNeg(ekMul(cx, t1, inv0))
	if ekEq(cx, m, ekConst(1)) {
		return nil, errEllipticDecline
	}
	// The locally constant factor prod sqrt(base_i) / sqrt(X) over the odd atoms, X written as sqrt(TAST)
	// (or Bprod*sqrt(TAST) when T = 1/X). A single base read directly needs none.
	var lc ast.Expr
	if len(odd) > 1 || inverted {
		num := ast.Expr(sfbpOne())
		for _, at := range odd {
			num = ast.NewMul(num, ast.NewCall("sqrt", cloneExprAST(at.base)))
		}
		rad := ast.Expr(ast.NewCall("sqrt", cloneExprAST(tAST)))
		if inverted {
			rad = ast.NewMul(cloneExprAST(bprod), rad)
		}
		lc = ast.NewDiv(num, rad)
	}
	pAST, ok := sfbpParse(computeDerivative(ev.arg, variable))
	if !ok || containsVariable(pAST, variable) {
		return nil, errEllipticDecline
	}
	u := ev.arg
	sinU, cosU := ast.NewCall("sin", cloneExprAST(u)), ast.NewCall("cos", cloneExprAST(u))
	two := ast.NewInteger(big.NewInt(2))
	half := func(e ast.Expr) ast.Expr { return ast.NewDiv(e, two) }
	root2half := ast.NewDiv(ast.NewCall("sqrt", two), two)
	parts := &ellipticParts{cx: cx, mode: mode, F: f, T: T, TAST: tAST, lc: lc, arg: u, m: m, t0: t0, variable: variable}
	switch mode {
	case ellipticModeCos:
		parts.wExpr = half(ast.NewSub(sfbpOne(), cosU))
		parts.phi = half(cloneExprAST(u))
		parts.jac = ast.NewDiv(two, pAST)
		parts.basis[3] = half(sinU)
	case ellipticModeSin:
		parts.wExpr = half(ast.NewSub(sfbpOne(), sinU))
		parts.phi = half(ast.NewSub(cloneExprAST(u), ast.NewDiv(ast.NewVar("pi"), two)))
		parts.jac = ast.NewDiv(two, pAST)
		parts.basis[3] = ast.NewMul(ast.NewInteger(big.NewInt(-1)), half(cosU))
	case ellipticModeSq:
		parts.wExpr = ast.NewPower(sinU, two)
		parts.phi = cloneExprAST(u)
		parts.jac = ast.NewDiv(sfbpOne(), pAST)
		parts.basis[1] = sinU
		parts.basis[2] = cosU
		parts.basis[3] = ast.NewMul(cloneExprAST(sinU), cloneExprAST(cosU))
	default: // ellipticModeShift: phi = u - pi/4, sin u = (S + C)/sqrt(2), cos u = (C - S)/sqrt(2)
		parts.wExpr = half(ast.NewSub(sfbpOne(), ast.NewCall("sin", ast.NewMul(two, cloneExprAST(u)))))
		parts.phi = ast.NewSub(cloneExprAST(u), ast.NewDiv(ast.NewVar("pi"), ast.NewInteger(big.NewInt(4))))
		parts.jac = ast.NewDiv(sfbpOne(), pAST)
		parts.basis[1] = ast.NewMul(root2half, ast.NewSub(cloneExprAST(sinU), cloneExprAST(cosU)))
		parts.basis[2] = ast.NewMul(cloneExprAST(root2half), ast.NewAdd(cloneExprAST(sinU), cloneExprAST(cosU)))
		parts.basis[3] = half(ast.NewSub(ast.NewPower(cloneExprAST(sinU), two), ast.NewPower(cloneExprAST(cosU), two)))
	}
	return parts, nil
}

// ellipticRadicalPrepass is a cheap necessary test before the full evaluation of a mode: the bases of the
// radical factors alone must contain a non-empty subset whose product (the joint radicand of the odd
// ones) or its inverse is linear in w. A mode where no subset qualifies cannot succeed, and the full
// evaluation (inverses of elements with parameters) is where the arithmetic is expensive.
func ellipticRadicalPrepass(cx *ekCtx, expr ast.Expr, variable string, mode ellipticMode) error {
	var bases []ast.Expr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() {
					bases = append(bases, v.Left)
					return
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 {
				bases = append(bases, v.Args[0])
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	if len(bases) == 0 || len(bases) > ellipticMaxAtoms {
		return errEllipticDecline
	}
	probe := &ellipticEval{cx: cx, variable: variable, mode: mode}
	xs := make([]talg, len(bases))
	for i, b := range bases {
		v, err := probe.eval(b)
		if err != nil || v.rad != ([ellipticMaxAtoms]int{}) || v.a.isZero() {
			return errEllipticDecline
		}
		xs[i] = v.a
	}
	for mask := 1; mask < 1<<len(xs); mask++ {
		var prod talg
		first := true
		for i := range xs {
			if mask>>i&1 == 0 {
				continue
			}
			if first {
				prod, first = xs[i], false
				continue
			}
			pr, err := algMul(cx, prod, xs[i])
			if err != nil {
				return err
			}
			prod = pr
		}
		if _, ok := prod.linearOf(cx); ok {
			return nil
		}
		if !prod.inKW() {
			continue // neither prod nor its inverse is linear in w (talg.inKW)
		}
		if inv, err := algInv(cx, prod); err == nil {
			if _, ok := inv.linearOf(cx); ok {
				return nil
			}
		}
	}
	return errEllipticDecline
}

// renameSymbols substitutes the stand-in symbols of p.rename in e, in a fixed order.
func (p *ellipticParts) renameSymbols(e ast.Expr) ast.Expr {
	names := make([]string, 0, len(p.rename))
	for n := range p.rename {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		e = substituteSymbolAST(e, n, p.rename[n])
	}
	return e
}
