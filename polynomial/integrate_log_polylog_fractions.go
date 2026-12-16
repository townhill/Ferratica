package polynomial

// Partial fractions and explicit roots for the log-polylog route (integrate_log_polylog.go): the
// decomposition of R over Q(params) into poles, quadratic and monomial-quadratic denominators, the
// roots of cubic and quartic binomials and of squares of quadratics, Laurent coefficients at roots of any
// multiplicity, and denominators that are products of factors met before.

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

// lpAbstract replaces every maximal x-free call or non-integer power by a fresh parameter.
func lpAbstract(e ast.Expr, variable string, back map[string]ast.Expr, root ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		return lpFresh(n, back, root)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if k, ok := sfbpSmallInteger(n.Right); !ok || k < -64 || k > 64 {
				return lpFresh(n, back, root)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: lpAbstract(n.Left, variable, back, root), Right: lpAbstract(n.Right, variable, back, root)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lpAbstract(n.Expr, variable, back, root)}
	}
	return cloneExprAST(e)
}

func lpFresh(n ast.Expr, back map[string]ast.Expr, root ast.Expr) ast.Expr {
	key := sfbpKey(n)
	for name, v := range back {
		if sfbpKey(v) == key {
			return ast.NewVar(name)
		}
	}
	name := fmt.Sprintf("qlpz%d", len(back)+1)
	back[name] = cloneExprAST(n)
	return ast.NewVar(name)
}

func lpRestore(e ast.Expr, back map[string]ast.Expr) ast.Expr {
	for name, v := range back {
		e = substituteSymbolAST(e, name, cloneExprAST(v))
	}
	return e
}

// decompose gives R = poly + sum_poles sum_j c/(x-beta)^j, over linear factors and quadratic factors with
// simple poles (whose roots carry sqrt of the discriminant). ok=false: not that shape.
func (e *lpEngine) decompose(r ast.Expr) (*lpDecomp, bool) {
	return e.decomposeInner(r)
}

func (e *lpEngine) decomposeInner(r ast.Expr) (*lpDecomp, bool) {
	r = e.tidy(r)
	if !lpRationalInX(r, e.variable) {
		lpDebug("not rational in x: %s", formatExpr(r))
		return nil, false
	}
	back := map[string]ast.Expr{}
	abs := lpAbstract(r, e.variable, back, r)
	names := append([]string(nil), e.params...)
	for name := range back {
		names = append(names, name)
	}
	builder := NewFieldBuilderWithParams(e.variable, names)
	rf, err := builder.BuildNormalized(abs)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		lpDebug("builder failed on %s: %v", formatExpr(abs), err)
		return nil, false
	}
	rf = rf.Simplify()
	coef := func(c *RationalFunc) (ast.Expr, bool) {
		if c == nil {
			return sfbpZero(), true
		}
		out, perr := parseStandaloneExpr(c.Simplify().String())
		if perr != nil || out == nil {
			return nil, false
		}
		return e.tidy(lpRestore(out, back)), true
	}
	pf, err := FullPartialFraction(rf, e.variable)
	if err != nil || pf == nil {
		lpDebug("FullPartialFraction on %s: %v", formatExpr(r), err)
		// An irreducible quadratic over Q(params) is beyond the factorizer: x^k times a quadratic by hand.
		return e.decomposeMonomialQuadratic(rf, coef)
	}
	out := &lpDecomp{}
	if pf.PolynomialPart != nil {
		for k := 0; k <= pf.PolynomialPart.Degree(); k++ {
			c, ok := coef(polyOverFieldCoeffRF(pf.PolynomialPart, k))
			if !ok {
				return nil, false
			}
			out.poly = append(out.poly, c)
		}
	}
	x := e.x()
	for _, term := range pf.Terms {
		deg := term.Denominator.Degree()
		switch deg {
		case 1:
			f1, ok1 := coef(polyOverFieldCoeffRF(term.Denominator, 1))
			f0, ok0 := coef(polyOverFieldCoeffRF(term.Denominator, 0))
			if !ok1 || !ok0 {
				return nil, false
			}
			beta := e.tidy(ast.NewDiv(sfbpNegate(f0), cloneExprAST(f1)))
			e.remember([]ast.Expr{cloneExprAST(f0), cloneExprAST(f1)}, []ast.Expr{beta})
			pole := &lpPole{beta: beta, lin: ast.NewAdd(ast.NewMul(cloneExprAST(f1), cloneExprAST(x)), cloneExprAST(f0)), coefs: map[int]ast.Expr{}}
			for j, num := range term.Numerators {
				c, ok := coef(polyOverFieldCoeffRF(num, 0))
				if !ok || num.Degree() > 0 {
					return nil, false
				}
				if sfbpIsZero(c) {
					continue
				}
				pole.coefs[j+1] = e.tidy(ast.NewDiv(c, ast.NewPower(cloneExprAST(f1), ast.NewInteger(big.NewInt(int64(j+1))))))
			}
			if len(pole.coefs) > 0 {
				out.poles = append(out.poles, pole)
			}
		case 2, 3, 4:
			if deg > 2 || len(term.Numerators) != 1 {
				poles, ok := e.explicitRootPoles(term, deg, coef)
				if !ok {
					return nil, false
				}
				out.poles = append(out.poles, poles...)
				continue
			}
			f2, ok2 := coef(polyOverFieldCoeffRF(term.Denominator, 2))
			f1, ok1 := coef(polyOverFieldCoeffRF(term.Denominator, 1))
			f0, ok0 := coef(polyOverFieldCoeffRF(term.Denominator, 0))
			n1, okn1 := coef(polyOverFieldCoeffRF(term.Numerators[0], 1))
			n0, okn0 := coef(polyOverFieldCoeffRF(term.Numerators[0], 0))
			if !ok2 || !ok1 || !ok0 || !okn1 || !okn0 {
				return nil, false
			}
			// Monic x^2 + p*x + q, so equal polynomials give equal roots.
			p := e.tidy(ast.NewDiv(f1, cloneExprAST(f2)))
			q := e.tidy(ast.NewDiv(f0, cloneExprAST(f2)))
			disc := e.tidy(ast.NewSub(ast.NewMul(cloneExprAST(p), cloneExprAST(p)), ast.NewMul(ast.NewInteger(big.NewInt(4)), cloneExprAST(q))))
			if sfbpIsZero(disc) {
				return nil, false
			}
			root := e.tidy(ast.NewCall("sqrt", disc))
			// n/F = (n1 x + n0)/(f2 (x^2+p x+q)).
			sign := int64(1)
			var qroots []ast.Expr
			for _, sg := range []int64{1, -1} {
				beta := e.tidy(ast.NewDiv(ast.NewAdd(sfbpNegate(cloneExprAST(p)), ast.NewMul(ast.NewInteger(big.NewInt(sg)), cloneExprAST(root))), ast.NewInteger(big.NewInt(2))))
				// residue at beta: (n1*beta + n0)/(f2*(beta - other)) = (n1*beta+n0)/(f2*sg*root)
				res := e.tidy(ast.NewDiv(ast.NewAdd(ast.NewMul(cloneExprAST(n1), cloneExprAST(beta)), cloneExprAST(n0)),
					ast.NewMul(cloneExprAST(f2), ast.NewMul(ast.NewInteger(big.NewInt(sg*sign)), cloneExprAST(root)))))
				out.poles = append(out.poles, &lpPole{beta: beta, lin: ast.NewSub(cloneExprAST(x), cloneExprAST(beta)), coefs: map[int]ast.Expr{1: res}})
				qroots = append(qroots, beta)
			}
			e.remember([]ast.Expr{cloneExprAST(f0), cloneExprAST(f1), cloneExprAST(f2)}, qroots)
		default:
			lpDebug("irreducible factor of degree %d", deg)
			return nil, false
		}
	}
	return out, true
}

// sqrtOf is the exact square root over Q(params) when disc is a perfect square there (exactSquareRootRF),
// otherwise sqrt(disc).
func (e *lpEngine) sqrtOf(disc ast.Expr) ast.Expr {
	b := NewFieldBuilderWithParams(e.variable, e.params)
	if rf, err := b.BuildNormalized(cloneExprAST(disc)); err == nil && rf != nil && b.Field != nil && len(b.Field.Extensions) == 0 {
		if sq, ok := exactSquareRootRF(rf.Simplify()); ok && sq != nil {
			if parsed, perr := parseStandaloneExpr(sq.Simplify().String()); perr == nil && parsed != nil {
				return e.tidy(parsed)
			}
		}
	}
	return e.tidy(ast.NewCall("sqrt", cloneExprAST(disc)))
}

// decomposeMonomialQuadratic handles D = c*x^k*Q(x), Q of degree <= 2, over Q(params): the pole at 0 by
// Taylor coefficients of N/(c*Q) (NIST Handbook 1.10 Laurent coefficients as derivatives), the roots of
// Q by the quadratic formula (NIST 1.11.1) with the residue N(rho)/D'(rho).
func (e *lpEngine) decomposeMonomialQuadratic(rf *RationalFunc, coef func(*RationalFunc) (ast.Expr, bool)) (*lpDecomp, bool) {
	num := convertPolyMVToPolyOverField(rf.Num, e.variable)
	den := convertPolyMVToPolyOverField(rf.Den, e.variable)
	// The size limit is on the cofactor Q (the d-k guard below), not on the pole order k at 0: the Laurent
	// coefficients at 0 cost O(k*deg Q) field operations (lpSeriesQuotient).
	if den == nil || den.IsZero() {
		return nil, false
	}
	q, r, err := PolyDivide(num, den)
	if err != nil {
		return nil, false
	}
	d := den.Degree()
	cs := make([]ast.Expr, d+1)
	for j := 0; j <= d; j++ {
		c, ok := coef(polyOverFieldCoeffRF(den, j))
		if !ok {
			return nil, false
		}
		cs[j] = c
	}
	k := 0
	for k < d && sfbpIsZero(cs[k]) {
		k++
	}
	if d-k > 8 {
		lpDebug("denominator beyond x^k*(octic)")
		return nil, false
	}
	x := e.x()
	poly := func(p *PolyOverField) (ast.Expr, bool) {
		var out ast.Expr = sfbpZero()
		for j := 0; j <= p.Degree(); j++ {
			c, ok := coef(polyOverFieldCoeffRF(p, j))
			if !ok {
				return nil, false
			}
			out = ast.NewAdd(out, ast.NewMul(c, ast.NewPower(cloneExprAST(x), lpInt(int64(j)))))
		}
		return out, true
	}
	out := &lpDecomp{}
	for j := 0; j <= q.Degree() && !q.IsZero(); j++ {
		c, ok := coef(polyOverFieldCoeffRF(q, j))
		if !ok {
			return nil, false
		}
		out.poly = append(out.poly, c)
	}
	rAst, ok := poly(r)
	if !ok {
		return nil, false
	}
	var qAst ast.Expr = sfbpZero()
	for j := k; j <= d; j++ {
		qAst = ast.NewAdd(qAst, ast.NewMul(cloneExprAST(cs[j]), ast.NewPower(cloneExprAST(x), lpInt(int64(j-k)))))
	}
	dAst := ast.NewMul(ast.NewPower(cloneExprAST(x), lpInt(int64(k))), cloneExprAST(qAst))
	if k > 0 {
		// Laurent coefficients at 0: with r/Q = g_0 + g_1*x + ... (Q(0) != 0), the coefficient of 1/x^(k-j)
		// in r/(x^k*Q) is g_j (NIST Handbook 1.10 Laurent coefficients). The g_j come from the recurrence
		// obtained by comparing coefficients in Q*g = r, exactly over Q(params).
		gs, ok := lpSeriesQuotient(r, den, k, d)
		if !ok {
			return nil, false
		}
		pole := &lpPole{beta: sfbpZero(), lin: cloneExprAST(x), coefs: map[int]ast.Expr{}}
		for j := 0; j < k; j++ {
			v, ok := coef(gs[j])
			if !ok {
				return nil, false
			}
			if !sfbpIsZero(v) {
				pole.coefs[k-j] = v
			}
		}
		if len(pole.coefs) > 0 {
			out.poles = append(out.poles, pole)
		}
	}
	switch d - k {
	case 3, 4, 5, 6, 7, 8:
		// Binomial a + b*x^3, a + b*x^4 (simple roots), the square of a monic-able quadratic, or a product
		// of powers of factors with known roots (candidateRoots, rememberSquareFreePart).
		poles, ok := e.polesBeyondQuadratic(rAst, k, cs)
		if !ok {
			return nil, false
		}
		out.poles = append(out.poles, poles...)
	case 1:
		beta := e.tidy(ast.NewDiv(sfbpNegate(cloneExprAST(cs[k])), cloneExprAST(cs[k+1])))
		e.remember([]ast.Expr{cloneExprAST(cs[k]), cloneExprAST(cs[k+1])}, []ast.Expr{cloneExprAST(beta)})
		dd, ok := sfbpParse(computeDerivative(dAst, e.variable))
		if !ok {
			return nil, false
		}
		res := e.tidy(ast.NewDiv(substituteSymbolAST(cloneExprAST(rAst), e.variable, cloneExprAST(beta)), substituteSymbolAST(dd, e.variable, cloneExprAST(beta))))
		if !sfbpIsZero(res) {
			lin := ast.NewAdd(ast.NewMul(cloneExprAST(cs[k+1]), cloneExprAST(x)), cloneExprAST(cs[k]))
			out.poles = append(out.poles, &lpPole{beta: beta, lin: lin, coefs: map[int]ast.Expr{1: res}})
		}
	case 2:
		p := e.tidy(ast.NewDiv(cloneExprAST(cs[k+1]), cloneExprAST(cs[k+2])))
		qq := e.tidy(ast.NewDiv(cloneExprAST(cs[k]), cloneExprAST(cs[k+2])))
		disc := e.tidy(ast.NewSub(ast.NewMul(cloneExprAST(p), cloneExprAST(p)), ast.NewMul(lpInt(4), cloneExprAST(qq))))
		if sfbpIsZero(disc) {
			return e.doubleRoot(rAst, cs, k, p, out, x)
		}
		root := e.sqrtOf(disc)
		var qroots []ast.Expr
		defer func() {
			e.remember([]ast.Expr{cloneExprAST(cs[k]), cloneExprAST(cs[k+1]), cloneExprAST(cs[k+2])}, qroots)
		}()
		for _, sg := range []int64{1, -1} {
			beta := e.tidy(ast.NewDiv(ast.NewAdd(sfbpNegate(cloneExprAST(p)), ast.NewMul(lpInt(sg), cloneExprAST(root))), lpInt(2)))
			qroots = append(qroots, beta)
			// D'(beta) = beta^k * c2 * (2*beta + p) = beta^k * c2 * sg * root.
			den := ast.NewMul(ast.NewMul(ast.NewPower(cloneExprAST(beta), lpInt(int64(k))), cloneExprAST(cs[k+2])), ast.NewMul(lpInt(sg), cloneExprAST(root)))
			res := e.tidy(ast.NewDiv(substituteSymbolAST(cloneExprAST(rAst), e.variable, cloneExprAST(beta)), den))
			if !sfbpIsZero(res) {
				out.poles = append(out.poles, &lpPole{beta: beta, lin: ast.NewSub(cloneExprAST(x), cloneExprAST(beta)), coefs: map[int]ast.Expr{1: res}})
			}
		}
	}
	return out, true
}

// doubleRoot: D = c*(x-rho)^2 (k = 0): r/(c (x-rho)^2) = (r(rho)/c)/(x-rho)^2 + (r'(rho)/c)/(x-rho).
func (e *lpEngine) doubleRoot(rAst ast.Expr, cs []ast.Expr, k int, p ast.Expr, out *lpDecomp, x ast.Expr) (*lpDecomp, bool) {
	if k != 0 {
		return nil, false
	}
	rho := e.tidy(ast.NewDiv(sfbpNegate(cloneExprAST(p)), lpInt(2)))
	e.remember([]ast.Expr{sfbpNegate(cloneExprAST(rho)), sfbpOne()}, []ast.Expr{cloneExprAST(rho)})
	dr, ok := sfbpParse(computeDerivative(rAst, e.variable))
	if !ok {
		return nil, false
	}
	at := func(f ast.Expr) ast.Expr {
		return e.tidy(ast.NewDiv(substituteSymbolAST(cloneExprAST(f), e.variable, cloneExprAST(rho)), cloneExprAST(cs[2])))
	}
	pole := &lpPole{beta: rho, lin: ast.NewSub(cloneExprAST(x), cloneExprAST(rho)), coefs: map[int]ast.Expr{}}
	if c2 := at(rAst); !sfbpIsZero(c2) {
		pole.coefs[2] = c2
	}
	if c1 := at(dr); !sfbpIsZero(c1) {
		pole.coefs[1] = c1
	}
	if len(pole.coefs) > 0 {
		out.poles = append(out.poles, pole)
	}
	return out, true
}

// lpRootsOfFactor lists the roots of D = sum f_j x^j of degree 2 (quadratic formula, NIST 1.11.1) or of the
// binomials f_k x^k + f_0 for k = 3, 4: r*zeta^j with r = (-f_0/f_k)^(1/k) and zeta = exp(2 pi i/k), written
// zeta = (-1 + sqrt(-3))/2 (k = 3) and sqrt(-1) (k = 4). Roots are returned in a fixed order with the
// leading coefficient; ok=false for any other shape (a decline, never a verdict).
func (e *lpEngine) lpRootsOfFactor(fs []ast.Expr) ([]ast.Expr, bool) {
	deg := len(fs) - 1
	switch deg {
	case 2:
		disc := e.tidy(ast.NewSub(ast.NewMul(cloneExprAST(fs[1]), cloneExprAST(fs[1])), ast.NewMul(lpInt(4), ast.NewMul(cloneExprAST(fs[2]), cloneExprAST(fs[0])))))
		if sfbpIsZero(disc) {
			return nil, false
		}
		root := e.sqrtOf(disc)
		var out []ast.Expr
		for _, sg := range []int64{1, -1} {
			num := ast.NewAdd(sfbpNegate(cloneExprAST(fs[1])), ast.NewMul(lpInt(sg), cloneExprAST(root)))
			out = append(out, e.tidy(ast.NewDiv(num, ast.NewMul(lpInt(2), cloneExprAST(fs[2])))))
		}
		return out, true
	case 3, 4:
		if deg == 4 && sfbpIsZero(fs[1]) && sfbpIsZero(fs[3]) && !sfbpIsZero(fs[2]) {
			return e.lpBiquadraticRoots(fs)
		}
		for j := 1; j < deg; j++ {
			if !sfbpIsZero(fs[j]) {
				return nil, false
			}
		}
		r := ast.NewPower(e.tidy(ast.NewDiv(sfbpNegate(cloneExprAST(fs[0])), cloneExprAST(fs[deg]))), ast.NewNumberLiteral(big.NewRat(1, int64(deg))))
		var zeta ast.Expr
		if deg == 3 {
			zeta = ast.NewDiv(ast.NewAdd(lpInt(-1), ast.NewCall("sqrt", lpInt(-3))), lpInt(2))
		} else {
			zeta = ast.NewCall("sqrt", lpInt(-1))
		}
		out := make([]ast.Expr, deg)
		for j := 0; j < deg; j++ {
			out[j] = ast.NewMul(ast.NewPower(cloneExprAST(zeta), lpInt(int64(j))), cloneExprAST(r))
		}
		return out, true
	}
	return nil, false
}

// lpBiquadraticRoots lists the roots of f4*x^4 + f2*x^2 + f0 (f2 != 0): with y = x^2 the quadratic formula
// (NIST 1.11.1) gives y_+-= (-f2 +- sqrt(f2^2 - 4*f4*f0))/(2*f4), and the roots are +-sqrt(y_+), +-sqrt(y_-).
// They are simple and distinct when the discriminant and f0 are nonzero; otherwise ok=false (a decline: a
// zero discriminant is the square of a quadratic, lpQuarticRoots' case, and f0 = 0 is a monomial factor).
func (e *lpEngine) lpBiquadraticRoots(fs []ast.Expr) ([]ast.Expr, bool) {
	if sfbpIsZero(fs[0]) {
		return nil, false
	}
	ys, ok := e.lpRootsOfFactor([]ast.Expr{fs[0], fs[2], fs[4]})
	if !ok || len(ys) != 2 {
		return nil, false
	}
	var out []ast.Expr
	for _, y := range ys {
		root := ast.NewCall("sqrt", cloneExprAST(y))
		out = append(out, root, sfbpNegate(cloneExprAST(root)))
	}
	return out, true
}

// explicitRootPoles: for D^m with m >= 1 and every root rho of D simple, N_j/D^(j+1) has at rho the Laurent
// parts g^(r)(rho)/r! (x-rho)^-(j+1-r), g = N_j/(f^(j+1) prod_{t != s}(x-rho_t)^(j+1)) (NIST 1.10 Taylor
// coefficients as derivatives). Covers quadratic factors to a power and the cubic and quartic binomials.
func (e *lpEngine) explicitRootPoles(term PartialFractionTerm, deg int, coef func(*RationalFunc) (ast.Expr, bool)) ([]*lpPole, bool) {
	if len(term.Numerators) > 3 {
		return nil, false
	}
	fs := make([]ast.Expr, deg+1)
	for j := 0; j <= deg; j++ {
		c, ok := coef(polyOverFieldCoeffRF(term.Denominator, j))
		if !ok {
			return nil, false
		}
		fs[j] = c
	}
	roots, ok := e.lpRootsOfFactor(fs)
	if !ok {
		lpDebug("roots of the degree %d factor are not explicit", deg)
		return nil, false
	}
	x := e.x()
	var poles []*lpPole
	for s, beta := range roots {
		pole := &lpPole{beta: beta, lin: ast.NewSub(cloneExprAST(x), cloneExprAST(beta)), coefs: map[int]ast.Expr{}}
		for j, num := range term.Numerators {
			var nAst ast.Expr = sfbpZero()
			for k := 0; k <= num.Degree(); k++ {
				c, ok := coef(polyOverFieldCoeffRF(num, k))
				if !ok {
					return nil, false
				}
				nAst = ast.NewAdd(nAst, ast.NewMul(c, ast.NewPower(cloneExprAST(x), lpInt(int64(k)))))
			}
			m := int64(j + 1)
			var den ast.Expr = ast.NewPower(cloneExprAST(fs[deg]), lpInt(m))
			for t, other := range roots {
				if t != s {
					den = ast.NewMul(den, ast.NewPower(ast.NewSub(cloneExprAST(x), cloneExprAST(other)), lpInt(m)))
				}
			}
			g := ast.Expr(ast.NewDiv(nAst, den))
			fact := int64(1)
			for r := 0; r <= j; r++ {
				if r > 0 {
					fact *= int64(r)
					dg, ok := sfbpParse(computeDerivative(g, e.variable))
					if !ok {
						return nil, false
					}
					g = dg
				}
				v := e.tidy(ast.NewDiv(substituteSymbolAST(cloneExprAST(g), e.variable, cloneExprAST(beta)), lpInt(fact)))
				if sfbpIsZero(v) {
					continue
				}
				order := j + 1 - r
				if old, has := pole.coefs[order]; has {
					v = e.tidy(ast.NewAdd(old, v))
				}
				pole.coefs[order] = v
			}
		}
		if len(pole.coefs) > 0 {
			poles = append(poles, pole)
		}
	}
	return poles, true
}

// lpQuarticRoots: the roots and the common multiplicity of fs (degree 3 or 4): binomials have simple
// roots; a quartic fs = f4 (x^2 + p x + q)^2 with disc != 0 has two double roots.
func (e *lpEngine) lpQuarticRoots(fs []ast.Expr) ([]ast.Expr, int, []ast.Expr, bool) {
	if roots, ok := e.lpRootsOfFactor(fs); ok {
		return roots, 1, fs, true
	}
	if len(fs) != 5 {
		return nil, 0, nil, false
	}
	f4 := fs[4]
	p := e.tidy(ast.NewDiv(cloneExprAST(fs[3]), ast.NewMul(lpInt(2), cloneExprAST(f4))))
	q := e.tidy(ast.NewDiv(ast.NewSub(ast.NewDiv(cloneExprAST(fs[2]), cloneExprAST(f4)), ast.NewMul(cloneExprAST(p), cloneExprAST(p))), lpInt(2)))
	// (x^2+p x+q)^2 = x^4 + 2p x^3 + (p^2+2q) x^2 + 2pq x + q^2: the x^1 and x^0 coefficients must agree.
	want := []ast.Expr{
		ast.NewMul(cloneExprAST(f4), ast.NewMul(cloneExprAST(q), cloneExprAST(q))),
		ast.NewMul(cloneExprAST(f4), ast.NewMul(lpInt(2), ast.NewMul(cloneExprAST(p), cloneExprAST(q)))),
	}
	for j, w := range want {
		if !e.same(fs[j], w) {
			return nil, 0, nil, false
		}
	}
	roots, ok := e.lpRootsOfFactor([]ast.Expr{q, p, sfbpOne()})
	if !ok {
		return nil, 0, nil, false
	}
	return roots, 2, []ast.Expr{q, p, sfbpOne()}, true
}

// rootPolesAt gives the Laurent parts at the roots (root s of multiplicity mults[s]) of
// rAst/(x^k lead prod (x-root)^mult): at root s, g = rAst/(x^k lead prod_{t != s}(x-root_t)^mult_t) and the
// coefficient of (x-root_s)^-(mult_s-i) is g^(i)(root_s)/i! (NIST 1.10 Taylor coefficients as derivatives).
func (e *lpEngine) rootPolesAt(rAst ast.Expr, k int, lead ast.Expr, roots []ast.Expr, mults []int) ([]*lpPole, bool) {
	x := e.x()
	var poles []*lpPole
	for s, beta := range roots {
		var den ast.Expr = ast.NewMul(ast.NewPower(cloneExprAST(x), lpInt(int64(k))), cloneExprAST(lead))
		for t, other := range roots {
			if t != s {
				den = ast.NewMul(den, ast.NewPower(ast.NewSub(cloneExprAST(x), cloneExprAST(other)), lpInt(int64(mults[t]))))
			}
		}
		g := ast.Expr(ast.NewDiv(cloneExprAST(rAst), den))
		pole := &lpPole{beta: beta, lin: ast.NewSub(cloneExprAST(x), cloneExprAST(beta)), coefs: map[int]ast.Expr{}}
		fact := int64(1)
		for i := 0; i < mults[s]; i++ {
			if i > 0 {
				fact *= int64(i)
				dg, ok := sfbpParse(computeDerivative(g, e.variable))
				if !ok {
					return nil, false
				}
				g = dg
			}
			v := e.tidy(ast.NewDiv(substituteSymbolAST(cloneExprAST(g), e.variable, cloneExprAST(beta)), lpInt(fact)))
			if !sfbpIsZero(v) {
				pole.coefs[mults[s]-i] = v
			}
		}
		if len(pole.coefs) > 0 {
			poles = append(poles, pole)
		}
	}
	return poles, true
}

// remember records a factor seen in a decomposition, once.
func (e *lpEngine) remember(coefs []ast.Expr, roots []ast.Expr) {
	for _, f := range e.facts {
		if len(f.coefs) != len(coefs) {
			continue
		}
		same := true
		for i := range coefs {
			// Proportional factors are the same factor: compare coefs[i]*f.coefs[top] with f.coefs[i]*coefs[top].
			top := len(coefs) - 1
			if !e.same(ast.NewMul(cloneExprAST(coefs[i]), cloneExprAST(f.coefs[top])), ast.NewMul(cloneExprAST(f.coefs[i]), cloneExprAST(coefs[top]))) {
				same = false
				break
			}
		}
		if same {
			return
		}
	}
	if len(e.facts) < 16 {
		e.facts = append(e.facts, lpFactor{coefs: coefs, roots: roots})
	}
}

// lpDivExact divides num by den (coefficients low to high over Q(params)); ok only for a zero remainder.
func (e *lpEngine) lpDivExact(num, den []ast.Expr) ([]ast.Expr, bool) {
	dn, dd := len(num)-1, len(den)-1
	if dd < 0 || dn < dd {
		return nil, false
	}
	rem := make([]ast.Expr, len(num))
	for i, c := range num {
		rem[i] = cloneExprAST(c)
	}
	quot := make([]ast.Expr, dn-dd+1)
	for s := dn - dd; s >= 0; s-- {
		c := e.tidy(ast.NewDiv(cloneExprAST(rem[s+dd]), cloneExprAST(den[dd])))
		quot[s] = c
		for i := 0; i <= dd; i++ {
			rem[s+i] = e.tidy(ast.NewSub(rem[s+i], ast.NewMul(cloneExprAST(c), cloneExprAST(den[i]))))
		}
	}
	for i := 0; i < dd; i++ {
		if !sfbpIsZero(rem[i]) {
			return nil, false
		}
	}
	return quot, true
}

// candidateRoots: Q = cs (low to high) a product of factors met before (e.facts); their roots with the
// multiplicity of each factor in Q. ok only when the factors exhaust Q.
func (e *lpEngine) candidateRoots(cs []ast.Expr) ([]ast.Expr, []int, bool) {
	cur := cs
	var roots []ast.Expr
	var mults []int
	for _, f := range e.facts {
		m := 0
		for len(cur) > len(f.coefs)-1 {
			q, ok := e.lpDivExact(cur, f.coefs)
			if !ok {
				break
			}
			cur = q
			m++
		}
		if m > 0 {
			for _, r := range f.roots {
				roots = append(roots, r)
				mults = append(mults, m)
			}
		}
	}
	return roots, mults, len(cur) == 1 && len(roots) > 0
}

// lpPolyTrim drops leading coefficients that are zero.
func (e *lpEngine) lpPolyTrim(p []ast.Expr) []ast.Expr {
	for len(p) > 0 && sfbpIsZero(e.tidy(cloneExprAST(p[len(p)-1]))) {
		p = p[:len(p)-1]
	}
	return p
}

// lpPolyRem is the remainder of num by den (coefficients low to high over Q(params), exact zero tests).
func (e *lpEngine) lpPolyRem(num, den []ast.Expr) []ast.Expr {
	rem := make([]ast.Expr, len(num))
	for i, c := range num {
		rem[i] = cloneExprAST(c)
	}
	dd := len(den) - 1
	for s := len(num) - 1 - dd; s >= 0; s-- {
		c := e.tidy(ast.NewDiv(cloneExprAST(rem[s+dd]), cloneExprAST(den[dd])))
		for i := 0; i <= dd; i++ {
			rem[s+i] = e.tidy(ast.NewSub(rem[s+i], ast.NewMul(cloneExprAST(c), cloneExprAST(den[i]))))
		}
	}
	if dd < len(rem) {
		rem = rem[:dd]
	}
	return e.lpPolyTrim(rem)
}

// rememberSquareFreePart: after the factors met before are divided out of Q, the rest R is split by
// multiplicity, R = lc * a_1 * a_2^2 * a_3^3 ..., with Yun's algorithm over Q(params) (Euclid's algorithm
// with exact zero tests: G_0 = R, G_i = gcd(G_(i-1), G_(i-1)'), C_i = G_(i-1)/G_i the product of the
// factors of multiplicity >= i, a_i = C_i/C_(i+1)). When R has a repeated factor, every a_i that is linear,
// quadratic or a cubic or quartic binomial is remembered with its explicit roots, so that candidateRoots
// finds the multiplicities by exact division. ok=false leaves everything as it was (a decline, never a
// verdict).
func (e *lpEngine) rememberSquareFreePart(cs []ast.Expr) bool {
	rest := e.lpPolyTrim(append([]ast.Expr(nil), cs...))
	for _, f := range e.facts {
		for len(rest) > len(f.coefs)-1 {
			q, ok := e.lpDivExact(rest, f.coefs)
			if !ok {
				break
			}
			rest = q
		}
	}
	if len(rest) < 4 || len(rest) > 13 {
		return false
	}
	gcdWithDerivative := func(p []ast.Expr) []ast.Expr {
		deriv := make([]ast.Expr, len(p)-1)
		for i := 1; i < len(p); i++ {
			deriv[i-1] = e.tidy(ast.NewMul(lpInt(int64(i)), cloneExprAST(p[i])))
		}
		a, b := p, e.lpPolyTrim(deriv)
		for len(b) > 0 {
			a, b = b, e.lpPolyRem(a, b)
		}
		return a
	}
	var cParts [][]ast.Expr // C_1, C_2, ...
	g := rest
	for len(g) > 1 {
		next := gcdWithDerivative(g)
		c, ok := e.lpDivExact(g, next)
		if !ok {
			return false
		}
		cParts = append(cParts, c)
		g = next
	}
	if len(cParts) < 2 {
		return false // R is square-free: nothing new
	}
	remembered := false
	for i, c := range cParts {
		part := c
		if i+1 < len(cParts) {
			q, ok := e.lpDivExact(c, cParts[i+1])
			if !ok {
				return false
			}
			part = q
		}
		var roots []ast.Expr
		switch len(part) {
		case 2:
			roots = []ast.Expr{e.tidy(ast.NewDiv(sfbpNegate(cloneExprAST(part[0])), cloneExprAST(part[1])))}
		case 3, 4, 5:
			var ok bool
			if roots, ok = e.lpRootsOfFactor(part); !ok {
				continue
			}
		default:
			continue
		}
		e.remember(part, roots)
		remembered = true
	}
	return remembered
}

// polesBeyondQuadratic: the poles of rAst/(x^k Q) for Q = cs[k..d] of degree 3 to 8: a binomial a + b x^3,
// a + b x^4 or the square of a quadratic (explicit roots), else a Q whose roots are all among the roots met
// before (candidateRoots).
func (e *lpEngine) polesBeyondQuadratic(rAst ast.Expr, k int, cs []ast.Expr) ([]*lpPole, bool) {
	d := len(cs) - 1
	roots, mult, fcoefs, ok := e.lpQuarticRoots(cs[k:])
	mults := make([]int, len(roots))
	for i := range mults {
		mults[i] = mult
	}
	if ok {
		e.remember(fcoefs, roots)
	} else {
		roots, mults, ok = e.candidateRoots(cs[k:])
	}
	if !ok && e.rememberSquareFreePart(cs[k:]) {
		// Q = (known factors) * P^m: the square-free part of what the known factors leave has explicit
		// roots, and is now a known factor itself ((c+d*x^2)^3, RUBI batch 26).
		roots, mults, ok = e.candidateRoots(cs[k:])
	}
	if !ok {
		lpDebug("degree %d factor: roots not known", d-k)
		return nil, false
	}
	return e.rootPolesAt(rAst, k, cs[d], roots, mults)
}

// lpSeriesQuotient returns g_0..g_{k-1}, the first k Taylor coefficients at 0 of r/Q, where den = x^k*Q
// has degree d and Q(0) != 0: g_j = (r_j - sum_{i=1..min(j,d-k)} Q_i*g_{j-i})/Q_0. It then checks the
// invariant r - Q*(g_0 + ... + g_{k-1}*x^(k-1)) = O(x^k) coefficient by coefficient, so that
// r/(x^k*Q) = sum_j g_j/x^(k-j) + R/Q with R a polynomial. All arithmetic is exact in Q(params).
func lpSeriesQuotient(r, den *PolyOverField, k, d int) ([]*RationalFunc, bool) {
	zero := func() *RationalFunc { return NewRationalFunc(polyZero, polyOne) }
	at := func(p *PolyOverField, j int) *RationalFunc {
		if c := polyOverFieldCoeffRF(p, j); c != nil {
			return c
		}
		return zero()
	}
	m := d - k
	qs := make([]*RationalFunc, m+1)
	for i := 0; i <= m; i++ {
		qs[i] = at(den, k+i)
	}
	if qs[0].IsZero() {
		return nil, false
	}
	q0inv, err := qs[0].InvSafe()
	if err != nil || q0inv == nil {
		return nil, false
	}
	gs := make([]*RationalFunc, k)
	for j := 0; j < k; j++ {
		acc := at(r, j)
		for i := 1; i <= j && i <= m; i++ {
			acc = acc.Sub(qs[i].Mul(gs[j-i]))
		}
		gs[j] = acc.Mul(q0inv).Simplify()
	}
	for j := 0; j < k; j++ {
		acc := at(r, j)
		for i := 0; i <= j && i <= m; i++ {
			acc = acc.Sub(qs[i].Mul(gs[j-i]))
		}
		if !acc.Simplify().IsZero() {
			return nil, false
		}
	}
	return gs, true
}
