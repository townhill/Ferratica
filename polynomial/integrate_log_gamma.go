package polynomial

// x^m * (a + b*log(c*x^q))^p and its affine and Moebius images in Ei and the incomplete gamma function
// (RUBI 3.1.2, 3.1.3, 3.2): x^3/log(c*x), x*(a+b*log(c*x))^p, (h+i*x)^2/(a+b*log(c*(d*(e+f*x)^p)^q)),
// 1/((a*g+b*g*x)^2*(A+B*log(e*(a+b*x)^2/(c+d*x)^2))).
//
// THEOREM. Let W = e0 + f0*x be affine, Y = Phi(x) the argument of the logarithm with log Y = alpha*log W + const
// as a function (alpha constant, read off the nesting of the powers), u = A + B*log Y and lambda = 1/alpha. Then
// Y^lambda = exp(lambda*(u-A)/B) exactly (Y = exp((u-A)/B) by the definition of u), and
// nu = W/Y^lambda has D(nu) = 0 since D(log Y^lambda) = dW/W: it is a locally constant unit (Corless-Jeffrey
// 1996), which RUBI keeps in its answers as (e+f*x)/(c*(d*(e+f*x)^p)^q)^(1/(p*q)) and so does this code. For an
// integer m, W^(m+1) = nu^(m+1) exp(lambda*(m+1)*(u-A)/B) and dW = nu*(lambda/B)*exp(lambda*(u-A)/B) du, so
//
//	int W^m u^P dx = (1/f0) (lambda/B) nu^(m+1) exp(-kappa*A) * int u^P exp(kappa*u) du,   kappa = lambda*(m+1)/B,
//
// and the last integral is J_P(kappa, u) (integrate_exp_gamma_terms.go) for an integer P, and for any other P the
// theorem of integrate_exp_gamma.go with n = 1 (NIST Handbook 8.8.13); for m = -1 it is u^(P+1)/(P+1) or log u.
// For an integer P the elementary part carries nu^(m+1) exp(kappa*(u-A)) = W^(m+1), so no unit remains there.
//
// MOEBIUS. For Phi = const*M^j with M = (n0+n1*x)/(d0+d1*x), M is the variable: x = (n0-d0*M)/(d1*M-n1) and
// dx = (d0*n1-n0*d1)/(d1*M-n1)^2 dM turn a cofactor in a*g+b*g*x and powers of it into a Laurent polynomial in M.
//
// ACCEPTANCE: the check against the ORIGINAL integrand (inverseTrigSubstitutionCheck); a decline is "not handled".

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

const lgVar = "wq"

// lgDecomposeSum reads u = A + B*log(Phi) with A, B free of x.
func lgDecomposeSum(u ast.Expr, variable string) (a, b, phi ast.Expr, ok bool) {
	a = egNum(0)
	var terms []struct {
		e   ast.Expr
		neg bool
	}
	var flat func(e ast.Expr, neg bool)
	flat = func(e ast.Expr, neg bool) {
		if bn, isB := e.(*ast.BinaryExpr); isB && (bn.Op == ast.BinaryAdd || bn.Op == ast.BinarySub) {
			flat(bn.Left, neg)
			flat(bn.Right, neg != (bn.Op == ast.BinarySub))
			return
		}
		terms = append(terms, struct {
			e   ast.Expr
			neg bool
		}{e, neg})
	}
	flat(u, false)
	for _, t := range terms {
		if !containsVariable(t.e, variable) {
			if t.neg {
				a = egSub(a, t.e)
			} else {
				a = egAdd(a, t.e)
			}
			continue
		}
		if phi != nil {
			return nil, nil, nil, false
		}
		coef := ast.Expr(egNum(1))
		var call *ast.CallExpr
		var walk func(e ast.Expr, inv bool) bool
		walk = func(e ast.Expr, inv bool) bool {
			if !containsVariable(e, variable) {
				if inv {
					coef = egDiv(coef, e)
				} else {
					coef = egMul(coef, e)
				}
				return true
			}
			switch n := e.(type) {
			case *ast.UnaryExpr:
				if n.Op == ast.UnaryMinus {
					coef = egNeg(coef)
					return walk(n.Expr, inv)
				}
			case *ast.BinaryExpr:
				switch n.Op {
				case ast.BinaryMul:
					return walk(n.Left, inv) && walk(n.Right, inv)
				case ast.BinaryDiv:
					return walk(n.Left, inv) && walk(n.Right, !inv)
				}
			case *ast.CallExpr:
				if n.Callee != nil && (strings.EqualFold(n.Callee.Name, "log") || strings.EqualFold(n.Callee.Name, "ln")) && len(n.Args) == 1 && !inv && call == nil {
					call = n
					return true
				}
			}
			return false
		}
		if !walk(t.e, false) || call == nil {
			return nil, nil, nil, false
		}
		if t.neg {
			coef = egNeg(coef)
		}
		b, phi = coef, call.Args[0]
	}
	return a, b, phi, phi != nil
}

// lgArgument reads the logarithm's argument as const*W^alpha (alpha an expression free of x), W affine.
func lgArgument(phi ast.Expr, variable string) (w, alpha ast.Expr, ok bool) {
	if !containsVariable(phi, variable) {
		return nil, nil, false
	}
	switch n := phi.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return lgArgument(n.Expr, variable)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			switch {
			case !containsVariable(n.Left, variable):
				return lgArgument(n.Right, variable)
			case !containsVariable(n.Right, variable):
				return lgArgument(n.Left, variable)
			}
		case ast.BinaryDiv:
			if !containsVariable(n.Right, variable) {
				return lgArgument(n.Left, variable)
			}
			if !containsVariable(n.Left, variable) {
				w, al, ok := lgArgument(n.Right, variable)
				return w, egNeg(al), ok
			}
		case ast.BinaryPow:
			if !containsVariable(n.Right, variable) {
				w, al, ok := lgArgument(n.Left, variable)
				return w, egMul(al, n.Right), ok
			}
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			w, al, ok := lgArgument(n.Args[0], variable)
			return w, egDiv(al, egNum(2)), ok
		}
	}
	// the affine base itself
	return phi, egNum(1), true
}

// lgMobius reads phi = const*(N0/D0)^j with N0, D0 affine: returns N0, D0 and j.
func lgMobius(phi ast.Expr, variable string) (n0, d0 ast.Expr, j int64, ok bool) {
	_, facs, order, okF := itsFactors(phi)
	if !okF {
		return nil, nil, 0, false
	}
	var xs []*itsFactor
	for _, k := range order {
		if containsVariable(facs[k].base, variable) {
			xs = append(xs, facs[k])
		}
	}
	if len(xs) != 2 || !xs[0].exp.IsInt() || xs[0].exp.Cmp(new(big.Rat).Neg(xs[1].exp)) != 0 || xs[0].exp.Sign() == 0 || !xs[0].exp.Num().IsInt64() {
		return nil, nil, 0, false
	}
	return xs[0].base, xs[1].base, xs[0].exp.Num().Int64(), true
}

// logGammaAnswer builds the antiderivative.
func logGammaAnswer(parsed ast.Expr, variable string) (ast.Expr, bool) {
	// Split the integrand: C * S(x) * u^P.
	out := struct {
		c, s, u, p ast.Expr
	}{c: egNum(1), s: egNum(1), p: egNum(0)}
	good := true
	var walk func(e ast.Expr, inv bool)
	walk = func(e ast.Expr, inv bool) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				out.c = egNeg(out.c)
				walk(n.Expr, inv)
				return
			}
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left, inv)
				walk(n.Right, inv)
				return
			case ast.BinaryDiv:
				walk(n.Left, inv)
				walk(n.Right, !inv)
				return
			}
		}
		if !containsVariable(e, variable) {
			if inv {
				out.c = egDiv(out.c, e)
			} else {
				out.c = egMul(out.c, e)
			}
			return
		}
		base, expo := e, ast.Expr(egNum(1))
		if pw, isPow := e.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow && !containsVariable(pw.Right, variable) {
			base, expo = pw.Left, pw.Right
		}
		if _, _, _, isLog := lgDecomposeSum(base, variable); isLog && containsLogCall(base) {
			if out.u != nil && strings.TrimSpace(formatExpr(out.u)) != strings.TrimSpace(formatExpr(base)) {
				good = false
				return
			}
			out.u = base
			if inv {
				expo = egNeg(expo)
			}
			out.p = egAdd(out.p, expo)
			return
		}
		if inv {
			out.s = egDiv(out.s, e)
		} else {
			out.s = egMul(out.s, e)
		}
	}
	walk(parsed, false)
	if !good || out.u == nil {
		return nil, false
	}
	a, b, phi, ok := lgDecomposeSum(out.u, variable)
	if !ok || containsLogCall(out.s) {
		return nil, false
	}
	c := newEgCtx(variable, parsed)
	x := ast.Expr(ast.NewVar(variable))
	w, alpha, direct := lgArgument(phi, variable)
	var sW ast.Expr // the cofactor times dx/dW, in lgVar
	wv := ast.Expr(ast.NewVar(lgVar))
	if direct {
		wc, okC := c.polyCoeffs(w)
		if okC && len(wc) == 2 {
			e0, f0 := wc[0], wc[1]
			xOfW := egDiv(egSub(wv, e0), f0)
			sW = egDiv(substituteSymbolAST(out.s, variable, xOfW), f0)
		} else if d0, e0, rho, okB := lgBinomial(w, variable); okB {
			// t = x^rho makes W = d0 + e0*t affine; x^M dx = (1/rho) t^((M+1)/rho - 1) dt when (M+1)/rho is an integer.
			coef, mexp, okM := lgMonomial(out.s, variable)
			if !okM {
				return nil, false
			}
			k := new(big.Rat).Quo(new(big.Rat).Add(mexp, big.NewRat(1, 1)), rho)
			if !k.IsInt() {
				return nil, false
			}
			sT := egMul(egDiv(coef, egRat(rho)), egPowRat(wv, new(big.Rat).Sub(k, big.NewRat(1, 1))))
			// sT is in the symbol wq standing for t; W = d0 + e0*t.
			tOfW := egDiv(egSub(wv, d0), e0)
			sW = egDiv(substituteSymbolAST(sT, lgVar, tOfW), e0)
		} else {
			direct = false
		}
	}
	if !direct {
		n0, d0, j, okM := lgMobius(phi, variable)
		if !okM {
			return nil, false
		}
		nc, okN := c.polyCoeffs(n0)
		dc, okD := c.polyCoeffs(d0)
		if !okN || !okD || len(nc) != 2 || len(dc) != 2 {
			return nil, false
		}
		w, alpha = ast.NewDiv(n0, d0), egNum(j)
		xOfM := egDiv(egSub(nc[0], egMul(dc[0], wv)), egSub(egMul(dc[1], wv), nc[1]))
		jac := egDiv(egSub(egMul(dc[0], nc[1]), egMul(nc[0], dc[1])), egPowInt(egSub(egMul(dc[1], wv), nc[1]), 2))
		sW = egMul(substituteSymbolAST(out.s, variable, xOfM), jac)
	}
	cw := c.withVariable(lgVar)
	sn, sd, ok := cw.norm(sW)
	if !ok {
		return nil, false
	}
	snc, okA := cw.polyCoeffs(sn)
	sdc, okB := cw.polyCoeffs(sd)
	if !okA || !okB {
		return nil, false
	}
	pole := len(sdc) - 1
	for i := 0; i < pole; i++ {
		if !cw.isZero(sdc[i]) {
			return nil, false
		}
	}
	delta := sdc[pole]
	lambda := egDiv(egNum(1), alpha)
	nuBase := egDiv(w, ast.NewPower(phi, lambda))
	// Phi = const*W (alpha = 1): nu = W/Phi = 1/const exactly, for every x, with no branch left.
	if egIsNum(alpha, 1) {
		if mul, isMul := phi.(*ast.BinaryExpr); isMul && mul.Op == ast.BinaryMul {
			wKey := strings.TrimSpace(formatExpr(w))
			switch {
			case strings.TrimSpace(formatExpr(mul.Right)) == wKey && !containsVariable(mul.Left, variable):
				nuBase = egDiv(egNum(1), mul.Left)
			case strings.TrimSpace(formatExpr(mul.Left)) == wKey && !containsVariable(mul.Right, variable):
				nuBase = egDiv(egNum(1), mul.Right)
			}
		}
	}
	pNum, pIsNum := extractNumericConstant(out.p)
	var total ast.Expr
	for i, ri := range snc {
		if cw.isZero(ri) {
			continue
		}
		m := int64(i - pole)
		r, okR := cw.simp(egDiv(ri, delta))
		if !okR {
			return nil, false
		}
		scale := egMul(r, egDiv(lambda, b))
		var term ast.Expr
		switch {
		case m == -1 && pIsNum && pNum.Cmp(big.NewRat(-1, 1)) == 0:
			term = egMul(scale, egCall("log", out.u))
		case m == -1:
			p1 := egAdd(out.p, egNum(1))
			term = egMul(scale, egDiv(ast.NewPower(out.u, p1), p1))
		default:
			kappa := egDiv(egMul(lambda, egNum(m+1)), b)
			nu := egPowInt(nuBase, m+1)
			unit := egMul(nu, egCall("exp", egNeg(egMul(kappa, a))))
			if pIsNum && pNum.IsInt() && pNum.Num().IsInt64() {
				elem, ei := egJ(int(pNum.Num().Int64()), kappa, out.u)
				term = egMul(scale, egMul(egPowInt(w, m+1), egOrZero(elem)))
				if !egIsNum(ei, 0) {
					term = egAdd(term, egMul(scale, egMul(unit, egMul(ei, egCall("Ei", egMul(kappa, out.u))))))
				}
			} else {
				p1 := egAdd(out.p, egNum(1))
				z := egMul(egNeg(kappa), out.u)
				g := egMul(egNeg(ast.NewPower(out.u, p1)), egMul(ast.NewPower(z, egNeg(p1)), egCall("GAMMA", p1, z)))
				term = egMul(scale, egMul(unit, g))
			}
		}
		total = egAdd(total, term)
	}
	if total == nil {
		return nil, false
	}
	_ = x
	return egMul(out.c, total), true
}

func containsLogCall(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && (strings.EqualFold(n.Callee.Name, "log") || strings.EqualFold(n.Callee.Name, "ln")) {
				found = true
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// lgBinomial reads W = d0 + e0*x^rho (rho a rational literal other than 1).
func lgBinomial(w ast.Expr, variable string) (d0, e0 ast.Expr, rho *big.Rat, ok bool) {
	d0 = egNum(0)
	var terms []struct {
		e   ast.Expr
		neg bool
	}
	var flat func(e ast.Expr, neg bool)
	flat = func(e ast.Expr, neg bool) {
		if bn, isB := e.(*ast.BinaryExpr); isB && (bn.Op == ast.BinaryAdd || bn.Op == ast.BinarySub) {
			flat(bn.Left, neg)
			flat(bn.Right, neg != (bn.Op == ast.BinarySub))
			return
		}
		terms = append(terms, struct {
			e   ast.Expr
			neg bool
		}{e, neg})
	}
	flat(w, false)
	found := false
	for _, t := range terms {
		if !containsVariable(t.e, variable) {
			if t.neg {
				d0 = egSub(d0, t.e)
			} else {
				d0 = egAdd(d0, t.e)
			}
			continue
		}
		if found {
			return nil, nil, nil, false
		}
		coef, mexp, okM := lgMonomial(t.e, variable)
		if !okM || mexp.Sign() == 0 {
			return nil, nil, nil, false
		}
		if t.neg {
			coef = egNeg(coef)
		}
		e0, rho, found = coef, mexp, true
	}
	if !found || rho.Cmp(big.NewRat(1, 1)) == 0 {
		return nil, nil, nil, false
	}
	return d0, e0, rho, true
}

// lgMonomial reads e = coef * x^M with coef free of x and M a rational literal.
func lgMonomial(e ast.Expr, variable string) (coef ast.Expr, m *big.Rat, ok bool) {
	coef, m, ok = egNum(1), new(big.Rat), true
	var walk func(e ast.Expr, inv bool)
	walk = func(e ast.Expr, inv bool) {
		if !ok {
			return
		}
		sign := big.NewRat(1, 1)
		if inv {
			sign = big.NewRat(-1, 1)
		}
		if !containsVariable(e, variable) {
			if inv {
				coef = egDiv(coef, e)
			} else {
				coef = egMul(coef, e)
			}
			return
		}
		switch n := e.(type) {
		case *ast.Symbol:
			if n.Name == variable {
				m.Add(m, sign)
				return
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				coef = egNeg(coef)
				walk(n.Expr, inv)
				return
			}
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left, inv)
				walk(n.Right, inv)
				return
			case ast.BinaryDiv:
				walk(n.Left, inv)
				walk(n.Right, !inv)
				return
			case ast.BinaryPow:
				if sym, isSym := n.Left.(*ast.Symbol); isSym && sym.Name == variable {
					if lit, isLit := extractSimpleRationalLiteral(n.Right); isLit && lit != nil {
						m.Add(m, new(big.Rat).Mul(lit, sign))
						return
					}
				}
			}
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
				if sym, isSym := n.Args[0].(*ast.Symbol); isSym && sym.Name == variable {
					m.Add(m, new(big.Rat).Mul(big.NewRat(1, 2), sign))
					return
				}
			}
		}
		ok = false
	}
	walk(e, false)
	return coef, m, ok
}
