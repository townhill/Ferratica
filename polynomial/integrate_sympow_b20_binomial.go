package polynomial

// Generalized binomial R * (P+Q)^p over a "power-like" coordinate (RUBI batch 20, 1.1.3 and Timofeev):
//
//	x^m*(a+b*sqrt(x))^p,  (d*x)^m*sqrt(a+b/(c*x^2)^(1/2)),  (d*x)^m*(a+b*(c*x^q)^n)^p,
//	(c+d*x)^k*(a+b*(c+d*x)^2)^p,  (a^(k*x)+a^(l*x))^n,  (-3+e^(7*x))^(2/3)/e^(2*x).
//
// Mathematics. Write omega for one of the one-forms 1/x (kind X), L'/L for a linear form L (kind Linear)
// or 1 (kind Exp). A factor f is "power-like" when D log f = lam(f)*omega with lam(f) free of x. The reader
// (spCtx.lam) computes lam structurally: lam(x) = 1, lam(F*G) = lam F + lam G, lam(F^e) = e*lam(F) for e
// free of x, and for kind Exp lam(a^g) = D g * log a, lam(exp g) = D g (D g free of x). It never uses the
// value of a branch of a power, only D log, which is the same on every branch.
//
// The integrand is R * B^p with B = P+Q, both terms power-like, R a product of power-like factors. Put
// W = Q/P, N = lam Q - lam P (so D W = N*omega*W), z = -W, and let eps = 1 for the pole kinds and 0 for Exp.
// With G(z) = 2F1(-p, s; s+1; z) and s = (lam R + p*lam P + eps)/N, DLMF 15.5.1 gives
// d/dz[z^s G(z)] = s z^(s-1) (1-z)^p, that is z G' = s (1-z)^p - s G (NIST Handbook 15.5.1; the same lemma
// as Lemma A of integrate_binomial_hypergeometric.go). Let Phi = 1/omega (x, L/L', 1) and
// R1 = R*P^p, D log R1 = (lam R + p lam P)*omega. Then
//
//	d/dx [ Phi*R1*G(z) ] = R1*[(Phi' + Phi*D log R1 - Phi*N*omega*s) G + Phi*N*omega*s*(1+W)^p]
//
// and the bracket's first term vanishes because Phi' = eps*Phi*omega, so
// d/dx [ Phi*R1*G/(N*s) ] = R1*(1+W)^p, with Phi*omega = 1 making N*s = lam R + p lam P + eps constant.
// B^p/(P^p (1+W)^p) has zero logarithmic derivative, so it is locally constant
// (Corless-Jeffrey, The Unwinding Number, Thm 1, p.30) and is carried as the explicit ratio
// B^p/(1+W)^p in the answer, never merged into a different branch:
//
//	F = Phi * R * B^p/(1+W)^p * 2F1(-p, s; s+1; -W) / (lam R + p lam P + eps).
//
// Degenerate case lam R + p lam P + eps = 0 (m = -1 for kind X): Phi*R1 is locally constant and
// int (1+W)^p dW/W = -(1+W)^(p+1)/(p+1) 2F1(1, p+1; p+2; 1+W) (NIST 15.5.1 with v = 1+W: d/dv[v^(p+1)
// 2F1(1,p+1;p+2;v)/(p+1)] = v^p/(1-v)), so
//
//	F = -Phi * R * B^p * (1+W) * 2F1(1, p+1; p+2; 1+W) / (N*(p+1)).
//
// Both are certified against the ORIGINAL integrand by verifyHypergeometricAnswerByComplexAD; a decline is
// "not handled", never a verdict.

import (
	"math/big"

	"ferratica/ast"
)

type spKind int

const (
	spKindX spKind = iota
	spKindLinear
	spKindExp
)

// spCtx fixes the one-form omega the factors are measured against.
type spCtx struct {
	variable string
	kind     spKind
	lin      ast.Expr // the linear form L (spKindLinear)
	linKey   string
	slope    ast.Expr // D L
	eng      *sfbpEngine
}

// spFactor is base^exp (exp nil means 1).
type spFactor struct {
	base ast.Expr
	exp  ast.Expr
}

func (f spFactor) exponent() ast.Expr {
	if f.exp == nil {
		return sfbpOne()
	}
	return f.exp
}

// constDeriv returns D g for g with a derivative free of the variable.
func (c *spCtx) constDeriv(g ast.Expr) (ast.Expr, bool) {
	d, ok := sfbpParse(computeDerivative(g, c.variable))
	if !ok {
		return nil, false
	}
	d = c.eng.tidy(d)
	if containsVariable(d, c.variable) {
		return nil, false
	}
	return d, true
}

// lam returns the coefficient of omega in D log e.
func (c *spCtx) lam(e ast.Expr) (ast.Expr, bool) {
	if !containsVariable(e, c.variable) {
		return sfbpZero(), true
	}
	if c.kind == spKindLinear && sfbpKey(e) == c.linKey {
		return sfbpOne(), true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if c.kind == spKindX && n.Name == c.variable {
			return sfbpOne(), true
		}
	case *ast.UnaryExpr:
		return c.lam(n.Expr)
	case *ast.BinaryExpr:
		return c.lamBinary(n)
	case *ast.CallExpr:
		return c.lamCall(n)
	}
	return nil, false
}

func (c *spCtx) lamBinary(n *ast.BinaryExpr) (ast.Expr, bool) {
	switch n.Op {
	case ast.BinaryMul, ast.BinaryDiv:
		l, okL := c.lam(n.Left)
		r, okR := c.lam(n.Right)
		if !okL || !okR {
			return nil, false
		}
		if n.Op == ast.BinaryMul {
			return ast.NewAdd(l, r), true
		}
		return ast.NewSub(l, r), true
	case ast.BinaryPow:
		if !containsVariable(n.Right, c.variable) {
			l, ok := c.lam(n.Left)
			if !ok {
				return nil, false
			}
			return ast.NewMul(cloneExprAST(n.Right), l), true
		}
		if c.kind == spKindExp && !containsVariable(n.Left, c.variable) {
			d, ok := c.constDeriv(n.Right)
			if !ok {
				return nil, false
			}
			return ast.NewMul(d, ast.NewLog(cloneExprAST(n.Left))), true
		}
	}
	return nil, false
}

func (c *spCtx) lamCall(n *ast.CallExpr) (ast.Expr, bool) {
	if n.Callee == nil || len(n.Args) != 1 {
		return nil, false
	}
	switch n.Callee.Name {
	case "sqrt":
		l, ok := c.lam(n.Args[0])
		if !ok {
			return nil, false
		}
		return ast.NewDiv(l, ast.NewInteger(big.NewInt(2))), true
	case "exp":
		if c.kind == spKindExp {
			return c.constDeriv(n.Args[0])
		}
	}
	return nil, false
}

// spFlatten splits a product into base^exp factors; sqrt(b) is b^(1/2).
func spFlatten(e ast.Expr, negate bool, out []spFactor) []spFactor {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		// -e is the factor -1 times e. The sign was dropped here, so every candidate for an integrand with a
		// leading minus ((-1)*(a*(b*u)^p)^n/(d*(1+u^2)), the image of (a*(b*cot(c+d*x))^p)^n under u = cot)
		// had the wrong sign and was refuted by the certificate (Ferratica-um4m5). (-1)^(-1) = -1,
		// so the factor is the same under a division.
		if n.Op == ast.UnaryMinus {
			out = append(out, spFactor{base: ast.NewInteger(big.NewInt(-1))})
		}
		return spFlatten(n.Expr, negate, out)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return spFlatten(n.Right, negate, spFlatten(n.Left, negate, out))
		case ast.BinaryDiv:
			return spFlatten(n.Right, !negate, spFlatten(n.Left, negate, out))
		case ast.BinaryPow:
			ex := cloneExprAST(n.Right)
			if negate {
				ex = ast.NewMul(ast.NewInteger(big.NewInt(-1)), ex)
			}
			return append(out, spFactor{base: cloneExprAST(n.Left), exp: ex})
		}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			ex := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 2)))
			if negate {
				ex = ast.NewNumberLiteral(big.NewRat(-1, 2))
			}
			return append(out, spFactor{base: cloneExprAST(n.Args[0]), exp: ex})
		}
	}
	var ex ast.Expr
	if negate {
		ex = ast.NewInteger(big.NewInt(-1))
	}
	return append(out, spFactor{base: cloneExprAST(e), exp: ex})
}

// spTwoTerms reads a sum of exactly two terms; a difference negates the second.
func spTwoTerms(e ast.Expr) (p, q ast.Expr, ok bool) {
	b, isBin := e.(*ast.BinaryExpr)
	if !isBin {
		return nil, nil, false
	}
	switch b.Op {
	case ast.BinaryAdd:
		return b.Left, b.Right, true
	case ast.BinarySub:
		return b.Left, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: b.Right}, true
	}
	return nil, nil, false
}

// spLinearForms lists the distinct sums of the integrand that are linear in the variable.
func (c *spCtx) spLinearForms(e ast.Expr, seen map[string]bool, out *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		c.spLinearForms(n.Expr, seen, out)
	case *ast.CallExpr:
		for _, a := range n.Args {
			c.spLinearForms(a, seen, out)
		}
	case *ast.BinaryExpr:
		if (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) && containsVariable(n, c.variable) {
			if d, ok := c.constDeriv(n); ok && !sfbpIsZero(d) && !seen[sfbpKey(n)] {
				seen[sfbpKey(n)] = true
				*out = append(*out, n)
			}
		}
		c.spLinearForms(n.Left, seen, out)
		c.spLinearForms(n.Right, seen, out)
	}
}

// spBinomialTerms reads the two terms P, Q of a binomial base. A linear base other than L, in the
// coordinate L (kind Linear), is rewritten exactly as P + Q with Q = (D base/D L)*L and P free of x.
func (c *spCtx) spBinomialTerms(base ast.Expr) (p, q ast.Expr, ok bool) {
	if c.kind == spKindLinear && sfbpKey(base) != c.linKey {
		d, okD := c.constDeriv(base)
		if !okD || sfbpIsZero(d) {
			return spTwoTerms(base)
		}
		slope := c.eng.tidy(ast.NewDiv(d, cloneExprAST(c.slope)))
		p = c.eng.tidy(ast.NewSub(cloneExprAST(base), ast.NewMul(cloneExprAST(slope), cloneExprAST(c.lin))))
		if containsVariable(p, c.variable) {
			return nil, nil, false
		}
		return p, ast.NewMul(slope, cloneExprAST(c.lin)), true
	}
	return spTwoTerms(base)
}

// spBuild assembles the answer for one reading (kind, binomial factor index, order of the two terms).
func (c *spCtx) spBuild(factors []spFactor, j int, swap bool) (ast.Expr, bool) {
	f := factors[j]
	p, q, ok := c.spBinomialTerms(f.base)
	if !ok {
		return nil, false
	}
	if swap {
		p, q = q, p
	}
	lamP, okP := c.lam(p)
	lamQ, okQ := c.lam(q)
	if !okP || !okQ {
		return nil, false
	}
	n := c.eng.tidy(ast.NewSub(lamQ, lamP))
	if sfbpIsZero(n) || containsVariable(n, c.variable) {
		return nil, false
	}
	pExp := f.exponent()
	lamEff := ast.Expr(ast.NewMul(cloneExprAST(pExp), lamP))
	var rest ast.Expr
	for i, g := range factors {
		if i == j {
			continue
		}
		l, okL := c.lam(g.base)
		if !okL {
			return nil, false
		}
		lamEff = ast.NewAdd(lamEff, ast.NewMul(cloneExprAST(g.exponent()), l))
		term := cloneExprAST(g.base)
		if g.exp != nil {
			term = ast.NewPower(term, cloneExprAST(g.exp))
		}
		if rest == nil {
			rest = term
		} else {
			rest = ast.NewMul(rest, term)
		}
	}
	if rest == nil {
		rest = sfbpOne()
	}
	if c.kind != spKindExp {
		lamEff = ast.NewAdd(lamEff, sfbpOne())
	}
	den := c.eng.tidy(lamEff)
	if containsVariable(den, c.variable) {
		return nil, false
	}
	return c.spAssemble(f, rest, p, q, n, den), true
}

func (c *spCtx) spAssemble(f spFactor, rest, p, q, n, den ast.Expr) ast.Expr {
	pExp := f.exponent()
	w := ast.NewDiv(cloneExprAST(q), cloneExprAST(p))
	onePlusW := ast.NewAdd(sfbpOne(), w)
	phi := c.spPhi()
	binom := ast.Expr(ast.NewPower(cloneExprAST(f.base), cloneExprAST(pExp)))
	head := ast.NewMul(phi, ast.NewMul(rest, binom))
	if sfbpIsZero(den) {
		p1 := c.eng.tidy(ast.NewAdd(cloneExprAST(pExp), sfbpOne()))
		g := ast.NewCall("Hypergeometric2F1", sfbpOne(), p1, c.eng.tidy(ast.NewAdd(cloneExprAST(p1), sfbpOne())), cloneExprAST(onePlusW))
		scale := ast.NewMul(n, p1)
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(ast.NewMul(ast.NewMul(head, cloneExprAST(onePlusW)), g), scale)}
	}
	s := c.eng.tidy(ast.NewDiv(cloneExprAST(den), cloneExprAST(n)))
	s1 := c.eng.tidy(ast.NewAdd(cloneExprAST(s), sfbpOne()))
	negP := c.eng.tidy(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(pExp)})
	g := ast.NewCall("Hypergeometric2F1", negP, s, s1, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: w})
	ratio := ast.NewDiv(binom, ast.NewPower(onePlusW, cloneExprAST(pExp)))
	body := ast.NewMul(ast.NewMul(phi, ast.NewMul(rest, ratio)), g)
	return ast.NewDiv(body, cloneExprAST(den))
}

// spPhi is 1/omega.
func (c *spCtx) spPhi() ast.Expr {
	switch c.kind {
	case spKindX:
		return ast.NewVar(c.variable)
	case spKindLinear:
		return ast.NewDiv(cloneExprAST(c.lin), cloneExprAST(c.slope))
	}
	return sfbpOne()
}

// sympowBinomialCandidates returns the candidate answers in order of preference.
func sympowBinomialCandidates(expr ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(expr), variable)
	factors := spFlatten(normal, false, nil)
	out := sympowFactorCandidates(normal, factors, variable, params)
	if merged, rho, ok := sympowMergeEqualExponents(factors, variable, params); ok {
		for _, text := range sympowFactorCandidates(spProduct(merged), merged, variable, params) {
			if parsed, okP := sfbpParse(text); okP {
				out = append(out, formatExpr(ast.NewMul(cloneExprAST(rho), parsed)))
			}
		}
	}
	return out
}

// sympowFactorCandidates tries every reading of one factor list.
func sympowFactorCandidates(normal ast.Expr, factors []spFactor, variable string, params []string) []string {
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	ctxs := []*spCtx{{variable: variable, kind: spKindX, eng: eng}}
	var lins []ast.Expr
	(&spCtx{variable: variable, eng: eng}).spLinearForms(normal, map[string]bool{}, &lins)
	for _, l := range lins {
		ctx := &spCtx{variable: variable, kind: spKindLinear, lin: l, linKey: sfbpKey(l), eng: eng}
		if slope, ok := ctx.constDeriv(l); ok {
			ctx.slope = slope
			ctxs = append(ctxs, ctx)
		}
	}
	ctxs = append(ctxs, &spCtx{variable: variable, kind: spKindExp, eng: eng})
	var out []string
	seen := map[string]bool{}
	moebius := sympowMobiusCandidates(factors, variable, params)
	for _, text := range append(append(sympowShiftCandidates(factors, variable, params), moebius...), sympowLinearSplitCandidates(factors, variable, params)...) {
		if !seen[text] {
			seen[text] = true
			out = append(out, text)
		}
	}
	for _, ctx := range ctxs {
		for j := range factors {
			for _, swap := range []bool{false, true} {
				ans, ok := ctx.spBuild(factors, j, swap)
				if !ok {
					continue
				}
				text := formatExpr(ans)
				if !seen[text] {
					seen[text] = true
					out = append(out, text)
				}
			}
		}
	}
	return out
}
