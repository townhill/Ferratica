package polynomial

// Partial fractions of R(x) = sum of c * prod_j (x - beta_j)^k_j read STRUCTURALLY from the unexpanded
// expression (integrate_log_polylog.go, round 3).
//
// WHY. The reduction by parts builds R = S(x) * D(u) from a rational S and a letter sum D(u) = n/(x-a1) - n/(x-a2);
// solveUncached then normalised R to one expanded fraction, whose denominator (f+g*x)^5*(a+b*x)*(c+d*x) over
// Q(params) the factorizer cannot split ("coefficients must be rational numbers"), after which the by-hand
// quadratic fallback ran on ever larger expressions: weight-2 logs over a fifth-power pole ran past 300 s and 5 GB
// (RUBI 3.2.2 row 74, (A+B*log(e*((a+b*x)/(c+d*x))^n))^2/(f+g*x)^5). The linear factors are visible in the
// unexpanded R, and the poles of a product of linear factors need no factorization at all.
//
// THE FORMULA (local Laurent coefficients at a pole, exact in Q(params)). For a term c*prod_j (x-beta_j)^k_j
// with total degree sum k_j < 0 and the pole beta_i of order m = -k_i > 0, put x = beta_i + t:
//
//	c * t^-m * prod_{j != i} (t + d_j)^k_j,   d_j = beta_i - beta_j != 0,
//	(t + d)^k = sum_{s>=0} binom(k, s) d^(k-s) t^s      (generalised binomial theorem, k any integer),
//
// so the coefficient of (x-beta_i)^-(m-s) is c * [t^s] of the product of those series, s = 0..m-1. A total degree
// >= 0 would need a polynomial part: the structural read declines and the expanded route runs as before.
// Every coefficient is normalised over Q(params) at each step (tidy); a decline is "not handled", never a verdict.

import (
	"math/big"

	"ferratica/ast"
)

const (
	lpStructMaxTerms  = 120
	lpStructMaxPoles  = 8
	lpStructMaxPower  = 12
	lpStructMaxFactor = 12
)

// lpFactorPow is (x-beta)^k with lin a linear form of x whose derivative is the constant alpha (lin = alpha*(x-beta)).
type lpFactorPow struct {
	beta ast.Expr
	lin  ast.Expr
	pow  int
}

type lpStructTerm struct {
	coef    ast.Expr
	factors []lpFactorPow
}

// linearForm reads e as alpha*x + beta0 with alpha, beta0 free of x and alpha != 0.
func (e *lpEngine) linearForm(expr ast.Expr) (alpha, beta0 ast.Expr, ok bool) {
	if !containsVariable(expr, e.variable) {
		return nil, nil, false
	}
	d, okp := sfbpParse(computeDerivative(expr, e.variable))
	if !okp || containsVariable(d, e.variable) {
		return nil, nil, false
	}
	alpha = e.tidy(d)
	if sfbpIsZero(alpha) {
		return nil, nil, false
	}
	beta0 = e.tidy(substituteSymbolAST(cloneExprAST(expr), e.variable, sfbpZero()))
	return alpha, beta0, true
}

// factorOf is the factor (x-beta)^pow of a linear form to an integer power, with the constant alpha^pow in coef.
func (e *lpEngine) factorOf(expr ast.Expr, pow int) (lpStructTerm, bool) {
	alpha, beta0, ok := e.linearForm(expr)
	if !ok {
		return lpStructTerm{}, false
	}
	beta := e.tidy(ast.NewDiv(sfbpNegate(beta0), cloneExprAST(alpha)))
	coef := ast.Expr(ast.NewPower(cloneExprAST(alpha), lpInt(int64(pow))))
	return lpStructTerm{coef: coef, factors: []lpFactorPow{{beta: beta, lin: cloneExprAST(expr), pow: pow}}}, true
}

func lpStructMul(a, b []lpStructTerm) ([]lpStructTerm, bool) {
	if len(a)*len(b) > lpStructMaxTerms {
		return nil, false
	}
	var out []lpStructTerm
	for _, x := range a {
		for _, y := range b {
			out = append(out, lpStructTerm{
				coef:    ast.NewMul(cloneExprAST(x.coef), cloneExprAST(y.coef)),
				factors: append(append([]lpFactorPow(nil), x.factors...), y.factors...),
			})
		}
	}
	return out, true
}

func lpStructInvert(t lpStructTerm) lpStructTerm {
	out := lpStructTerm{coef: ast.NewDiv(sfbpOne(), cloneExprAST(t.coef))}
	for _, f := range t.factors {
		out.factors = append(out.factors, lpFactorPow{beta: f.beta, lin: f.lin, pow: -f.pow})
	}
	return out
}

// terms reads expr as a sum of products of linear factors; ok=false for any other shape.
func (e *lpEngine) structTerms(expr ast.Expr) ([]lpStructTerm, bool) {
	if !containsVariable(expr, e.variable) {
		return []lpStructTerm{{coef: cloneExprAST(expr)}}, true
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		inner, ok := e.structTerms(n.Expr)
		if !ok {
			return nil, false
		}
		return lpStructMul([]lpStructTerm{{coef: lpInt(-1)}}, inner)
	case *ast.BinaryExpr:
		return e.structBinary(n)
	}
	if t, ok := e.factorOf(expr, 1); ok {
		return []lpStructTerm{t}, true
	}
	return nil, false
}

func (e *lpEngine) structBinary(n *ast.BinaryExpr) ([]lpStructTerm, bool) {
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		if _, _, lin := e.linearForm(n); lin {
			t, _ := e.factorOf(n, 1)
			return []lpStructTerm{t}, true
		}
		l, ok1 := e.structTerms(n.Left)
		r, ok2 := e.structTerms(n.Right)
		if !ok1 || !ok2 || len(l)+len(r) > lpStructMaxTerms {
			return nil, false
		}
		if n.Op == ast.BinarySub {
			r, _ = lpStructMul([]lpStructTerm{{coef: lpInt(-1)}}, r)
		}
		return append(l, r...), true
	case ast.BinaryMul:
		l, ok1 := e.structTerms(n.Left)
		r, ok2 := e.structTerms(n.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		return lpStructMul(l, r)
	case ast.BinaryDiv:
		l, ok1 := e.structTerms(n.Left)
		r, ok2 := e.structTerms(n.Right)
		if !ok1 || !ok2 || len(r) != 1 {
			return nil, false
		}
		return lpStructMul(l, []lpStructTerm{lpStructInvert(r[0])})
	case ast.BinaryPow:
		k, ok := sfbpSmallInteger(n.Right)
		if !ok || k < -lpStructMaxPower || k > lpStructMaxPower {
			return nil, false
		}
		if t, ok := e.factorOf(n.Left, int(k)); ok {
			return []lpStructTerm{t}, true
		}
		base, ok := e.structTerms(n.Left)
		if !ok || len(base) != 1 {
			return nil, false
		}
		out := lpStructTerm{coef: ast.NewPower(cloneExprAST(base[0].coef), lpInt(k))}
		for _, f := range base[0].factors {
			out.factors = append(out.factors, lpFactorPow{beta: f.beta, lin: f.lin, pow: f.pow * int(k)})
		}
		return []lpStructTerm{out}, true
	}
	return nil, false
}

// binomialCoef is the generalised binomial coefficient binom(k, s), k any integer, s >= 0.
func lpGenBinomial(k, s int) *big.Int {
	num := big.NewInt(1)
	for i := 0; i < s; i++ {
		num.Mul(num, big.NewInt(int64(k-i)))
	}
	den := big.NewInt(1)
	for i := 2; i <= s; i++ {
		den.Mul(den, big.NewInt(int64(i)))
	}
	return num.Quo(num, den)
}

// lpMergeFactors combines factors with the same pole (same beta as elements of Q(params)).
func (e *lpEngine) mergeFactors(fs []lpFactorPow) ([]lpFactorPow, bool) {
	var out []lpFactorPow
	for _, f := range fs {
		merged := false
		for i := range out {
			if e.same(out[i].beta, f.beta) {
				out[i].pow += f.pow
				merged = true
				break
			}
		}
		if !merged {
			out = append(out, f)
		}
		if len(out) > lpStructMaxFactor {
			return nil, false
		}
	}
	return out, true
}

// termPoles adds the pole parts of one term into poles (keyed by position in order).
func (e *lpEngine) termPoles(t lpStructTerm, poles *[]*lpPole) bool {
	fs, ok := e.mergeFactors(t.factors)
	if !ok {
		return false
	}
	total := 0
	for _, f := range fs {
		total += f.pow
	}
	if total >= 0 {
		return false
	}
	for i, fi := range fs {
		if fi.pow >= 0 {
			continue
		}
		m := -fi.pow
		series, ok := e.laurentSeries(fs, i, m)
		if !ok {
			return false
		}
		pole := e.poleFor(poles, fi)
		for s := 0; s < m; s++ {
			c := e.tidy(ast.NewMul(cloneExprAST(t.coef), series[s]))
			if sfbpIsZero(c) {
				continue
			}
			j := m - s
			if old := pole.coefs[j]; old != nil {
				c = e.tidy(ast.NewAdd(old, c))
			}
			pole.coefs[j] = c
		}
	}
	return true
}

// laurentSeries is [t^s] prod_{j != i} (t + d_j)^k_j for s < m.
func (e *lpEngine) laurentSeries(fs []lpFactorPow, i, m int) ([]ast.Expr, bool) {
	series := make([]ast.Expr, m)
	series[0] = sfbpOne()
	for s := 1; s < m; s++ {
		series[s] = sfbpZero()
	}
	for j, fj := range fs {
		if j == i {
			continue
		}
		d := e.tidy(ast.NewSub(cloneExprAST(fs[i].beta), cloneExprAST(fj.beta)))
		if sfbpIsZero(d) {
			return nil, false
		}
		next := make([]ast.Expr, m)
		for s := range next {
			next[s] = sfbpZero()
		}
		for a := 0; a < m; a++ {
			for s := 0; a+s < m; s++ {
				bc := lpGenBinomial(fj.pow, s)
				if bc.Sign() == 0 {
					continue
				}
				coef := ast.NewMul(ast.NewInteger(bc), ast.NewPower(cloneExprAST(d), lpInt(int64(fj.pow-s))))
				next[a+s] = ast.NewAdd(next[a+s], ast.NewMul(cloneExprAST(series[a]), coef))
			}
		}
		for s := range next {
			next[s] = e.tidy(next[s])
		}
		series = next
	}
	return series, true
}

func (e *lpEngine) poleFor(poles *[]*lpPole, f lpFactorPow) *lpPole {
	for _, p := range *poles {
		if e.same(p.beta, f.beta) {
			return p
		}
	}
	p := &lpPole{beta: f.beta, lin: f.lin, coefs: map[int]ast.Expr{}}
	*poles = append(*poles, p)
	return p
}

// decomposeStructural is the partial-fraction decomposition of the unexpanded r; ok=false when r is not a sum of
// products of linear factors with negative total degree in every term.
func (e *lpEngine) decomposeStructural(r ast.Expr) (*lpDecomp, bool) {
	if !containsVariable(r, e.variable) {
		return nil, false
	}
	terms, ok := e.structTerms(r)
	if !ok || len(terms) == 0 {
		return nil, false
	}
	var poles []*lpPole
	for _, t := range terms {
		if !e.termPoles(t, &poles) || len(poles) > lpStructMaxPoles {
			return nil, false
		}
	}
	out := &lpDecomp{}
	for _, p := range poles {
		for j, c := range p.coefs {
			if sfbpIsZero(c) {
				delete(p.coefs, j)
			}
		}
		if len(p.coefs) == 0 {
			continue
		}
		if alpha, beta0, ok := e.linearForm(p.lin); ok {
			e.remember([]ast.Expr{beta0, alpha}, []ast.Expr{p.beta})
		}
		out.poles = append(out.poles, p)
	}
	return out, true
}

// structuralReads reports whether decomposeStructural reads r.
func (e *lpEngine) structuralReads(r ast.Expr) bool {
	_, ok := e.decomposeStructural(r)
	return ok
}
