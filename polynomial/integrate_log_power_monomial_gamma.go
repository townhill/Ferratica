package polynomial

// Products of powers of logarithms of power-monomials, times a sum of power-monomials, in Ei and the incomplete
// gamma function (RUBI 3.1.4, 3.1.5; Ferratica-qbjtu):
//
//	(f*x)^m*(d+e*x^r)^k*(a+b*log(c*x^n))^p,    (e*x)^q*(a+b*log(c*(d*x^m)^n))^p,
//	(g*x)^m*(a+b*log(c*x^n))^p*(d+e*log(f*x^r)),    x^k*(a+b*log(c*x^n))/(d+e*log(f*x^m)),
//	(a+b*log(c*x^n))/(d+e*log(c*x^n))^2,    (a+b*log(c*x^n))/(x*(d+e*log(f*x^m))).
//
// logGammaAnswer (integrate_log_gamma.go) covers one logarithm and a cofactor RATIONAL in an affine W. This file
// covers W = x with symbolic exponents in the cofactor and several logarithms of power-monomials.
//
// THEOREM. Let u = A + B*log(Y) with Y = const*x^alpha (alpha free of x, nonzero), lambda = 1/alpha, and let T be a
// power-monomial: a product of powers base^k (k free of x) whose bases are power-monomials, so that
// T'/T = mu/x with mu free of x. Put sigma = mu + 1. Then
//
//	nu = x*T / Y^(lambda*sigma)   has   D(log nu) = sigma/x - lambda*sigma*alpha/x = 0,
//
// so nu is a locally constant unit (Corless-Jeffrey 1996: the branch factor of a power is locally constant), and
// Y^lambda = exp(lambda*(u-A)/B), dx/x = (lambda/B) du. Hence, with kappa = lambda*sigma/B,
//
//	int T u^P dx = (lambda/B) nu exp(-kappa*A) int u^P exp(kappa*u) du,
//
// and the last integral is J_P(kappa, u) of integrate_exp_gamma_terms.go for an integer P (NIST Handbook 6.2.5,
// Ei' = e^z/z) and -u^(P+1) (-kappa*u)^(-(P+1)) Gamma(P+1, -kappa*u) otherwise (NIST Handbook 8.8.13,
// d/dz Gamma(a,z) = -z^(a-1) e^(-z); the factor u^(P+1)(-kappa*u)^(-(P+1)) is again locally constant). For
// sigma = 0 it is (lambda/B) x*T u^(P+1)/(P+1), or (lambda/B) x*T log(u) for P = -1 (x*T is then the unit nu).
//
// A SECOND LOGARITHM v = A' + B'*log(Y') with Y' = const*x^alpha' is affine in u with locally constant coefficients:
// v = K0 + K1*u with K1 = (B'*alpha')/(B*alpha) and K0 = v - K1*u, since D(v - K1*u) = B'alpha'/x - K1*B*alpha/x = 0.
// So a nonnegative integer power of v expands binomially into powers of u with coefficients D-constant, which move
// outside the integral. K0 is kept as the literal expression v - K1*u (no branch is chosen); for Y' = Y it is
// A' - K1*A, free of x. The powers of u that end in one Ei(kappa*u) are added (special_term_coefficients.go).
//
// ACCEPTANCE: the check against the ORIGINAL integrand (inverseTrigSubstitutionCheck); a decline is "not handled".

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// lpmMaxTerms bounds the expanded cofactor and log-power sums (a hang guard; a decline is "not handled").
const lpmMaxTerms = 64

// lpmMaxPower bounds the integer powers that are expanded binomially.
const lpmMaxPower = 8

// lpmTerm is coef*t with coef free of x and t a power-monomial with t'/t = mu/x.
type lpmTerm struct {
	coef, t, mu ast.Expr
}

// lpmLog is base^expo with base = a + b*log(phi), phi = const*x^alpha.
type lpmLog struct {
	base, a, b, phi, alpha, expo ast.Expr
	key                          string
}

// lpmMonomials reads e as a sum of power-monomial terms.
func lpmMonomials(e ast.Expr, variable string) ([]lpmTerm, bool) {
	if !containsVariable(e, variable) {
		return []lpmTerm{{coef: e, t: egNum(1), mu: egNum(0)}}, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return []lpmTerm{{coef: egNum(1), t: n, mu: egNum(1)}}, true
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			ts, ok := lpmMonomials(n.Expr, variable)
			if !ok {
				return nil, false
			}
			out := make([]lpmTerm, len(ts))
			for i, t := range ts {
				out[i] = lpmTerm{coef: egNeg(t.coef), t: t.t, mu: t.mu}
			}
			return out, true
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, okL := lpmMonomials(n.Left, variable)
			r, okR := lpmMonomials(n.Right, variable)
			if !okL || !okR || len(l)+len(r) > lpmMaxTerms {
				return nil, false
			}
			out := append([]lpmTerm{}, l...)
			for _, t := range r {
				if n.Op == ast.BinarySub {
					t.coef = egNeg(t.coef)
				}
				out = append(out, t)
			}
			return out, true
		case ast.BinaryMul:
			l, okL := lpmMonomials(n.Left, variable)
			r, okR := lpmMonomials(n.Right, variable)
			if !okL || !okR {
				return nil, false
			}
			return lpmProduct(l, r)
		case ast.BinaryDiv:
			l, okL := lpmMonomials(n.Left, variable)
			r, okR := lpmMonomials(n.Right, variable)
			if !okL || !okR || len(r) != 1 {
				return nil, false
			}
			inv := lpmTerm{coef: egDiv(egNum(1), r[0].coef), t: egDiv(egNum(1), r[0].t), mu: egNeg(r[0].mu)}
			return lpmProduct(l, []lpmTerm{inv})
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return nil, false
			}
			return lpmPower(n.Left, n.Right, e, variable)
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return lpmPower(n.Args[0], ast.NewDiv(egNum(1), egNum(2)), e, variable)
		}
	}
	return nil, false
}

// lpmPower reads whole = base^k. A power-monomial base keeps the power unsplit (its branch is the integrand's);
// a sum is expanded for a small positive integer k.
func lpmPower(base, k, whole ast.Expr, variable string) ([]lpmTerm, bool) {
	ts, ok := lpmMonomials(base, variable)
	if !ok {
		return nil, false
	}
	if len(ts) == 1 {
		return []lpmTerm{{coef: egNum(1), t: whole, mu: egMul(k, ts[0].mu)}}, true
	}
	kr, isNum := extractNumericConstant(k)
	if !isNum || !kr.IsInt() || kr.Sign() <= 0 || kr.Cmp(big.NewRat(lpmMaxPower, 1)) > 0 {
		return nil, false
	}
	out := []lpmTerm{{coef: egNum(1), t: egNum(1), mu: egNum(0)}}
	for i := int64(0); i < kr.Num().Int64(); i++ {
		if out, ok = lpmProduct(out, ts); !ok {
			return nil, false
		}
	}
	return out, true
}

func lpmProduct(l, r []lpmTerm) ([]lpmTerm, bool) {
	if len(l)*len(r) > lpmMaxTerms {
		return nil, false
	}
	out := make([]lpmTerm, 0, len(l)*len(r))
	for _, a := range l {
		for _, b := range r {
			out = append(out, lpmTerm{coef: egMul(a.coef, b.coef), t: egMul(a.t, b.t), mu: egAdd(a.mu, b.mu)})
		}
	}
	return out, true
}

// lpmSplit reads the integrand as cofactor * prod of log powers.
func lpmSplit(parsed ast.Expr, variable string) (cof ast.Expr, logs []*lpmLog, ok bool) {
	cof, ok = egNum(1), true
	byKey := map[string]*lpmLog{}
	var walk func(e ast.Expr, inv bool)
	walk = func(e ast.Expr, inv bool) {
		if !ok {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				cof = egNeg(cof)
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
		base, expo := e, ast.Expr(egNum(1))
		if pw, isPow := e.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow && !containsVariable(pw.Right, variable) {
			base, expo = pw.Left, pw.Right
		}
		if containsLogCall(base) && containsVariable(base, variable) {
			a, b, phi, okD := lgDecomposeSum(base, variable)
			if !okD {
				ok = false
				return
			}
			w, alpha, direct := lgArgument(phi, variable)
			if sym, isSym := w.(*ast.Symbol); !direct || !isSym || sym.Name != variable {
				ok = false
				return
			}
			if inv {
				expo = egNeg(expo)
			}
			key := strings.TrimSpace(formatExpr(base))
			if l, seen := byKey[key]; seen {
				l.expo = egAdd(l.expo, expo)
				return
			}
			l := &lpmLog{base: base, a: a, b: b, phi: phi, alpha: alpha, expo: expo, key: key}
			byKey[key] = l
			logs = append(logs, l)
			return
		}
		if inv {
			cof = egDiv(cof, e)
		} else {
			cof = egMul(cof, e)
		}
	}
	walk(parsed, false)
	if !ok || len(logs) == 0 || containsLogCall(cof) {
		return nil, nil, false
	}
	return cof, logs, true
}

// lpmSmallNonnegInt is e as a nonnegative integer at most lpmMaxPower.
func lpmSmallNonnegInt(e ast.Expr) (int, bool) {
	r, ok := extractNumericConstant(e)
	if !ok || !r.IsInt() || r.Sign() < 0 || r.Cmp(big.NewRat(lpmMaxPower, 1)) > 0 {
		return 0, false
	}
	return int(r.Num().Int64()), true
}

// lpmUPower is coef * u^(main.expo + shift).
type lpmUPower struct {
	coef  ast.Expr
	shift int
}

// logPowerMonomialAnswer builds the antiderivative of the file comment, or declines.
func logPowerMonomialAnswer(parsed ast.Expr, variable string) (ast.Expr, bool) {
	cof, logs, ok := lpmSplit(parsed, variable)
	if !ok {
		return nil, false
	}
	// The main logarithm: the one whose power is not a small nonnegative integer (at most one), else the first.
	main := logs[0]
	nonInt := 0
	for _, l := range logs {
		if _, isInt := lpmSmallNonnegInt(l.expo); !isInt {
			main = l
			nonInt++
		}
	}
	if nonInt > 1 {
		return nil, false
	}
	c := newEgCtx(variable, parsed)
	if c.isZero(main.alpha) || c.isZero(main.b) {
		return nil, false
	}
	// The other logarithms as polynomials in u with D-constant coefficients.
	poly := []lpmUPower{{coef: egNum(1), shift: 0}}
	for _, l := range logs {
		if l == main {
			continue
		}
		k, _ := lpmSmallNonnegInt(l.expo)
		k1 := egDiv(egMul(l.b, l.alpha), egMul(main.b, main.alpha))
		if s, okS := c.simp(k1); okS {
			k1 = s
		}
		k0 := egSub(l.base, egMul(k1, main.base))
		if strings.TrimSpace(formatExpr(l.phi)) == strings.TrimSpace(formatExpr(main.phi)) {
			if s, okS := c.simp(egSub(l.a, egMul(k1, main.a))); okS {
				k0 = s
			}
		}
		var next []lpmUPower
		for _, p := range poly {
			for j := 0; j <= k; j++ {
				coef := egMul(egRat(new(big.Rat).SetInt(egBinomial(k, j))), egMul(egPowInt(k0, int64(k-j)), egPowInt(k1, int64(j))))
				next = append(next, lpmUPower{coef: egMul(p.coef, coef), shift: p.shift + j})
			}
		}
		if len(next) > lpmMaxTerms {
			return nil, false
		}
		poly = next
	}
	monos, ok := lpmMonomials(cof, variable)
	if !ok || len(monos)*len(poly) > lpmMaxTerms {
		return nil, false
	}
	monos = lpmMergeTerms(monos)
	poly = lpmMergePowers(poly)
	x := ast.Expr(ast.NewVar(variable))
	u := main.base
	lambda := egDiv(egNum(1), main.alpha)
	acc := &egExpIntegral{}
	for _, mo := range monos {
		for _, p := range poly {
			if !lpmTermIntegral(c, acc, mo, p, main, u, lambda, x) {
				return nil, false
			}
		}
	}
	total := egAdd(acc.elem, acc.specialSum(variable))
	if total == nil {
		return nil, false
	}
	return total, true
}

// lpmTermIntegral adds int mo.coef*mo.t * p.coef * u^(P+shift) dx to acc, by the theorem of the file comment.
func lpmTermIntegral(c *egCtx, acc *egExpIntegral, mo lpmTerm, p lpmUPower, main *lpmLog, u, lambda, x ast.Expr) bool {
	tidy := func(e ast.Expr) ast.Expr {
		if containsVariable(e, c.variable) {
			return e
		}
		if s, ok := c.simp(e); ok {
			return s
		}
		return e
	}
	scale := egMul(egMul(tidy(mo.coef), p.coef), tidy(egDiv(lambda, main.b)))
	sigma := tidy(egAdd(mo.mu, egNum(1)))
	q := tidy(egAdd(main.expo, egNum(int64(p.shift))))
	if c.isZero(sigma) {
		// x*T is still a locally constant unit, not necessarily 1: (2*x)^(-1) gives 1/2, sqrt(x^2)/x^2 a sign.
		xt := egMul(x, mo.t)
		if s, okS := c.simp(xt); okS && !containsVariable(s, c.variable) {
			xt = s
		}
		scale = egMul(scale, xt)
		if egIsNum(q, -1) {
			acc.elem = egAdd(acc.elem, egMul(scale, egCall("log", u)))
			return true
		}
		q1 := tidy(egAdd(q, egNum(1)))
		acc.elem = egAdd(acc.elem, egMul(scale, egDiv(ast.NewPower(u, q1), q1)))
		return true
	}
	kappa := tidy(egDiv(egMul(lambda, sigma), main.b))
	nu := egDiv(egMul(x, mo.t), ast.NewPower(main.phi, tidy(egMul(lambda, sigma))))
	unit := egMul(nu, egCall("exp", tidy(egNeg(egMul(kappa, main.a)))))
	if qr, isNum := extractNumericConstant(q); isNum && qr.IsInt() && qr.Num().IsInt64() {
		j := qr.Num().Int64()
		if j > lpmMaxTerms || j < -lpmMaxTerms {
			return false
		}
		elem, ei := egJ(int(j), kappa, u)
		acc.elem = egAdd(acc.elem, egMul(scale, egMul(egMul(x, mo.t), egOrZero(elem))))
		if !egIsNum(ei, 0) {
			acc.addSpecial(egMul(scale, ei), unit, egCall("Ei", egMul(kappa, u)))
		}
		return true
	}
	q1 := tidy(egAdd(q, egNum(1)))
	z := egMul(egNeg(kappa), u)
	g := egMul(egNeg(ast.NewPower(u, q1)), egMul(ast.NewPower(z, egNeg(q1)), egCall("GAMMA", q1, z)))
	acc.addSpecial(scale, unit, g)
	return true
}

// lpmMergeTerms adds the coefficients of terms with the same power-monomial.
func lpmMergeTerms(ts []lpmTerm) []lpmTerm {
	var out []lpmTerm
	index := map[string]int{}
	for _, t := range ts {
		key := strings.TrimSpace(formatExpr(t.t))
		if i, seen := index[key]; seen {
			out[i].coef = egAdd(out[i].coef, t.coef)
			continue
		}
		index[key] = len(out)
		out = append(out, t)
	}
	return out
}

// lpmMergePowers adds the coefficients of equal shifts.
func lpmMergePowers(ps []lpmUPower) []lpmUPower {
	var out []lpmUPower
	index := map[int]int{}
	for _, p := range ps {
		if i, seen := index[p.shift]; seen {
			out[i].coef = egAdd(out[i].coef, p.coef)
			continue
		}
		index[p.shift] = len(out)
		out = append(out, p)
	}
	return out
}
