package polynomial

// Term integrals of the exponential / incomplete-gamma route (integrate_exp_gamma.go).
//
// J_j(b, v) = int v^j e^(b*v) dv, b != 0, j an integer:
//
//	j >= 0:  e^(b*v) * sum_{i=0..j} (-1)^(j-i) j!/i! v^i / b^(j-i+1)         (repeated parts)
//	j = -1:  Ei(b*v)                                                         (NIST Handbook 6.2.5: Ei' = e^z/z)
//	j <= -2: (v^(j+1) e^(b*v) - b*J_(j+1)) / (j+1)                           (parts)
//
// Written J_j = e^(b*v)*elem + ei*Ei(b*v). For a non-integer order the theorem of the file comment of
// integrate_exp_gamma.go (NIST Handbook 8.8.13: d/dz Gamma(a,z) = -z^(a-1) e^(-z)) is used instead, in the
// lower form of egLowerGammaTerm when n > 0.

import (
	"math/big"

	"ferratica/ast"
)

// egJ returns elem and ei of J_j(b, v).
func egJ(j int, b, v ast.Expr) (elem, ei ast.Expr) {
	if j >= 0 {
		var sum ast.Expr
		jf := egFactorial(j)
		for i := 0; i <= j; i++ {
			coef := new(big.Rat).SetFrac(jf, egFactorial(i))
			if (j-i)%2 == 1 {
				coef.Neg(coef)
			}
			term := egMul(egRat(coef), egMul(egPowInt(v, int64(i)), egPowInt(b, -int64(j-i+1))))
			sum = egAdd(sum, term)
		}
		return sum, egNum(0)
	}
	if j == -1 {
		return egNum(0), egNum(1)
	}
	pe, pi := egJ(j+1, b, v)
	k := big.NewRat(1, int64(j+1))
	elem = egMul(egRat(k), egSub(egPowInt(v, int64(j+1)), egMul(b, pe)))
	ei = egMul(egRat(new(big.Rat).Neg(k)), egMul(b, pi))
	return elem, ei
}

// egLaurent is one term coef * v^power of a Laurent expansion about a pole (or about 0).
type egLaurent struct {
	coef  ast.Expr
	power int
}

// egExpIntegral accumulates e^(b*t)*elem + sum of special-function terms.
type egExpIntegral struct {
	elem    ast.Expr
	special []egSpecialTerm
}

// egSpecialTerm is (sum of coefs)*factor*function. The coefs are free of the variable; factor is a constant or a locally
// constant unit, nil for 1. Terms that repeat factor*function are one term.
type egSpecialTerm struct {
	coefs            []ast.Expr
	factor, function ast.Expr
}

func (s egSpecialTerm) key() string {
	if s.factor == nil {
		return formatExpr(s.function)
	}
	return formatExpr(s.factor) + " * " + formatExpr(s.function)
}

// addSpecial adds coef*factor*function.
func (acc *egExpIntegral) addSpecial(coef, factor, function ast.Expr) {
	added := egSpecialTerm{coefs: []ast.Expr{coef}, factor: factor, function: function}
	for i, s := range acc.special {
		if s.key() == added.key() {
			acc.special[i].coefs = append(s.coefs, coef)
			return
		}
	}
	acc.special = append(acc.special, added)
}

// specialSum is the sum of the special-function terms without those whose coefficients are proved to cancel
// (special_term_coefficients.go), and nil when none is left.
func (acc *egExpIntegral) specialSum(variable string) ast.Expr {
	var sum ast.Expr
	for _, s := range acc.special {
		coef, vanishes := sumOfCoefficients(s.coefs, variable)
		if vanishes {
			continue
		}
		if s.factor != nil {
			coef = egMul(coef, s.factor)
		}
		sum = egAdd(sum, egMul(coef, s.function))
	}
	return sum
}

// addCentred adds sum_i coef_i * int (t-rho)^(p_i) e^(b*t) dt, written through J with v = t - rho.
// The elementary part carries e^(b*rho)*e^(b*v) = e^(b*t); the Ei part keeps e^(b*rho).
func (acc *egExpIntegral) addCentred(terms []egLaurent, b, t, rho ast.Expr, atZero bool) {
	v := t
	if !atZero {
		v = ast.NewSub(t, rho)
	}
	for _, term := range terms {
		elem, ei := egJ(term.power, b, v)
		acc.elem = egAdd(acc.elem, egMul(term.coef, elem))
		if !egIsNum(ei, 0) {
			var shift ast.Expr
			if !atZero {
				shift = egCall("exp", egMul(b, rho))
			}
			acc.addSpecial(egMul(term.coef, ei), shift, egCall("Ei", egMul(b, v)))
		}
	}
}

// expTimesRational integrates N(t)/D(t)*e^(b*t) with D a pure power delta*(t-rho)^M, or t^k0 times a
// squarefree quadratic or affine factor with explicit roots (the roots of a*t^2+b*t+c are
// (-b +- sqrt(b^2-4ac))/(2a), Lang, Algebra). c must normalize in the variable named by t.
func (c *egCtx) expTimesRational(n, d []ast.Expr, b, t ast.Expr) (*egExpIntegral, bool) {
	acc := &egExpIntegral{}
	q, rm, ok := c.divCoeffs(n, d)
	if !ok {
		return nil, false
	}
	// Polynomial part: about 0.
	var polyTerms []egLaurent
	for i, qi := range q {
		if !c.isZero(qi) {
			polyTerms = append(polyTerms, egLaurent{qi, i})
		}
	}
	acc.addCentred(polyTerms, b, t, nil, true)
	if len(rm) == 1 && c.isZero(rm[0]) {
		return acc, true
	}
	k0 := 0
	for k0 < len(d)-1 && c.isZero(d[k0]) {
		k0++
	}
	dt := d[k0:] // squarefree-or-power part, dt[0] != 0
	r := len(dt) - 1
	// Pure power about rho: D = delta*(t-rho)^M (including M = k0 with rho = 0).
	if rho, delta, m, ok := c.purePower(d); ok {
		shifted, ok := c.shiftCoeffs(rm, rho)
		if !ok {
			return nil, false
		}
		var terms []egLaurent
		for i, mi := range shifted {
			if c.isZero(mi) {
				continue
			}
			co, ok := c.simp(egDiv(mi, delta))
			if !ok {
				return nil, false
			}
			terms = append(terms, egLaurent{co, i - m})
		}
		acc.addCentred(terms, b, t, rho, egIsNum(rho, 0))
		return acc, true
	}
	if r < 1 || r > 2 {
		return nil, false
	}
	// Poles of t^k0*dt(t): simple roots of dt, and 0 of order k0.
	var roots []ast.Expr
	if r == 1 {
		root, ok := c.simp(egNeg(egDiv(dt[0], dt[1])))
		if !ok {
			return nil, false
		}
		roots = []ast.Expr{root}
	} else {
		disc, ok := c.simp(egSub(egMul(dt[1], dt[1]), egMul(egNum(4), egMul(dt[0], dt[2]))))
		if !ok || c.isZero(disc) {
			return nil, false
		}
		sq := egCall("sqrt", disc)
		den := egMul(egNum(2), dt[2])
		roots = []ast.Expr{egDiv(egAdd(egNeg(dt[1]), sq), den), egDiv(egSub(egNeg(dt[1]), sq), den)}
	}
	// Simple poles: residue Rm(rho)/(rho^k0 * dt'(rho)).
	dtp := make([]ast.Expr, 0, r)
	for i := 1; i <= r; i++ {
		dtp = append(dtp, egMul(ast.NewNumberLiteral(big.NewRat(int64(i), 1)), dt[i]))
	}
	for _, rho := range roots {
		res := egDiv(evalCoeffs(rm, rho), egMul(egPowInt(rho, int64(k0)), evalCoeffs(dtp, rho)))
		acc.addSpecial(res, egCall("exp", egMul(b, rho)), egCall("Ei", egMul(b, ast.NewSub(t, rho))))
	}
	// Pole at 0 of order k0: Rm/dt = sum s_j t^j, s_j = (rm_j - sum_{i>=1} dt_i s_(j-i))/dt_0.
	if k0 > 0 {
		s := make([]ast.Expr, k0)
		var terms []egLaurent
		for j := 0; j < k0; j++ {
			num := egNum(0)
			if j < len(rm) {
				num = rm[j]
			}
			for i := 1; i <= r && j-i >= 0; i++ {
				num = egSub(num, egMul(dt[i], s[j-i]))
			}
			sj, ok := c.simp(egDiv(num, dt[0]))
			if !ok {
				return nil, false
			}
			s[j] = sj
			if !c.isZero(sj) {
				terms = append(terms, egLaurent{sj, j - k0})
			}
		}
		acc.addCentred(terms, b, t, nil, true)
	}
	return acc, true
}

// purePower reads d as delta*(t-rho)^M, M >= 1, exactly.
func (c *egCtx) purePower(d []ast.Expr) (rho, delta ast.Expr, m int, ok bool) {
	m = len(d) - 1
	if m < 1 {
		return nil, nil, 0, false
	}
	rho, ok = c.simp(egNeg(egDiv(d[m-1], egMul(ast.NewNumberLiteral(big.NewRat(int64(m), 1)), d[m]))))
	if !ok {
		return nil, nil, 0, false
	}
	delta = d[m]
	shifted, ok := c.shiftCoeffs(d, rho)
	if !ok {
		return nil, nil, 0, false
	}
	for i := 0; i < m; i++ {
		if !c.isZero(shifted[i]) {
			return nil, nil, 0, false
		}
	}
	return rho, delta, m, true
}

// egGammaTerm is int u^m * exp(k*u^n) du for a non-integer order s = (m+1)/n. For n < 0 it is the theorem of
// integrate_exp_gamma.go with the locally constant unit u^(m+1)*(-k*u^n)^(-s) kept explicit (Corless-Jeffrey
// 1996, Thm 3): by the chain rule and NIST 8.8.13,
//
//	d/du [ -(1/n) u^(m+1) (-k u^n)^(-s) Gamma(s, -k u^n) ] = u^m exp(k u^n)
//
// because u^(m+1)*(-k*u^n)^(-s) has zero derivative. For n > 0 that unit jumps at u = 0, where the integrand
// is integrable, so egLowerGammaTerm drops the jumping constant (Ferratica-1pfgo). For n < 0 the
// integrand has an essential singularity at u = 0 and the upper form is the one that stays continuous there
// on the real line when the integrand does: for int x^(-2) exp(-x^(-2)) dx (m = -2, n = -2, s = 1/2) the upper
// form has Gamma(1/2, x^(-2)) -> 0 from both sides of 0, while the lower form tends to -sqrt(pi)*sign(x)/2.
func egGammaTerm(u ast.Expr, m, n *big.Rat, k ast.Expr) ast.Expr {
	if n.Sign() > 0 {
		return egLowerGammaTerm(u, m, n, k)
	}
	s := new(big.Rat).Quo(new(big.Rat).Add(m, big.NewRat(1, 1)), n)
	w := egMul(egNeg(k), egPowRat(u, n))
	unit := egMul(egPowRat(u, new(big.Rat).Add(m, big.NewRat(1, 1))), ast.NewPower(w, egRat(new(big.Rat).Neg(s))))
	g := egCall("GAMMA", egRat(s), w)
	return egMul(egRat(new(big.Rat).Quo(big.NewRat(-1, 1), n)), egMul(unit, g))
}

// egLowerGammaTerm is int u^m * exp(k*u^n) du for n > 0 and a non-integer s = (m+1)/n, written with no unit
// (Ferratica-1pfgo). With z = -k u^n and principal powers, NIST 8.2.3 and 8.2.6 give
//
//	-(1/n) u^(m+1) z^(-s) Gamma(s, z) = -(1/n) u^(m+1) z^(-s) Gamma(s) + (1/n) Gamma(s) u^(m+1) gamma*(s, z),
//
// since z^(-s) z^s = 1 exactly. The first term is the locally constant unit times a constant: it carries the
// jump at u = 0 (u^(m+1) z^(-s) takes different values for u < 0 and u > 0) and has derivative 0, so it is
// dropped. gamma*(s, z) is entire in z (8.2(ii)), so what is left is analytic wherever u^(m+1) is, and it is
// continuous at u = 0 on the real line, since m+1 > 0 (egGammaReduced brings s into (0, 1) and n > 0). By
// 8.5.2, gamma*(s, z) = M(s, s+1, -z)/Gamma(s+1), and n*s = m+1, so
//
//	(1/n) Gamma(s) u^(m+1) gamma*(s, z) = u^(m+1)/(m+1) * M(s, s+1, k*u^n),
//
// the form the Kummer-M exact verifier certifies (kummer_m_exact_verifier.go). For s = 1/2, n = 2(m+1) and
// u^n = (u^(m+1))^2, so 8.4.1 (gamma(1/2, z^2) = sqrt(pi) erf(z); gamma*(1/2, z^2) = erf(z)/z is even in z) and
// erfi(z) = -i erf(iz) (DLMF 7.2.1) give
//
//	(1/n) Gamma(1/2) u^(m+1) gamma*(1/2, -k u^n) = sqrt(pi)/n * erfi(sqrt(k) u^(m+1))/sqrt(k)
//	                                              = sqrt(pi)/n * erf(sqrt(-k) u^(m+1))/sqrt(-k),
//
// both even in the root, so either choice of root is the same function of k; egHalfOrderErfTerm picks the
// one with a real root when the sign of k is known.
func egLowerGammaTerm(u ast.Expr, m, n *big.Rat, k ast.Expr) ast.Expr {
	mp := new(big.Rat).Add(m, big.NewRat(1, 1))
	s := new(big.Rat).Quo(mp, n)
	w := egPowRat(u, mp)
	if s.Cmp(big.NewRat(1, 2)) == 0 {
		return egHalfOrderErfTerm(w, n, k)
	}
	arg := egMul(k, egPowRat(u, n))
	m1 := egCall("Hypergeometric1F1", egRat(s), egRat(new(big.Rat).Add(s, big.NewRat(1, 1))), arg)
	return egMul(egMul(egRat(new(big.Rat).Inv(mp)), w), m1)
}

// egHalfOrderErfTerm is sqrt(pi)/n * erfi(sqrt(k) w)/sqrt(k), written with erf(sqrt(-k) w)/sqrt(-k) when k is a
// negative constant (the same function, see egLowerGammaTerm).
func egHalfOrderErfTerm(w ast.Expr, n *big.Rat, k ast.Expr) ast.Expr {
	fn, radicand := "erfi", k
	if egConstantSign(k) < 0 {
		fn, radicand = "erf", egNegated(k)
	}
	root := egCall("sqrt", radicand)
	if r, ok := extractNumericConstant(radicand); ok {
		if q, exact := exactRationalSqrt(r); exact {
			root = egRat(q)
		}
	}
	scale := egMul(egRat(new(big.Rat).Inv(n)), egCall("sqrt", ast.NewVar("pi")))
	return egMul(scale, egDiv(egCall(fn, egMul(root, w)), root))
}

// egNegated is -e, with a rational, a unary minus or a rational factor folded instead of nested.
func egNegated(e ast.Expr) ast.Expr {
	if r, ok := extractNumericConstant(e); ok {
		return egRat(new(big.Rat).Neg(r))
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return n.Expr
		}
	case *ast.BinaryExpr:
		if r, ok := extractNumericConstant(n.Left); ok {
			switch n.Op {
			case ast.BinaryMul:
				return egMul(egRat(new(big.Rat).Neg(r)), n.Right)
			case ast.BinaryDiv:
				return egDiv(egRat(new(big.Rat).Neg(r)), n.Right)
			}
		}
	}
	return egNeg(e)
}

// egConstantSign is the sign of a real constant free of parameters (a rational, or a numeric expression such as
// log(2)), and 0 when it is not known: a symbolic parameter, or an expression the numeric evaluator cannot read.
// It only chooses between two spellings of one function, so an unknown sign is never wrong.
func egConstantSign(k ast.Expr) int {
	if r, ok := extractNumericConstant(k); ok {
		return r.Sign()
	}
	if len(collectFreeParams(k, "")) > 0 {
		return 0
	}
	sign, err := realExprSign(k)
	if err != nil {
		return 0
	}
	return sign
}
