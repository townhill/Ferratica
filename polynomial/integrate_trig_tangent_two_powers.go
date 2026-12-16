package polynomial

// Tangent-chart images with symbolic powers of linear forms in u = tan(theta) (or cot(theta)) times a rational
// function of u, integrated by partial fractions into Gauss 2F1 and Appell F1 terms (RUBI 4.3.4 line 163,
// Ferratica-at9jm.5):
//
//	(a+b*tan(e+f*x))^m*(c+d*tan(e+f*x))^n*(A+B*tan(e+f*x)+C*tan(e+f*x)^2).
//
// On main that row ran past 120 s and returned nothing: the pre-exact odd-parity chain integrated its image
// (a+b*u)^m*(c+d*u)^n*(A+B*u+C*u^2)/(f*(1+u^2)) as a nested request, where the special-function routes never
// run and the parallel Risch heuristic ground for ~35 s; then the exact core built the exp-of-log tower of the
// two symbolic powers (~45 s of PolyMV gcds), and the post-failure derivative-divides route sent the image
// to the same nested grind. The batch-23 special-image route (integrate_trig_tangent_special_image.go),
// which would read the image, is post-failure and never ran, and its builders had no rule for two
// symbolic powers over the poles u = +-i.
//
// MATHEMATICS. theta = alpha + beta*x, u = tan(theta), D(u) = beta*(1+u^2) (cot: -beta*(1+u^2)); the image h(u)
// with dx = du/(beta*(1+u^2)) is built by the tangent chart of the special-image route (ttsiImage).
//
//  1. Reading. h(u) = K * L_1^m * L_2^n * N(u) / prod_k P_k^(n_k), where L_1, L_2 (L_2 optional) are linear in u
//     with NON-INTEGER exponents m, n, K is free of u, N is a polynomial and the P_k = p_k0 + p_k1*u are linear
//     with positive integer orders n_k. A base q*(1+u^2) with an integer exponent E is split over Q(i) as
//     q^E*(1+i*u)^E*(1-i*u)^E, an identity of rational functions. A pole factor P proportional to L_j is
//     folded into the power: P = r*L_j with r free of u, and r^(-k)*L_j^(e-k) = P^(-k)*L_j^e exactly for an
//     integer k (z^e*z^(-k) = z^(e-k) for principal powers: one logarithm). Two powers with one root are
//     declined.
//
//  2. Partial fractions in s = L_1 = alpha_1 + beta_1*u. With u = (s - alpha_1)/beta_1 every pole factor is
//     P_k = gamma_k*(1 - s/sigma_k), gamma_k = (p_k0*beta_1 - p_k1*alpha_1)/beta_1, sigma_k = L_1(r_k) where
//     r_k = -p_k0/p_k1 is the root of P_k (sigma_k != 0 since P_k is not proportional to L_1). Then
//
//     N(u(s)) / prod_k (1 - s/sigma_k)^(n_k) = sum_j q_j s^j + sum_k sum_(l=1..n_k) c_kl (1 - s/sigma_k)^(-l),
//
//     with c_(k,n_k-q) the z^q coefficient of G_k(z) = z^(n_k) * (that quotient) at s = sigma_k*(1 - z):
//     G_k(z) = N(u(sigma_k(1-z))) * prod_(j!=k) A_j^(-n_j) (1 + B_j z)^(-n_j), A_j = (sigma_j - sigma_k)/sigma_j,
//     B_j = sigma_k/(sigma_j - sigma_k) (1 - sigma_k(1-z)/sigma_j = A_j (1 + B_j z)), and the polynomial part
//     q_j by Euclidean division. This is the complete partial fraction decomposition with respect to the
//     factorization prod (1 - s/sigma_k)^(n_k) (Bronstein, Symbolic Integration I, §1.3 p.16: it exists and is
//     unique; every factor here is linear, so its numerators are constants), its numerators read off as Taylor
//     coefficients at each pole.
//
//  3. Termwise integration. L_2 = gamma*(1 - zeta*s) with gamma = (c0*beta_1 - c1*alpha_1)/beta_1 and
//     zeta = -c1/(c0*beta_1 - c1*alpha_1) for L_2 = c0 + c1*u. The ratio W = L_2^n/(1 - zeta*s)^n has zero
//     logarithmic derivative, so it is locally constant (Corless-Jeffrey, The Unwinding Number, SIGSAM
//     Bulletin 30(2) 1996, Theorem 5(b) p.31: (z1*z2)^w = z1^w*z2^w*exp(2*pi*i*w*K(ln z1 + ln z2))) and is
//     kept as written: RUBI's (c+d*t)^n/(b*(c+d*t)/(b*c-a*d))^n. For mu not a nonpositive integer,
//
//     d/ds [ s^mu/mu * F1(mu; beta, beta'; mu+1; x*s, y*s) ] = s^(mu-1) (1 - x*s)^(-beta) (1 - y*s)^(-beta'),
//
//     termwise from the double series NIST Handbook 16.13.1 (p.413; pdf/NIST_Handbook_2010_Ch16_..., PDF page 11):
//     (mu)_(i+j)/(mu+1)_(i+j) = mu/(mu+i+j) cancels the factor from differentiating s^(mu+i+j), and the
//     binomial series (1 - X)^(-beta) = sum (beta)_i X^i/i! (DLMF 15.4.6, F(a,b;b;z) = (1-z)^(-a)). With
//     beta' = 0 it is the Gauss case, d/ds [s^mu/mu * 2F1(mu, beta; mu+1; x*s)] = s^(mu-1) (1 - x*s)^(-beta)
//     (DLMF 15.2.1). So, termwise,
//
//     int s^(m+j) (1 - zeta s)^n ds = s^(m+j+1)/(m+j+1) * 2F1(m+j+1, -n; m+j+2; zeta*s),
//     int s^m (1 - zeta s)^n (1 - s/sigma)^(-l) ds = s^(m+1)/(m+1) * F1(m+1; -n, l; m+2; zeta*s, s/sigma),
//
//     and without L_2: s^(m+j+1)/(m+j+1) and s^(m+1)/(m+1) * 2F1(m+1, l; m+2; s/sigma). Since l is an integer,
//     gamma_k^(-l) (1 - s/sigma_k)^(-l) = P_k^(-l) exactly. The answer is H(u) = K/beta_1 * prod_k gamma_k^(-n_k)
//     * W * (sum of the terms), and int h(u) du = H(u) by the chain rule ds = beta_1 du. RUBI's row 163 answer is
//     exactly this with sigma = a -+ i*b for the poles u = +-i of 1/(1+u^2) = 1/((1+i*u)(1-i*u)).
//
//     The F1 continuation is the repo's convention (CLAUDE.md, NIST Ch.16 note): along the ray from the origin,
//     which keeps the derivative identity (both sides continue analytically along the same ray). The assembled
//     answer ships only on the branch-aware complex-AD certificate against the ORIGINAL integrand.
//
// The certificate that no elementary antiderivative exists, and the pre-core route it gates, are in
// integrate_trig_tangent_two_powers_precore.go. The builder is also a candidate of the post-failure special-image
// route (ttsiCandidates), after its older builders. A decline is "not handled", never a verdict.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Cost guards, not mathematics (CLAUDE.md §7): above them the builder declines ("not handled"); the correct
// behaviour there is the same expansion, unbounded.
const (
	ttpMaxNumeratorDegree = 8  // degree of N(u)
	ttpMaxPoleOrder       = 6  // sum of the pole orders n_k
	ttpMaxPoles           = 4  // distinct pole factors P_k
	ttpMaxTerms           = 24 // terms of the assembled antiderivative
)

// ttpLinear is the linear form p0 + p1*u.
type ttpLinear struct{ p0, p1 ast.Expr }

// ttpPower is base^exp with base linear in u (written as in the image) and exp not an integer.
type ttpPower struct {
	base ast.Expr
	lin  ttpLinear
	exp  ast.Expr
}

// ttpPole is P^(-order), P linear in u.
type ttpPole struct {
	lin   ttpLinear
	order int
}

// ttpImage is the reading h(u) = konst * prod powers * N(u) / prod poles (file comment, 1).
type ttpImage struct {
	uVar   string
	konst  []ast.Expr
	powers []*ttpPower
	num    []ast.Expr // N(u) = sum num[j]*u^j
	poles  []*ttpPole
	eng    *sfbpEngine
}

func ttpRat(n, d int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, d)) }

// ttpCoefficients reads e as a polynomial in uVar with u-free coefficients (ascending, trailing zeros trimmed).
func ttpCoefficients(e ast.Expr, uVar string, eng *sfbpEngine) ([]ast.Expr, bool) {
	coeffs, ok := sfbpCollect(e, uVar)
	if !ok {
		return nil, false
	}
	deg := -1
	for k, c := range coeffs {
		if k < 0 || containsVariable(c, uVar) {
			return nil, false
		}
		if k > deg {
			deg = k
		}
	}
	if deg < 0 {
		return nil, false
	}
	out := make([]ast.Expr, deg+1)
	for k := range out {
		if c, has := coeffs[k]; has {
			out[k] = eng.tidy(c)
		} else {
			out[k] = sfbpZero()
		}
	}
	for len(out) > 1 && sfbpIsZero(out[len(out)-1]) {
		out = out[:len(out)-1]
	}
	return out, true
}

// ttpReadLinear reads a linear form p0 + p1*u with p1 not literally zero.
func ttpReadLinear(e ast.Expr, uVar string, eng *sfbpEngine) (ttpLinear, bool) {
	c, ok := ttpCoefficients(e, uVar, eng)
	if !ok || len(c) != 2 || sfbpIsZero(c[1]) {
		return ttpLinear{}, false
	}
	return ttpLinear{p0: c[0], p1: c[1]}, true
}

// ttpCross is p0*q1 - p1*q0: zero exactly when the two linear forms are proportional (same root).
func ttpCross(p, q ttpLinear) ast.Expr {
	return ast.NewSub(ast.NewMul(cloneExprAST(p.p0), cloneExprAST(q.p1)), ast.NewMul(cloneExprAST(p.p1), cloneExprAST(q.p0)))
}

// ttpProportional reports p = r*q with r free of u, by the exact zero test of the cross determinant
// (ttsiExactZero); "cannot decide" is "not proportional", which can only make the builder decline later.
func ttpProportional(p, q ttpLinear, uVar string) bool {
	return ttsiExactZero(ttpCross(p, q), uVar)
}

// ttpReadImage reads the image (file comment, 1). ok=false is "not this shape".
func ttpReadImage(image ast.Expr, uVar string, params []string) (*ttpImage, bool) {
	used := map[string]bool{}
	collectFreeSymbols(image, used)
	names := append([]string(nil), params...)
	for name := range used {
		if name != uVar && !itsIsParam(name, names) {
			names = append(names, name)
		}
	}
	eng := &sfbpEngine{variable: uVar, params: names, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	r := &ttpImage{uVar: uVar, num: []ast.Expr{sfbpOne()}, eng: eng}
	for _, f := range spFlatten(sfbpNormalForm(cloneExprAST(image), uVar), false, nil) {
		E := f.exponent()
		if containsVariable(E, uVar) {
			return nil, false
		}
		if !containsVariable(f.base, uVar) {
			r.konst = append(r.konst, spProduct([]spFactor{f}))
			continue
		}
		if k, isInt := sfbpSmallInteger(E); isInt {
			if !r.addIntegerFactor(f.base, int(k)) {
				return nil, false
			}
			continue
		}
		if lit, isLit := evalNumericRationalConstant(E); isLit && lit.IsInt() {
			return nil, false // an integer power beyond sfbpSmallInteger's range: a cost decline, not a power base
		}
		lin, ok := ttpReadLinear(f.base, uVar, eng)
		if !ok {
			return nil, false
		}
		merged := false
		for _, p := range r.powers {
			if sfbpKey(p.base) == sfbpKey(f.base) {
				p.exp = eng.tidy(ast.NewAdd(p.exp, cloneExprAST(E)))
				merged = true
				break
			}
		}
		if !merged {
			r.powers = append(r.powers, &ttpPower{base: cloneExprAST(f.base), lin: lin, exp: cloneExprAST(E)})
		}
	}
	if len(r.powers) == 0 || len(r.powers) > 2 {
		return nil, false
	}
	for _, p := range r.powers {
		if _, isInt := sfbpSmallInteger(p.exp); isInt {
			return nil, false // exponents that cancelled to an integer: a rational integrand, not this route's
		}
	}
	if len(r.powers) == 2 && ttpProportional(r.powers[0].lin, r.powers[1].lin, uVar) {
		return nil, false
	}
	r.foldPoles()
	if len(r.num)-1 > ttpMaxNumeratorDegree || len(r.poles) > ttpMaxPoles {
		return nil, false
	}
	total := 0
	for _, p := range r.poles {
		total += p.order
	}
	if total > ttpMaxPoleOrder {
		return nil, false
	}
	return r, true
}

// addIntegerFactor records base^k for an integer k: a linear numerator factor or pole, the split of q*(1+u^2), or
// a polynomial numerator factor.
func (r *ttpImage) addIntegerFactor(base ast.Expr, k int) bool {
	if k == 0 {
		return true
	}
	uVar, eng := r.uVar, r.eng
	if lin, ok := ttpReadLinear(base, uVar, eng); ok {
		return r.addLinear(lin, k)
	}
	if q, ok := ttsiConjugateQuadratic(base, uVar); ok {
		// q*(1+u^2) = q*(1+i*u)*(1-i*u), an identity of polynomials; an integer power distributes exactly.
		r.konst = append(r.konst, ast.NewPower(cloneExprAST(q), ast.NewInteger(big.NewInt(int64(k)))))
		plus := ttpLinear{p0: sfbpOne(), p1: trigEulerImaginaryUnit()}
		minus := ttpLinear{p0: sfbpOne(), p1: sfbpNegate(trigEulerImaginaryUnit())}
		return r.addLinear(plus, k) && r.addLinear(minus, k)
	}
	if k < 0 {
		return false
	}
	c, ok := ttpCoefficients(base, uVar, eng)
	if !ok || len(c) < 2 {
		return false
	}
	for i := 0; i < k; i++ {
		r.num = r.polyMul(r.num, c)
		if len(r.num)-1 > ttpMaxNumeratorDegree {
			return false
		}
	}
	return true
}

// addLinear records lin^k: a numerator factor for k > 0, a pole of order -k (merged with a pole of the same root,
// the constant ratio going to konst) for k < 0.
func (r *ttpImage) addLinear(lin ttpLinear, k int) bool {
	if k > 0 {
		for i := 0; i < k; i++ {
			r.num = r.polyMul(r.num, []ast.Expr{lin.p0, lin.p1})
			if len(r.num)-1 > ttpMaxNumeratorDegree {
				return false
			}
		}
		return true
	}
	for _, p := range r.poles {
		if ttpProportional(lin, p.lin, r.uVar) {
			// lin = (lin.p1/p.p1)*P, so lin^k = (lin.p1/p.p1)^k * P^k.
			r.konst = append(r.konst, ast.NewPower(r.eng.tidy(ast.NewDiv(cloneExprAST(lin.p1), cloneExprAST(p.lin.p1))),
				ast.NewInteger(big.NewInt(int64(k)))))
			p.order -= k
			return true
		}
	}
	r.poles = append(r.poles, &ttpPole{lin: lin, order: -k})
	return true
}

// foldPoles moves a pole proportional to a power base into that power's exponent (file comment, 1).
func (r *ttpImage) foldPoles() {
	var kept []*ttpPole
	for _, p := range r.poles {
		folded := false
		for _, pw := range r.powers {
			if !ttpProportional(p.lin, pw.lin, r.uVar) {
				continue
			}
			// P = (p1/l1)*L, so P^(-k) = (p1/l1)^(-k) * L^(-k) and L^e * L^(-k) = L^(e-k).
			ratio := r.eng.tidy(ast.NewDiv(cloneExprAST(p.lin.p1), cloneExprAST(pw.lin.p1)))
			r.konst = append(r.konst, ast.NewPower(ratio, ast.NewInteger(big.NewInt(int64(-p.order)))))
			pw.exp = r.eng.tidy(ast.NewSub(pw.exp, ast.NewInteger(big.NewInt(int64(p.order)))))
			folded = true
			break
		}
		if !folded {
			kept = append(kept, p)
		}
	}
	r.poles = kept
}

// polyMul multiplies two coefficient lists, each coefficient tidied.
func (r *ttpImage) polyMul(a, b []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(a)+len(b)-1)
	for i := range out {
		out[i] = sfbpZero()
	}
	for i, x := range a {
		if sfbpIsZero(x) {
			continue
		}
		for j, y := range b {
			if sfbpIsZero(y) {
				continue
			}
			out[i+j] = sfbpAdd(out[i+j], ast.NewMul(cloneExprAST(x), cloneExprAST(y)))
		}
	}
	for i := range out {
		out[i] = r.eng.tidy(out[i])
	}
	for len(out) > 1 && sfbpIsZero(out[len(out)-1]) {
		out = out[:len(out)-1]
	}
	return out
}

// polyCompose returns p(c0 + c1*z) as coefficients in z (Horner).
func (r *ttpImage) polyCompose(p []ast.Expr, c0, c1 ast.Expr) []ast.Expr {
	out := []ast.Expr{sfbpZero()}
	for j := len(p) - 1; j >= 0; j-- {
		out = r.polyMul(out, []ast.Expr{c0, c1})
		out[0] = r.eng.tidy(sfbpAdd(out[0], cloneExprAST(p[j])))
	}
	return out
}

// seriesMul is the product of two power series truncated after z^(order-1).
func (r *ttpImage) seriesMul(a, b []ast.Expr, order int) []ast.Expr {
	out := make([]ast.Expr, order)
	for i := range out {
		out[i] = sfbpZero()
	}
	for i := 0; i < len(a) && i < order; i++ {
		for j := 0; j < len(b) && i+j < order; j++ {
			out[i+j] = sfbpAdd(out[i+j], ast.NewMul(cloneExprAST(a[i]), cloneExprAST(b[j])))
		}
	}
	for i := range out {
		out[i] = r.eng.tidy(out[i])
	}
	return out
}

// binomialSeries returns (1 + B z)^(-n) truncated after z^(order-1): coefficient (-1)^q binom(n+q-1, q) B^q.
func (r *ttpImage) binomialSeries(B ast.Expr, n, order int) []ast.Expr {
	out := make([]ast.Expr, order)
	for q := 0; q < order; q++ {
		c := new(big.Int).Binomial(int64(n+q-1), int64(q))
		if q%2 == 1 {
			c.Neg(c)
		}
		coef := ast.NewNumberLiteral(new(big.Rat).SetInt(c))
		if q == 0 {
			out[q] = coef
			continue
		}
		out[q] = r.eng.tidy(ast.NewMul(coef, ast.NewPower(cloneExprAST(B), ast.NewInteger(big.NewInt(int64(q))))))
	}
	return out
}

// ttpPartialFractions holds the decomposition of file comment, 2.
type ttpPartialFractions struct {
	sigma []ast.Expr         // sigma_k = L_1(r_k)
	gamma []ast.Expr         // gamma_k
	poly  []ast.Expr         // q_j
	coefs []map[int]ast.Expr // coefs[k][l] = c_kl
}

// partialFractions expands N(u(s)) / prod (1 - s/sigma_k)^(n_k) (file comment, 2).
func (r *ttpImage) partialFractions() (*ttpPartialFractions, bool) {
	eng := r.eng
	l1 := r.powers[0].lin
	alpha, beta := l1.p0, l1.p1
	pf := &ttpPartialFractions{}
	for _, p := range r.poles {
		// sigma_k = alpha - beta*p0/p1, gamma_k = (p0*beta - p1*alpha)/beta.
		sigma := eng.tidy(ast.NewSub(cloneExprAST(alpha), ast.NewDiv(ast.NewMul(cloneExprAST(beta), cloneExprAST(p.lin.p0)), cloneExprAST(p.lin.p1))))
		gamma := eng.tidy(ast.NewDiv(ast.NewSub(ast.NewMul(cloneExprAST(p.lin.p0), cloneExprAST(beta)), ast.NewMul(cloneExprAST(p.lin.p1), cloneExprAST(alpha))), cloneExprAST(beta)))
		if sfbpIsZero(sigma) || sfbpIsZero(gamma) {
			return nil, false
		}
		pf.sigma = append(pf.sigma, sigma)
		pf.gamma = append(pf.gamma, gamma)
	}
	// N(u(s)), u = (s - alpha)/beta.
	ns := r.polyCompose(r.num, eng.tidy(ast.NewDiv(sfbpNegate(cloneExprAST(alpha)), cloneExprAST(beta))), eng.tidy(ast.NewDiv(sfbpOne(), cloneExprAST(beta))))
	// Principal parts.
	for k, p := range r.poles {
		sk := pf.sigma[k]
		// N(u(sigma_k*(1-z))).
		g := r.polyCompose(ns, sk, sfbpNegate(cloneExprAST(sk)))
		if len(g) > p.order {
			g = g[:p.order]
		}
		for j, q := range r.poles {
			if j == k {
				continue
			}
			sj := pf.sigma[j]
			diff := eng.tidy(ast.NewSub(cloneExprAST(sj), cloneExprAST(sk)))
			if sfbpIsZero(diff) {
				return nil, false
			}
			A := eng.tidy(ast.NewDiv(diff, cloneExprAST(sj)))
			B := eng.tidy(ast.NewDiv(cloneExprAST(sk), diff))
			factor := r.binomialSeries(B, q.order, p.order)
			for i := range factor {
				factor[i] = eng.tidy(ast.NewMul(factor[i], ast.NewPower(cloneExprAST(A), ast.NewInteger(big.NewInt(int64(-q.order))))))
			}
			g = r.seriesMul(g, factor, p.order)
		}
		coefs := map[int]ast.Expr{}
		for q := 0; q < p.order && q < len(g); q++ {
			if !sfbpIsZero(g[q]) {
				coefs[p.order-q] = g[q]
			}
		}
		pf.coefs = append(pf.coefs, coefs)
	}
	// Polynomial part: long division of N(u(s)) by prod (1 - s/sigma_k)^(n_k).
	den := []ast.Expr{sfbpOne()}
	for k, p := range r.poles {
		for i := 0; i < p.order; i++ {
			den = r.polyMul(den, []ast.Expr{sfbpOne(), eng.tidy(ast.NewDiv(ttpRat(-1, 1), cloneExprAST(pf.sigma[k])))})
		}
	}
	rem := append([]ast.Expr(nil), ns...)
	dd := len(den) - 1
	if len(rem)-1 >= dd {
		quot := make([]ast.Expr, len(rem)-dd)
		lead := den[dd]
		for deg := len(rem) - 1; deg >= dd; deg-- {
			q := eng.tidy(ast.NewDiv(cloneExprAST(rem[deg]), cloneExprAST(lead)))
			quot[deg-dd] = q
			if sfbpIsZero(q) {
				continue
			}
			for i := 0; i <= dd; i++ {
				rem[deg-dd+i] = eng.tidy(ast.NewSub(cloneExprAST(rem[deg-dd+i]), ast.NewMul(cloneExprAST(q), cloneExprAST(den[i]))))
			}
		}
		pf.poly = quot
	}
	return pf, true
}

// antiderivative returns H(u) with H' = h (file comment, 3), or false.
func (r *ttpImage) antiderivative() (ast.Expr, bool) {
	eng := r.eng
	pf, ok := r.partialFractions()
	if !ok {
		return nil, false
	}
	p1 := r.powers[0]
	alpha, beta := p1.lin.p0, p1.lin.p1
	s := func() ast.Expr { return cloneExprAST(p1.base) }
	m := p1.exp
	// The u-free scale K / beta_1 * prod gamma_k^(-n_k), multiplied into every coefficient.
	scaleFactors := []ast.Expr{ast.NewDiv(sfbpOne(), cloneExprAST(beta))}
	for _, c := range r.konst {
		scaleFactors = append(scaleFactors, cloneExprAST(c))
	}
	for k, p := range r.poles {
		scaleFactors = append(scaleFactors, ast.NewPower(cloneExprAST(pf.gamma[k]), ast.NewInteger(big.NewInt(int64(-p.order)))))
	}
	scale := buildMulFromFactors(scaleFactors)
	var p2 *ttpPower
	var zetaS, negN, dz ast.Expr
	if len(r.powers) == 2 {
		p2 = r.powers[1]
		c0, c1 := p2.lin.p0, p2.lin.p1
		// zeta*s = -c1*L_1/(c0*beta_1 - c1*alpha_1).
		dz = eng.tidy(ast.NewSub(ast.NewMul(cloneExprAST(c0), cloneExprAST(beta)), ast.NewMul(cloneExprAST(c1), cloneExprAST(alpha))))
		if sfbpIsZero(dz) {
			return nil, false
		}
		zetaS = ast.NewDiv(ast.NewMul(eng.tidy(sfbpNegate(cloneExprAST(c1))), s()), cloneExprAST(dz))
		negN = eng.tidy(sfbpNegate(cloneExprAST(p2.exp)))
	}
	var sum ast.Expr
	terms := 0
	// add appends coef*s^mu/mu*special (special may be nil).
	add := func(coef, mu, special ast.Expr) {
		terms++
		t := ast.NewMul(r.tidyI(ast.NewMul(cloneExprAST(scale), cloneExprAST(coef))), ast.NewDiv(ast.NewPower(s(), cloneExprAST(mu)), cloneExprAST(mu)))
		if special != nil {
			t = ast.NewMul(t, special)
		}
		if sum == nil {
			sum = t
		} else {
			sum = ast.NewAdd(sum, t)
		}
	}
	for j, q := range pf.poly {
		if sfbpIsZero(q) {
			continue
		}
		mu := eng.tidy(ast.NewAdd(cloneExprAST(m), ttpRat(int64(j+1), 1)))
		if sfbpIsZero(mu) {
			return nil, false
		}
		var special ast.Expr
		if p2 != nil {
			muPlus := eng.tidy(ast.NewAdd(cloneExprAST(mu), sfbpOne()))
			special = ast.NewCall("Hypergeometric2F1", cloneExprAST(mu), cloneExprAST(negN), muPlus, cloneExprAST(zetaS))
		}
		add(q, mu, special)
	}
	mu := eng.tidy(ast.NewAdd(cloneExprAST(m), sfbpOne()))
	muPlus := eng.tidy(ast.NewAdd(cloneExprAST(mu), sfbpOne()))
	for k, coefs := range pf.coefs {
		y := ast.NewDiv(s(), r.tidyI(pf.sigma[k])) // s/sigma_k
		for l := 1; l <= r.poles[k].order; l++ {
			c, has := coefs[l]
			if !has {
				continue
			}
			lit := ast.NewInteger(big.NewInt(int64(l)))
			var special ast.Expr
			if p2 != nil {
				special = ast.NewCall("AppellF1", cloneExprAST(mu), cloneExprAST(negN), lit, cloneExprAST(muPlus), cloneExprAST(zetaS), cloneExprAST(y))
			} else {
				special = ast.NewCall("Hypergeometric2F1", cloneExprAST(mu), lit, cloneExprAST(muPlus), cloneExprAST(y))
			}
			add(c, mu, special)
		}
	}
	if sum == nil || terms > ttpMaxTerms {
		return nil, false
	}
	if p2 == nil {
		return sum, true
	}
	// W = L_2^n / (beta_1*L_2/(c0*beta_1 - c1*alpha_1))^n, kept as written (file comment, 3).
	normalized := ast.NewDiv(ast.NewMul(cloneExprAST(beta), cloneExprAST(p2.base)), cloneExprAST(dz))
	w := ast.NewDiv(ast.NewPower(cloneExprAST(p2.base), cloneExprAST(p2.exp)), ast.NewPower(normalized, cloneExprAST(p2.exp)))
	return ast.NewMul(w, sum), true
}

// tidyI tidies e and, when its denominator mentions i, multiplies numerator and denominator by the conjugate of
// the denominator (i -> -i), an exact rewrite that leaves a denominator free of i when the product is real.
func (r *ttpImage) tidyI(e ast.Expr) ast.Expr {
	t := r.eng.tidy(e)
	div, ok := t.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv || !astMentionsImaginaryUnit(div.Right) {
		return t
	}
	conj := ttpConjugate(div.Right)
	den := r.eng.tidy(ast.NewMul(cloneExprAST(div.Right), conj))
	if astMentionsImaginaryUnit(den) || sfbpIsZero(den) {
		return t
	}
	num := r.eng.tidy(ast.NewMul(cloneExprAST(div.Left), cloneExprAST(conj)))
	return r.eng.tidy(ast.NewDiv(num, den))
}

// ttpConjugate replaces every imaginary unit (complex literal re + im*i) by its conjugate re - im*i.
func ttpConjugate(e ast.Expr) ast.Expr {
	switch t := e.(type) {
	case *ast.ComplexLiteral:
		out := &ast.ComplexLiteral{Real: t.Real}
		if t.Imag != nil {
			out.Imag = new(big.Float).Neg(t.Imag)
		}
		return out
	case *ast.Symbol:
		if t.Name == "i" {
			return sfbpNegate(ast.NewVar("i"))
		}
		return ast.NewVar(t.Name)
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: ttpConjugate(t.Left), Right: ttpConjugate(t.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: ttpConjugate(t.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for j, a := range t.Args {
			args[j] = ttpConjugate(a)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// hasSymbolicExponent reports a power whose exponent is not a numeric literal. With only rational exponents the image
// is an algebraic function (elementary, elliptic or of higher genus), which belongs to the algebraic and elliptic
// routes, not to this builder.
func (r *ttpImage) hasSymbolicExponent() bool {
	for _, p := range r.powers {
		if _, lit := evalNumericRationalConstant(p.exp); !lit {
			return true
		}
	}
	return false
}

// ttpImageAntiderivativeText is the builder for the special-image route's candidate list: the antiderivative of the
// image in uVar (not certified here).
func ttpImageAntiderivativeText(image ast.Expr, uVar string, params []string) (string, bool) {
	r, ok := ttpReadImage(image, uVar, params)
	if !ok || !r.hasSymbolicExponent() {
		return "", false
	}
	H, ok := r.antiderivative()
	if !ok {
		return "", false
	}
	text := strings.TrimSpace(formatExpr(H))
	return text, text != ""
}
