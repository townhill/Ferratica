package polynomial

// A certificate that h(v) = K * prod_j B_j(v)^(m_j) * prod_l F_l(v)^(e_l) has no elementary antiderivative in v,
// with POLYNOMIAL bases B_j, F_l, non-integer exponents m_j and integer exponents e_l (Ferratica-deui2).
//
// WHY. The tangent-chart certificate (ttpReadImage + nonElementary, integrate_trig_tangent_two_powers_precore.go)
// reads only LINEAR power bases and poles. On RUBI 4.3.2.1 row 1189, (a+i*a*tan(e+f*x))^m/(c+d*tan(e+f*x))^(5/2),
// the nested requests of the odd-parity chain and of derivative-divides substitute v^2 = c + d*tan and integrate
// v-images such as ((a + i*a*(v^2 - c)/d)^m/v^5)/(1 + ((v^2 - c)/d)^2)*(2*v)/d: a quadratic power base and a
// quartic pole factor. The linear reader declines them, so the parallel-Risch obstruction did not fire and its
// Phase 4 ran 40-90 s per image, about six times, before the post-failure special-image route answered in 0.04 s.
//
// THE PROOF. Let C be the algebraic closure of Q(i)(params), k = C(v), D = d/dv, t = prod_j B_j^(m_j), so
// eta = Dt/t = sum_j m_j*DB_j/B_j is in k, and R = h/t = K * prod_l F_l^(e_l) is in k. Suppose
//
//	(a) some m_j is not a rational number, and no m_j is a positive integer;
//	(b) every B_j is squarefree and the B_j are pairwise coprime;
//	(c) K != 0;
//	(d) some F_k with e_k = -1 has a root r that is a simple root of F_k, and a root of no B_j and of no F_l, l != k.
//
// By (b) the residue of eta at a root of B_j is m_j, and eta is regular elsewhere in C. For an integer n != 0 the
// residue n*m_j is not an integer by (a), while every residue of a logarithmic derivative Dw/w, w in k*, is an
// integer; so Dt/t is not a logarithmic derivative of a k-radical. By Bronstein, Symbolic Integration I, Theorem
// 5.9.1 (pp.160-161, (5.15)-(5.16)), p = R*t, whose only coefficient is a_1 = R at t^1, has an elementary integral
// over k(t) only if D(y) + eta*y = R has a solution y in k. By (c) and (d), nu_r(R) = -1 at the place v - r, and
// nu_r(eta) >= 0 since r is no root of a B_j. If nu_r(y) < 0, Lemma 6.1.1 (p.182) gives nu_r(Dy + eta*y) =
// nu_r(y) + min(nu_r(eta), -1) = nu_r(y) - 1 <= -2 (the case nu_r(eta) > -1 of its proof uses only Theorems 4.4.2
// and 4.1.1; eta is weakly normalized anyway, its residues m_j not being positive integers by (a)). If
// nu_r(y) >= 0, then Dy + eta*y is regular at r. Neither has valuation -1, so no y exists: h has no elementary
// antiderivative in v. The theorem needs nothing about where h came from, so it holds in whatever nested request
// meets h.
//
// HOW EACH HYPOTHESIS IS PROVED. (a) and (c) as in the tangent certificate: a rational function of the parameters
// that is nonzero at one rational point is nonzero, and one that takes two values is not constant, hence not
// rational (ttpProof). (b) and (d) by exact Gaussian-rational arithmetic at ONE rational parameter point where every
// leading coefficient is nonzero. By Collins, Quantifier Elimination for Real Closed Fields by Cylindrical
// Algebraic Decomposition, LNCS 33 (1975), Theorem 2 (p.141), deg gcd(A, B) is the least j with psc_j(A, B) != 0;
// psc_j is a determinant in the coefficients, so it specializes when the formal degrees do, and deg gcd(A, B) over
// Q(i)(params) is at most deg gcd(A(pt), B(pt)). Hence gcd(B_j(pt), B_j'(pt)) = 1 proves B_j squarefree, and
// gcd(B_i(pt), B_j(pt)) = 1 proves coprimality. For (d), let W = F_k' * prod_j B_j * prod_(l != k) F_l and
// d = deg F_k. If F_k(pt) keeps a root that is not a root of W(pt), then deg gcd(F_k(pt), W(pt)^d) < d, so
// deg gcd(F_k, W^d) < d over Q(i)(params), and therefore over C (the gcd does not depend on the field). So F_k does
// not divide W^d: some root r of F_k has multiplicity in W^d below its multiplicity mu <= d in F_k, which forces
// W(r) != 0, i.e. (d). The roots kept are computed by dividing F_k(pt) by its gcd with each factor of W(pt) until
// the gcd is 1. A failed proof is no certificate; nothing is inferred from a failed zero test.

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// Cost guards, not mathematics (CLAUDE.md §7): above them the certificate declines (no proof). The correct
// behaviour there is the same proof with no bound.
const (
	pwcMaxDegree  = 16 // degree in the variable of any base
	pwcMaxBases   = 8  // distinct bases in the variable
	pwcMaxPowers  = 4  // bases with a non-integer exponent
	pwcMaxCoefLen = 4096
)

// pwcBase is base^exp with base a polynomial in the variable: a power (exp not an integer) or an integer factor.
type pwcBase struct {
	key    string
	base   ast.Expr
	exp    ast.Expr   // the exponent (powers)
	order  int        // the integer exponent (integer factors)
	coeffs []ast.Expr // ascending coefficients in the variable, free of it
}

// pwcImage is the reading h = konst * prod powers * prod factors of the file comment.
type pwcImage struct {
	powers  []*pwcBase
	factors []*pwcBase
	konst   []ast.Expr
	names   []string
}

// powerImageCertifiedNonElementary reports a PROOF (file comment) that image has no elementary antiderivative in
// variable. false decides nothing.
func powerImageCertifiedNonElementary(image ast.Expr, variable string, params []string) (certified bool) {
	defer func() {
		if recover() != nil {
			certified = false
		}
	}()
	if image == nil || variable == "" {
		return false
	}
	r, ok := pwcRead(image, variable, params)
	if !ok {
		return false
	}
	// Hypothesis (d), a simple pole of the cofactor, or a polynomial cofactor whose Risch DE is decided by a rank
	// computation (power_image_polynomial_cofactor_certificate.go, Ferratica-fywtx).
	return r.proved() || r.provedPolynomialCofactor()
}

// pwcRead reads image as konst * prod B_j^(m_j) * prod F_l^(e_l). ok=false is "not this shape".
func pwcRead(image ast.Expr, variable string, params []string) (*pwcImage, bool) {
	used := map[string]bool{}
	collectFreeSymbols(image, used)
	names := append([]string(nil), params...)
	for name := range used {
		if name != variable && !itsIsParam(name, names) {
			names = append(names, name)
		}
	}
	eng := &sfbpEngine{variable: variable, params: names, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	r := &pwcImage{}
	powers := map[string]*pwcBase{}
	factors := map[string]*pwcBase{}
	var powerOrder, factorOrder []string
	for _, f := range spFlatten(sfbpNormalForm(cloneExprAST(image), variable), false, nil) {
		E := f.exponent()
		if containsVariable(E, variable) {
			return nil, false
		}
		if !containsVariable(f.base, variable) {
			r.konst = append(r.konst, spProduct([]spFactor{f}))
			continue
		}
		key := sfbpKey(f.base)
		if k, isInt := sfbpSmallInteger(E); isInt {
			if b, has := factors[key]; has {
				b.order += int(k)
			} else {
				factors[key] = &pwcBase{key: key, base: cloneExprAST(f.base), order: int(k)}
				factorOrder = append(factorOrder, key)
			}
			continue
		}
		if lit, isLit := evalNumericRationalConstant(E); isLit && lit.IsInt() {
			return nil, false // an integer power beyond sfbpSmallInteger's range: a cost decline
		}
		// B^m * B^n = B^(m+n) for principal powers (one logarithm).
		if b, has := powers[key]; has {
			b.exp = eng.tidy(ast.NewAdd(b.exp, cloneExprAST(E)))
		} else {
			powers[key] = &pwcBase{key: key, base: cloneExprAST(f.base), exp: cloneExprAST(E)}
			powerOrder = append(powerOrder, key)
		}
	}
	for _, key := range powerOrder {
		p := powers[key]
		if _, isInt := sfbpSmallInteger(p.exp); isInt {
			return nil, false // exponents that cancelled to an integer: a rational integrand
		}
		r.powers = append(r.powers, p)
	}
	for _, key := range factorOrder {
		if f := factors[key]; f.order != 0 {
			r.factors = append(r.factors, f)
		}
	}
	if len(r.powers) == 0 || len(r.powers) > pwcMaxPowers || len(r.powers)+len(r.factors) > pwcMaxBases {
		return nil, false
	}
	for _, b := range append(append([]*pwcBase(nil), r.powers...), r.factors...) {
		c, ok := ttpCoefficients(b.base, variable, eng)
		if !ok || len(c) < 2 || len(c)-1 > pwcMaxDegree {
			return nil, false
		}
		for _, x := range c {
			if len(sfbpKey(x)) > pwcMaxCoefLen {
				return nil, false
			}
		}
		b.coeffs = c
	}
	r.names = pwcProofNames(r, variable)
	return r, true
}

// pwcProofNames lists the free symbols of the reading other than the variable and i, sorted.
func pwcProofNames(r *pwcImage, variable string) []string {
	used := map[string]bool{}
	for _, b := range append(append([]*pwcBase(nil), r.powers...), r.factors...) {
		for _, c := range b.coeffs {
			collectFreeSymbols(c, used)
		}
		if b.exp != nil {
			collectFreeSymbols(b.exp, used)
		}
	}
	for _, c := range r.konst {
		collectFreeSymbols(c, used)
	}
	var names []string
	for name := range used {
		if name != variable && name != "i" {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names
}

// proved checks hypotheses (a)-(d) of the file comment.
func (r *pwcImage) proved() bool {
	pr := &ttpProof{names: r.names}
	irrational := false
	for _, p := range r.powers {
		if !pr.notPositiveInteger(p.exp) {
			return false
		}
		if !irrational && pr.irrational(p.exp) {
			irrational = true
		}
	}
	if !irrational || !pr.konstNonzero(r.konst) {
		return false
	}
	hasSimplePole := false
	for _, f := range r.factors {
		if f.order == -1 {
			hasSimplePole = true
		}
	}
	if !hasSimplePole {
		return false
	}
	for index := 0; index < ttpEnvPoints; index++ {
		if r.provedAt(ttpEnv(r.names, index)) {
			return true
		}
	}
	return false
}

// provedAt checks (b) and (d) at one parameter point.
func (r *pwcImage) provedAt(env map[string]gaussRat) bool {
	eval := func(b *pwcBase) (gpoly, bool) {
		p := make(gpoly, len(b.coeffs))
		for j, c := range b.coeffs {
			v, ok := ttpEvalGauss(c, env)
			if !ok {
				return nil, false
			}
			p[j] = v
		}
		// The formal degree must survive the specialization (Collins, Theorem 2).
		if gaussRatIsZero(p[len(p)-1]) {
			return nil, false
		}
		return p, true
	}
	powers := make([]gpoly, len(r.powers))
	for j, b := range r.powers {
		p, ok := eval(b)
		if !ok {
			return false
		}
		powers[j] = p
	}
	factors := make([]gpoly, len(r.factors))
	for l, b := range r.factors {
		p, ok := eval(b)
		if !ok {
			return false
		}
		factors[l] = p
	}
	// (b): squarefree and pairwise coprime powers.
	for j, p := range powers {
		if gpolyDegree(gpolyGCD(p, gpolyDerivative(p))) != 0 {
			return false
		}
		for _, q := range powers[j+1:] {
			if gpolyDegree(gpolyGCD(p, q)) != 0 {
				return false
			}
		}
	}
	// (d): a simple pole factor keeping a root off every other base and off its own derivative.
	for k, f := range r.factors {
		if f.order != -1 {
			continue
		}
		kept := factors[k]
		avoid := append([]gpoly{gpolyDerivative(factors[k])}, powers...)
		for l, q := range factors {
			if l != k {
				avoid = append(avoid, q)
			}
		}
		for _, w := range avoid {
			kept = gpolyRemoveCommonRoots(kept, w)
		}
		if gpolyDegree(kept) >= 1 {
			return true
		}
	}
	return false
}

// gpoly is a univariate polynomial over Q(i), ascending coefficients.
type gpoly []gaussRat

func gaussRatZeroValue() gaussRat { return gaussRat{new(big.Rat), new(big.Rat)} }

// gpolyTrim drops exact zero leading coefficients.
func gpolyTrim(p gpoly) gpoly {
	n := len(p)
	for n > 0 && gaussRatIsZero(p[n-1]) {
		n--
	}
	return p[:n]
}

// gpolyDegree is the degree; the zero polynomial has degree -1.
func gpolyDegree(p gpoly) int { return len(gpolyTrim(p)) - 1 }

func gpolyDerivative(p gpoly) gpoly {
	if len(p) <= 1 {
		return gpoly{}
	}
	out := make(gpoly, len(p)-1)
	for j := 1; j < len(p); j++ {
		out[j-1] = gaussRatMul(p[j], gaussRat{new(big.Rat).SetInt64(int64(j)), new(big.Rat)})
	}
	return gpolyTrim(out)
}

// gpolyDivMod divides a by b (b nonzero): a = q*b + rem with deg rem < deg b.
func gpolyDivMod(a, b gpoly) (q, rem gpoly, ok bool) {
	a, b = gpolyTrim(a), gpolyTrim(b)
	if len(b) == 0 {
		return nil, nil, false
	}
	rem = append(gpoly(nil), a...)
	if len(a) < len(b) {
		return gpoly{}, rem, true
	}
	q = make(gpoly, len(a)-len(b)+1)
	for j := range q {
		q[j] = gaussRatZeroValue()
	}
	lead := b[len(b)-1]
	for deg := len(rem) - 1; deg >= len(b)-1; deg-- {
		c, okD := gaussRatDiv(rem[deg], lead)
		if !okD {
			return nil, nil, false
		}
		q[deg-len(b)+1] = c
		if gaussRatIsZero(c) {
			continue
		}
		for j := range b {
			idx := deg - len(b) + 1 + j
			rem[idx] = gaussRatSub(rem[idx], gaussRatMul(c, b[j]))
		}
	}
	return gpolyTrim(q), gpolyTrim(rem[:len(b)-1]), true
}

// gpolyGCD is the monic gcd by Euclid's algorithm (the gcd of two zero polynomials is zero).
func gpolyGCD(a, b gpoly) gpoly {
	a, b = gpolyTrim(a), gpolyTrim(b)
	for len(b) > 0 {
		_, rem, ok := gpolyDivMod(a, b)
		if !ok {
			return gpoly{}
		}
		a, b = b, rem
	}
	if len(a) == 0 {
		return a
	}
	lead := a[len(a)-1]
	out := make(gpoly, len(a))
	for j := range a {
		out[j], _ = gaussRatDiv(a[j], lead)
	}
	return out
}

// gpolyRemoveCommonRoots divides p by its gcd with w until they are coprime: the roots of p that are not roots of
// w, with their multiplicities in p.
func gpolyRemoveCommonRoots(p, w gpoly) gpoly {
	p = gpolyTrim(p)
	if len(gpolyTrim(w)) == 0 {
		return gpoly{} // every number is a root of the zero polynomial: keep nothing
	}
	for gpolyDegree(p) >= 1 {
		g := gpolyGCD(p, w)
		if gpolyDegree(g) < 1 {
			break
		}
		q, rem, ok := gpolyDivMod(p, g)
		if !ok || len(rem) != 0 {
			return gpoly{} // cannot happen for a true gcd; no proof
		}
		p = q
	}
	return p
}
