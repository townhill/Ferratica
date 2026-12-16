package polynomial

import (
	"fmt"
	"math/big"
)

// Tower-wide gcd for L[mainVar], where L is a nested algebraic extension of Q.
//
// WHY THIS EXISTS. factorOverTower used to recover factors by looping over the tower levels and
// taking a gcd modulo ONE level's minimal polynomial at a time. That is not a gcd in L: reducing
// modulo a single level treats the OTHER levels' generators as transcendental, so the result can
// never see an element that mixes generators. Concretely, in
// L = BuildSplitField((z^4-(4/27)z^2-1/8748)*(z^2-3)) the element i lies in L — the field's own
// arithmetic gives (r0*r2)^2 = -1/8748 exactly for two roots r0, r2 of the quartic, and
// sqrt(3) is in L — yet z^2+1 came back "irreducible", with no error to warn the caller
// (Ferratica-k6eu).
//
// Pseudo-division is used rather than monic division so that no coefficient ever has to be
// inverted in L: the pseudo-remainder needs only multiplication and subtraction, both of which
// are exact under reduceModTower. The gcd is therefore correct up to a nonzero constant factor
// of L, which is all a factor-recovery step requires.

// PolyGCDOverTower returns a gcd of a and b in L[mainVar], where L is the nested extension ext.
// The result is defined up to a nonzero constant of L. A nil or empty tower falls back to the
// ordinary rational gcd.
func PolyGCDOverTower(a, b *PolyOverField, ext *NestedAlgebraicExtension, mainVar string) (*PolyOverField, error) {
	if ext == nil || len(ext.Levels) == 0 {
		return PolyGCD(a, b)
	}
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a == nil || b == nil {
		return nil, fmt.Errorf("PolyGCDOverTower: nil input")
	}
	a = ReduceCoeffsModTower(a, ext)
	b = ReduceCoeffsModTower(b, ext)

	if IsZeroOverTower(a, ext) {
		return b, nil
	}
	if IsZeroOverTower(b, ext) {
		return a, nil
	}
	if a.Degree() < b.Degree() {
		a, b = b, a
	}

	// A gcd is defined up to a unit of L, and a nonzero RATIONAL constant is one, so every operand is
	// kept free of its rational content. Without it each pseudo-remainder multiplies by the leading
	// coefficient of the last and the coordinates grow with every step: for the degree-8 residue
	// norm of int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) the recovered linear factors came back with
	// 7,300-bit coordinates, 5,400 bits of which were a common rational factor, and everything done
	// with them (the tower arithmetic here, then a field inversion per root) paid for the bloat.
	a = removeRationalContentOverTower(a)
	b = removeRationalContentOverTower(b)

	// Each step strictly lowers deg(b), so the loop is bounded by the initial degree.
	for step := 0; !IsZeroOverTower(b, ext); step++ {
		if step > a.Degree()+b.Degree()+4 {
			return nil, fmt.Errorf("PolyGCDOverTower: remainder sequence failed to terminate")
		}
		r, err := pseudoRemainderOverTower(a, b, ext, mainVar)
		if err != nil {
			return nil, err
		}
		a, b = b, removeRationalContentOverTower(r)
	}
	return a, nil
}

// removeRationalContentOverTower divides p by the rational content of its coefficients: the gcd of
// the absolute values of every rational number appearing in any coefficient polynomial, as a
// rational (gcd of numerators over lcm of denominators). The result is p times a nonzero rational
// constant, so it has the same roots and the same gcds with anything over L. p is returned
// unchanged when it is zero, when a coefficient has a denominator that is not a rational constant
// (the caller works with polynomial coefficients in practice) or when the content is already 1.
func removeRationalContentOverTower(p *PolyOverField) *PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}
	var content *big.Rat
	ok := true
	visit := func(rf *RationalFunc) {
		if rf == nil || rf.IsZero() {
			return
		}
		den := new(big.Rat).SetInt64(1)
		if rf.Den != nil && !rf.Den.IsOne() {
			c, isConst := polyMVRationalConstant(rf.Den)
			if !isConst {
				ok = false
				return
			}
			den = c
		}
		forEachRationalCoefficient(rf.Num, func(c *big.Rat) {
			q := new(big.Rat).Quo(new(big.Rat).Abs(c), den)
			if content == nil {
				content = q
			} else {
				content = ratGCD(content, q)
			}
		})
	}
	visit(p.Const)
	for t := p.Head; t != nil; t = t.Next {
		visit(t.Coeff)
	}
	if !ok || content == nil || content.Sign() == 0 || content.Cmp(big.NewRat(1, 1)) == 0 {
		return p
	}
	scale := NewPolyConst(new(big.Rat).Inv(content))
	scaleRF := func(rf *RationalFunc) *RationalFunc {
		if rf == nil || rf.IsZero() {
			return rf
		}
		return NewRationalFunc(rf.Num.Mul(scale), rf.Den)
	}
	res := &PolyOverField{Var: p.Var, Const: scaleRF(p.Const)}
	if res.Const == nil {
		res.Const = NewRationalZero()
	}
	var tail *TermOverField
	for t := p.Head; t != nil; t = t.Next {
		term := &TermOverField{Coeff: scaleRF(t.Coeff), Exp: t.Exp}
		if tail == nil {
			res.Head = term
		} else {
			tail.Next = term
		}
		tail = term
	}
	return res
}

// forEachRationalCoefficient calls visit on every rational number that is the coefficient of a
// monomial of p (the constant of a constant polynomial included).
func forEachRationalCoefficient(p *PolyMV, visit func(*big.Rat)) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Const != nil && p.Const.Sign() != 0 {
		visit(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		forEachRationalCoefficient(t.Coeff, visit)
	}
}

// polyMVRationalConstant reads p as a rational number, ok = false when it is not constant.
func polyMVRationalConstant(p *PolyMV) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return new(big.Rat), true
	}
	if p.Var != "" || p.Head != nil || p.Const == nil {
		return nil, false
	}
	return new(big.Rat).Set(p.Const), true
}

// pseudoRemainderOverTower computes prem(a, b) in L[mainVar]: it repeatedly scales the running
// remainder by the leading coefficient of b so that the leading term can be cancelled without
// dividing in L, reducing modulo the tower after every step.
func pseudoRemainderOverTower(
	a, b *PolyOverField,
	ext *NestedAlgebraicExtension,
	mainVar string,
) (*PolyOverField, error) {
	lb := b.LeadingCoeff()
	if lb == nil || lb.IsZero() {
		return nil, fmt.Errorf("pseudoRemainderOverTower: divisor has zero leading coefficient")
	}
	lbPoly := NewPolyOverFieldConst(lb)
	r := ReduceCoeffsModTower(a, ext)
	db := b.Degree()
	// Every pass lowers deg r by at least one (a pass that does not is an error below), and the
	// loop stops once deg r < deg b, so at most deg(a) − deg(b) + 1 passes run. The bound is on
	// the INITIAL degree. It used to be dr+db+4 with dr the current, shrinking degree, which fires
	// at pass k once 2k > deg(a) + deg(b) + 4: every legitimate prem(a, b) with
	// deg a > 3·deg b + 4 failed. That broke the shifted factorization of x^2+x+1 over
	// Q(β1, ω), whose norm factors have degree 12, while x^3 − 1 (12 ≤ 3·3 + 4) went through.
	maxPasses := r.Degree() - db + 1

	for guard := 0; ; guard++ {
		if IsZeroOverTower(r, ext) {
			return NewPolyOverFieldZero(), nil
		}
		dr := r.Degree()
		if dr < db {
			return r, nil
		}
		if guard > maxPasses {
			return nil, fmt.Errorf("pseudoRemainderOverTower: reduction failed to lower the degree")
		}
		lr := r.LeadingCoeff()
		// r <- lb*r - lr*x^(dr-db)*b, which cancels the leading term exactly.
		scaled := r.Mul(lbPoly)
		shift := NewPolyOverFieldMonomial(mainVar, lr, dr-db)
		sub := b.Mul(shift)
		next := ReduceCoeffsModTower(scaled.Sub(sub), ext)
		if next.Degree() >= dr && !IsZeroOverTower(next, ext) {
			// The leading term did not cancel, which means the coefficient arithmetic did not
			// reduce to a canonical form. Decline rather than loop.
			return nil, fmt.Errorf("pseudoRemainderOverTower: leading term did not cancel at degree %d", dr)
		}
		r = next
	}
}

// ReduceCoeffsModTower reduces every coefficient of p modulo all the tower's minimal
// polynomials, so that coefficients are canonical elements of L.
func ReduceCoeffsModTower(p *PolyOverField, ext *NestedAlgebraicExtension) *PolyOverField {
	if p == nil || ext == nil || len(ext.Levels) == 0 {
		return p
	}
	res := &PolyOverField{Var: p.Var, Const: NewRationalZero()}
	if p.Const != nil && !p.Const.IsZero() {
		res.Const = reduceRationalFuncModTower(p.Const, ext)
	}
	for t := p.Head; t != nil; t = t.Next {
		c := t.Coeff
		if c == nil || c.IsZero() {
			continue
		}
		red := reduceRationalFuncModTower(c, ext)
		if red == nil || red.IsZero() {
			continue
		}
		res = res.Add(NewPolyOverFieldMonomial(p.Var, red, t.Exp))
	}
	return res
}

// reduceRationalFuncModTower reduces a coefficient modulo the tower. Numerator and denominator
// are reduced separately; a denominator that involves tower variables is left alone (the caller
// works with polynomial coefficients in practice, and declining to touch such a coefficient is
// safe — it only makes the zero test more conservative).
func reduceRationalFuncModTower(rf *RationalFunc, ext *NestedAlgebraicExtension) *RationalFunc {
	if rf == nil || rf.IsZero() {
		return NewRationalZero()
	}
	num := reduceModTower(rf.Num, ext)
	if num == nil {
		return rf
	}
	den := rf.Den
	if den != nil && !den.IsOne() {
		if reducedDen := reduceModTower(den, ext); reducedDen != nil {
			den = reducedDen
		}
	}
	if den == nil || den.IsZero() {
		return rf
	}
	return NewRationalFunc(num, den)
}

// IsZeroOverTower reports whether p is the zero polynomial of L[mainVar], i.e. whether every
// coefficient reduces to zero modulo the tower. A structural IsZero() is not sufficient: a
// coefficient can be a nonzero expression in the tower variables that vanishes only after
// reduction.
func IsZeroOverTower(p *PolyOverField, ext *NestedAlgebraicExtension) bool {
	if p == nil {
		return true
	}
	red := ReduceCoeffsModTower(p, ext)
	if red == nil {
		return true
	}
	if red.Const != nil && !red.Const.IsZero() {
		return false
	}
	for t := red.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			return false
		}
	}
	return true
}

// ComposePolyOverField returns f(arg): the polynomial f with its main variable replaced by the
// polynomial arg, evaluated by Horner in PolyOverField arithmetic. Both must share mainVar.
func ComposePolyOverField(f, arg *PolyOverField, mainVar string) *PolyOverField {
	if f == nil {
		return NewPolyOverFieldZero()
	}
	deg := f.Degree()
	coeffs := make([]*RationalFunc, deg+1)
	for i := range coeffs {
		coeffs[i] = NewRationalZero()
	}
	if f.Const != nil {
		coeffs[0] = f.Const
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp <= deg && t.Coeff != nil {
			coeffs[t.Exp] = t.Coeff
		}
	}
	acc := NewPolyOverFieldZero()
	for d := deg; d >= 0; d-- {
		if d < deg {
			acc = acc.Mul(arg)
		}
		if coeffs[d] != nil && !coeffs[d].IsZero() {
			acc = acc.Add(NewPolyOverFieldConst(coeffs[d]))
		}
	}
	return acc
}

// towerShiftArgument builds mainVar - s*theta (or mainVar + s*theta when sign is +1), where
// theta = sum_i coeffs[i]*(level variable i). Trager's factorization needs the NORM to be
// squarefree; when it is not, the standard remedy is to factor f(x - s*theta) for successive
// small s and undo the shift afterwards.
//
// coeffs is normally the certified primitive vector from primitiveShiftCoeffs, resolved ONCE per
// factorization so that a shift and its undo can never use different thetas. A nil coeffs means
// the plain sum of the generators (all coefficients 1), which is what this function used before.
//
// The plain sum is NOT a primitive element of every tower, and no shift can repair that: the
// norm of f(x - s*theta) for f in Q[x] repeats each factor once per pair of embeddings that agree
// on theta, for every s. primitiveShiftCoeffs explains why and chooses the coefficients instead.
func towerShiftArgument(ext *NestedAlgebraicExtension, mainVar string, s int, sign int, coeffs []*big.Int) *PolyOverField {
	arg := NewPolyOverFieldVar(mainVar)
	if s == 0 || ext == nil || len(ext.Levels) == 0 {
		return arg
	}
	theta := towerLinearForm(ext, coeffs)
	scale := bigRatFromInt(sign * s)
	shift := NewRationalFunc(theta.Mul(NewPolyConst(scale)), NewPolyConst(bigRatFromInt(1)))
	return arg.Add(NewPolyOverFieldConst(shift))
}

// towerLinearForm returns sum_i coeffs[i]*(level variable i) as a polynomial in the tower
// variables. A nil coeffs, or a coefficient that is nil or exactly 1, contributes the bare
// generator, so the all-ones vector reproduces the plain sum term for term.
func towerLinearForm(ext *NestedAlgebraicExtension, coeffs []*big.Int) *PolyMV {
	theta := NewPolyConst(bigRatFromInt(0))
	for i, lv := range ext.Levels {
		term := NewPolyVar(lv.Var)
		if i < len(coeffs) && coeffs[i] != nil && coeffs[i].Cmp(big.NewInt(1)) != 0 {
			term = term.Mul(NewPolyConst(new(big.Rat).SetInt(coeffs[i])))
		}
		theta = theta.Add(term)
	}
	return theta
}

// towerPrimitiveShiftMaxK bounds the search in primitiveShiftCoeffs to k = 1..towerPrimitiveShiftMaxK.
//
// CLAUDE.md section 7 OVERRIDE, documented at the point of deviation. The mathematically
// guaranteed search bound comes from Lang V Thm 4.6's count of bad k: each ordered pair of
// distinct embeddings rules out at most n-1 values of k (a nonzero polynomial of degree <= n-1 in
// k), so some k <= (n-1)*N*(N-1)/2 + 1 is always good, N = [E:Q]. For the towers this code meets
// (N <= 96, see shiftedNormDegreeCeiling) that bound is in the thousands, and every candidate
// costs a full degree-N tower norm, so the search is capped far below it. In practice the bad k
// are few: the first good k is at most 2 for every tower in tower_primitive_shift_test.go.
//
// What is incomplete: a tower whose first good k exceeds the cap gets no certified theta, and the
// caller falls back to the plain sum, i.e. the behaviour before this search existed. The shift
// loop's degree-total check keeps that outcome sound (it can only decline to split). The correct
// version is the uncapped search, bounded by the work budget alone.
const towerPrimitiveShiftMaxK = 24

// towerPrimitiveChoice is the cached outcome of one primitive-element search, valid for exactly
// the tower it was computed on.
type towerPrimitiveChoice struct {
	levels int                      // len(ext.Levels) when computed
	last   *AlgebraicExtensionLevel // identity of the top level, so a rebuilt tower of equal height misses
	k      int                      // certified k (c_i = k^(i-1)); 0 means "searched to the cap, none certified"
}

// primitiveShiftCoeffs returns integer coefficients c_1..c_n for a theta = sum c_i*(level variable i)
// that is CERTIFIED to be a primitive element of the tower E = Q(a_1,...,a_n), together with the
// k that produced them (c_i = k^(i-1)). When no k <= towerPrimitiveShiftMaxK is certified within
// the work budget it returns the plain sum (all c_i = 1) with k = 0.
//
// WHY THE PLAIN SUM IS NOT ENOUGH. Trager's shifted-norm factorization needs N(f(x - s*theta))
// squarefree for some s. For f in Q[x] that norm is prod_sigma f(x - s*sigma(theta)) over the
// embeddings sigma of E, so if sigma(theta) = tau(theta) for some sigma != tau every factor of f
// appears at least twice, for EVERY s. Scaling theta by s cannot change this
// (s*sigma(theta) = s*tau(theta) iff sigma(theta) = tau(theta)), so no shift repairs a
// non-primitive theta. The old doc comment claimed the plain sum is primitive "in all but
// finitely many cases" and that the squarefree test covers the rest; the tower
// a^3 = m, b^2 + a*b + a^2 = 0 (E = Q(zeta_3, cbrt(m))) refutes it: b = w*a or w^2*a gives
// a + b = -w^2*a or -w*a, so (a+b)^3 = -m and the 6 embeddings take only 3 values.
//
// THE MATHEMATICS. Lang, Algebra (GTM 211), V Thm 4.6, the primitive element theorem, proof on
// printed pp.243-244: for E = k(a_1,...,a_n), xi = a_1 + c_2*a_2 + ... + c_n*a_n is primitive iff
// the N = [E:k] values sigma(xi) over the distinct embeddings are pairwise distinct. For each pair
// sigma != tau, sigma(xi) - tau(xi) is a nonzero linear form in the c's; with c = (1, k, ..., k^(n-1))
// it is a nonzero polynomial in k of degree <= n-1, so all but finitely many k work. k = 1 is the
// plain sum, so every tower on which the sum already works keeps exactly today's theta.
//
// THE CERTIFICATE. xi is primitive iff its characteristic polynomial chi(T) = N_{E/Q}(T - xi),
// of degree N, is squarefree: the roots of chi are the sigma(xi) with multiplicity, and by Lang VI
// Prop 5.6 (printed p.288) chi = Irr(xi)^[E:Q(xi)]. chi is computed as the tower norm of the linear
// polynomial T - xi, billed to the tower's work budget like every other norm, and tested with
// isSquarefreeOverQ. The test also reads correctly when a level's minimal polynomial is reducible
// (E a product of fields): chi is the characteristic polynomial of multiplication by xi on E, and
// squarefree of degree N = dim E forces Q[xi] = E. One level needs no test: chi is then the
// level's own minimal polynomial, and every scaling c_1*a generates the same algebra.
//
// The result is cached on the extension, keyed by the tower's height and top level, because
// buildSplitFieldInto grows one extension level by level. Only DECISIVE outcomes are cached: a
// search cut short by the work budget or by a norm failure says nothing about the tower.
func (ne *NestedAlgebraicExtension) primitiveShiftCoeffs() ([]*big.Int, int) {
	n := len(ne.Levels)
	ne.primitiveMu.Lock()
	defer ne.primitiveMu.Unlock()
	if c := ne.primitive; c != nil && c.levels == n && (n == 0 || c.last == ne.Levels[n-1]) {
		return towerPrimitiveCoeffsForK(n, c.k), c.k
	}
	k, decisive := ne.searchPrimitiveShiftK()
	if decisive {
		choice := &towerPrimitiveChoice{levels: n, k: k}
		if n > 0 {
			choice.last = ne.Levels[n-1]
		}
		ne.primitive = choice
	}
	return towerPrimitiveCoeffsForK(n, k), k
}

// towerPrimitiveCoeffsForK is c = (1, k, k^2, ..., k^(n-1)); k <= 0 (no certified k) gives the
// plain sum, the same vector as k = 1.
func towerPrimitiveCoeffsForK(n, k int) []*big.Int {
	if k < 1 {
		k = 1
	}
	out := make([]*big.Int, n)
	pow := big.NewInt(1)
	bk := big.NewInt(int64(k))
	for i := range out {
		out[i] = new(big.Int).Set(pow)
		pow.Mul(pow, bk)
	}
	return out
}

// towerCharPoly returns chi(T) = N_{E/Q}(T - xi) for xi = sum_i coeffs[i]*(level variable i),
// as a polynomial in tvar, by the tower norm of the linear polynomial T - xi. tvar must not be
// the name of any level variable.
func (ne *NestedAlgebraicExtension) towerCharPoly(coeffs []*big.Int, tvar string) (*PolyOverField, error) {
	xi := towerLinearForm(ne, coeffs)
	lin := NewPolyOverFieldVar(tvar).Add(NewPolyOverFieldConst(
		NewRationalFunc(xi.Mul(NewPolyConst(bigRatFromInt(-1))), NewPolyConst(bigRatFromInt(1)))))
	return computeTowerNormWithBudget(lin, ne, tvar)
}

// towerCharPolyVar is a variable name for towerCharPoly that no level uses.
func (ne *NestedAlgebraicExtension) towerCharPolyVar() string {
	tvar := "primT"
	for again := true; again; {
		again = false
		for _, lv := range ne.Levels {
			if lv.Var == tvar {
				tvar += "_"
				again = true
			}
		}
	}
	return tvar
}

// isCertifiedPrimitive reports whether xi = sum_i coeffs[i]*(level variable i) is certified to
// generate the whole tower: chi has full degree [E:Q] and is squarefree. The returned chi is nil
// only when the norm failed, in which case nothing is certified.
func (ne *NestedAlgebraicExtension) isCertifiedPrimitive(coeffs []*big.Int) (bool, *PolyOverField, error) {
	chi, err := ne.towerCharPoly(coeffs, ne.towerCharPolyVar())
	if err != nil || chi == nil {
		return false, nil, err
	}
	return chi.Degree() == ne.TotalDegree() && isSquarefreeOverQ(chi), chi, nil
}

// searchPrimitiveShiftK is the search behind primitiveShiftCoeffs. It returns the first certified
// k, or (0, true) when every k up to the cap was tested and none certified, or (0, false) when it
// was interrupted (work budget spent, or a norm that failed to compute) and so proves nothing.
// The caller holds primitiveMu.
func (ne *NestedAlgebraicExtension) searchPrimitiveShiftK() (int, bool) {
	n := len(ne.Levels)
	if n <= 1 {
		return 1, true
	}
	for k := 1; k <= towerPrimitiveShiftMaxK; k++ {
		if ne.workExhausted() {
			return 0, false
		}
		ok, chi, err := ne.isCertifiedPrimitive(towerPrimitiveCoeffsForK(n, k))
		if err != nil || chi == nil {
			return 0, false
		}
		exhausted := ne.chargeWork(polyOverFieldCoefficientBits(chi, 0))
		if ok {
			return k, true
		}
		if exhausted {
			return 0, false
		}
	}
	return 0, true
}
