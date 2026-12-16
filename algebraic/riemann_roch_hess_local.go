// riemann_roch_hess_local.go
//
// Exact local machinery for hessRiemannRochBasis (riemann_roch_hess.go): dense polynomial
// arithmetic over Q, the local rings Q[z]/(q^M)[W]/(Phi) at an unramified place, and the two
// kinds of place whose valuations this file can express EXACTLY.
//
// Source: Hess, Computing Riemann-Roch Spaces in Algebraic Function Fields, JSC 33 (2002),
// Prop 5.3 (p.431): the local conditions v_P(a) >= -D_P that cut (D^S)^{-1} and (D_S)^{-1} out of
// the maximal orders. Everything here only computes those conditions; the global assembly
// (lattices, reduction) is in riemann_roch_hess.go.
//
// Two place shapes are supported, and every other shape is a DECLINE, never a guess
// (CLAUDE.md §4: declining is not a proof):
//
//   - hessUPlace -- an UNRAMIFIED place (e = 1) of any residue degree, attached to a simple
//     irreducible factor phi of the model polynomial modulo the prime q. The completion of the
//     function field at that place is Q((q))[W]/(Phi) with Phi the Hensel lift of phi (Modern
//     Computer Algebra §15.4 / Zassenhaus; GCD2.2 not needed): an unramified extension, so
//     v_P(u) is the least q-adic valuation of the coordinates of u in the power basis 1, W, ...
//     The same code serves a finite prime q | k[x] and, after the reciprocal change of variable
//     t = 1/x, the places over x = infinity (rescaled Y = t^p W).
//
//   - hessTPlace -- the TOTALLY RAMIFIED place of a simple radical Y^n = g(z) at a prime q with
//     gcd(n, v_q(g)) = 1. Then v_P(Y) = v, e = n, the valuations n*v_q(h_k) + k*v of the terms of
//     u = sum h_k Y^k are pairwise distinct modulo n, and so v_P(u) is their MINIMUM. That is the
//     Eisenstein case; it is exact and needs no series.
//
// Not supported (decline): a place whose structure needs a further Newton-Puiseux iteration or
// an irreducible factor of multiplicity > 1 that is not the Eisenstein case above.
package algebraic

import (
	"fmt"
	"math/big"
)

// ---------------------------------------------------------------------------------------
// Dense polynomials over Q in one variable z. Index = exponent. The helpers never mutate their
// inputs; a result is always a fresh trimmed slice (nil for zero).
// ---------------------------------------------------------------------------------------

type hzPoly []*big.Rat

var hzRatZero = new(big.Rat)

func hzCoef(a hzPoly, i int) *big.Rat {
	if i < 0 || i >= len(a) || a[i] == nil {
		return hzRatZero
	}
	return a[i]
}

// hzTrim returns a copy of a without trailing zero coefficients (nil for zero).
func hzTrim(a hzPoly) hzPoly {
	n := len(a)
	for n > 0 && (a[n-1] == nil || a[n-1].Sign() == 0) {
		n--
	}
	if n == 0 {
		return nil
	}
	out := make(hzPoly, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Set(hzCoef(a, i))
	}
	return out
}

func hzInt(c int64) hzPoly {
	if c == 0 {
		return nil
	}
	return hzPoly{big.NewRat(c, 1)}
}

func hzConst(c *big.Rat) hzPoly {
	if c == nil || c.Sign() == 0 {
		return nil
	}
	return hzPoly{new(big.Rat).Set(c)}
}

// hzVar is the polynomial z.
func hzVar() hzPoly { return hzPoly{new(big.Rat), big.NewRat(1, 1)} }

func hzDeg(a hzPoly) int { return len(hzTrim(a)) - 1 }

func hzIsZero(a hzPoly) bool { return len(hzTrim(a)) == 0 }

func hzLead(a hzPoly) *big.Rat {
	t := hzTrim(a)
	if len(t) == 0 {
		return new(big.Rat)
	}
	return t[len(t)-1]
}

func hzEq(a, b hzPoly) bool {
	ta, tb := hzTrim(a), hzTrim(b)
	if len(ta) != len(tb) {
		return false
	}
	for i := range ta {
		if ta[i].Cmp(tb[i]) != 0 {
			return false
		}
	}
	return true
}

func hzAdd(a, b hzPoly) hzPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(hzPoly, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Add(hzCoef(a, i), hzCoef(b, i))
	}
	return hzTrim(out)
}

func hzSub(a, b hzPoly) hzPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(hzPoly, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Sub(hzCoef(a, i), hzCoef(b, i))
	}
	return hzTrim(out)
}

func hzNeg(a hzPoly) hzPoly {
	out := make(hzPoly, len(a))
	for i := range a {
		out[i] = new(big.Rat).Neg(hzCoef(a, i))
	}
	return hzTrim(out)
}

func hzScale(a hzPoly, c *big.Rat) hzPoly {
	if c == nil || c.Sign() == 0 {
		return nil
	}
	out := make(hzPoly, len(a))
	for i := range a {
		out[i] = new(big.Rat).Mul(hzCoef(a, i), c)
	}
	return hzTrim(out)
}

func hzMul(a, b hzPoly) hzPoly {
	ta, tb := hzTrim(a), hzTrim(b)
	if len(ta) == 0 || len(tb) == 0 {
		return nil
	}
	out := make(hzPoly, len(ta)+len(tb)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	tmp := new(big.Rat)
	for i, ca := range ta {
		for j, cb := range tb {
			tmp.Mul(ca, cb)
			out[i+j].Add(out[i+j], tmp)
		}
	}
	return hzTrim(out)
}

// hzShiftUp returns z^k * a (k >= 0).
func hzShiftUp(a hzPoly, k int) hzPoly {
	ta := hzTrim(a)
	if len(ta) == 0 || k == 0 {
		return ta
	}
	out := make(hzPoly, len(ta)+k)
	for i := 0; i < k; i++ {
		out[i] = new(big.Rat)
	}
	copy(out[k:], ta)
	return out
}

// hzShiftDownExact returns a / z^k, or ok=false when a is not divisible by z^k.
func hzShiftDownExact(a hzPoly, k int) (hzPoly, bool) {
	ta := hzTrim(a)
	if k <= 0 {
		return ta, true
	}
	for i := 0; i < k && i < len(ta); i++ {
		if ta[i].Sign() != 0 {
			return nil, false
		}
	}
	if len(ta) <= k {
		return nil, true
	}
	return hzTrim(ta[k:]), true
}

// hzDivMod returns q, r with a = q*b + r and deg r < deg b. ok=false iff b = 0.
func hzDivMod(a, b hzPoly) (q, r hzPoly, ok bool) {
	tb := hzTrim(b)
	if len(tb) == 0 {
		return nil, nil, false
	}
	rem := make(hzPoly, len(a))
	for i := range a {
		rem[i] = new(big.Rat).Set(hzCoef(a, i))
	}
	rem = hzTrim(rem)
	db := len(tb) - 1
	lb := tb[db]
	if len(rem) <= db {
		return nil, rem, true
	}
	quo := make(hzPoly, len(rem)-db)
	for i := range quo {
		quo[i] = new(big.Rat)
	}
	tmp := new(big.Rat)
	for len(rem) > db {
		top := len(rem) - 1
		c := new(big.Rat).Quo(rem[top], lb)
		quo[top-db] = c
		for j := 0; j <= db; j++ {
			tmp.Mul(c, tb[j])
			rem[top-db+j] = new(big.Rat).Sub(rem[top-db+j], tmp)
		}
		rem = hzTrim(rem)
	}
	return hzTrim(quo), rem, true
}

// hzMod returns a mod m (m != 0).
func hzMod(a, m hzPoly) hzPoly {
	_, r, ok := hzDivMod(a, m)
	if !ok {
		return hzTrim(a)
	}
	return r
}

func hzMonic(a hzPoly) hzPoly {
	ta := hzTrim(a)
	if len(ta) == 0 {
		return nil
	}
	return hzScale(ta, new(big.Rat).Inv(ta[len(ta)-1]))
}

// hzExtGCD returns the MONIC gcd g and s, t with s*a + t*b = g (all zero for a = b = 0).
func hzExtGCD(a, b hzPoly) (g, s, t hzPoly) {
	r0, r1 := hzTrim(a), hzTrim(b)
	s0, s1 := hzInt(1), hzPoly(nil)
	t0, t1 := hzPoly(nil), hzInt(1)
	for len(r1) > 0 {
		q, r, _ := hzDivMod(r0, r1)
		r0, r1 = r1, r
		s0, s1 = s1, hzSub(s0, hzMul(q, s1))
		t0, t1 = t1, hzSub(t0, hzMul(q, t1))
	}
	if len(r0) == 0 {
		return nil, nil, nil
	}
	inv := new(big.Rat).Inv(hzLead(r0))
	return hzScale(r0, inv), hzScale(s0, inv), hzScale(t0, inv)
}

func hzGCD(a, b hzPoly) hzPoly {
	g, _, _ := hzExtGCD(a, b)
	return g
}

// hzInvMod returns a^{-1} mod m when gcd(a, m) = 1.
func hzInvMod(a, m hzPoly) (hzPoly, bool) {
	am := hzMod(a, m)
	if len(am) == 0 {
		return nil, false
	}
	g, s, _ := hzExtGCD(am, m)
	if len(g) != 1 { // monic gcd of degree 0 is the constant 1
		return nil, false
	}
	return hzMod(s, m), true
}

func hzPow(a hzPoly, e int) hzPoly {
	out := hzInt(1)
	base := hzTrim(a)
	for ; e > 0; e-- {
		out = hzMul(out, base)
	}
	return out
}

// hzVal returns the largest k with q^k | a (a != 0, deg q >= 1).
func hzVal(a, q hzPoly) int {
	cur := hzTrim(a)
	if len(cur) == 0 {
		return 1 << 30
	}
	k := 0
	for len(cur) >= len(hzTrim(q)) {
		quo, rem, ok := hzDivMod(cur, q)
		if !ok || len(rem) != 0 {
			break
		}
		cur = quo
		k++
	}
	return k
}

func hzLCM(a, b hzPoly) hzPoly {
	g := hzGCD(a, b)
	if len(g) == 0 {
		return nil
	}
	quo, _, _ := hzDivMod(hzMul(a, b), g)
	return hzMonic(quo)
}

func hzEval(a hzPoly, x *big.Rat) *big.Rat {
	acc := new(big.Rat)
	ta := hzTrim(a)
	for i := len(ta) - 1; i >= 0; i-- {
		acc.Mul(acc, x)
		acc.Add(acc, ta[i])
	}
	return acc
}

// hzReverse returns z^deg * a(1/z); deg must be >= deg a.
func hzReverse(a hzPoly, deg int) hzPoly {
	out := make(hzPoly, deg+1)
	for i := 0; i <= deg; i++ {
		out[i] = new(big.Rat).Set(hzCoef(a, deg-i))
	}
	return hzTrim(out)
}

func hzString(a hzPoly) string {
	ta := hzTrim(a)
	if len(ta) == 0 {
		return "0"
	}
	s := ""
	for i := len(ta) - 1; i >= 0; i-- {
		if ta[i].Sign() == 0 {
			continue
		}
		if s != "" {
			s += " + "
		}
		s += fmt.Sprintf("(%s)z^%d", ta[i].RatString(), i)
	}
	return s
}

// ceilDivInt returns ceil(a/b) for b > 0 and any integer a.
func ceilDivInt(a, b int) int {
	if a >= 0 {
		return (a + b - 1) / b
	}
	return -((-a) / b)
}

// ---------------------------------------------------------------------------------------
// The ring Q[z]/(m) and polynomials in a second variable W over it.
// ---------------------------------------------------------------------------------------

type hzRing struct{ m hzPoly }

func (R hzRing) red(a hzPoly) hzPoly { return hzMod(a, R.m) }

func (R hzRing) mul(a, b hzPoly) hzPoly { return hzMod(hzMul(a, b), R.m) }

func (R hzRing) inv(a hzPoly) (hzPoly, bool) { return hzInvMod(a, R.m) }

// hwPoly is a polynomial in W with coefficients in Q[z]; index = exponent of W.
type hwPoly []hzPoly

func (R hzRing) wTrim(a hwPoly) hwPoly {
	n := len(a)
	for n > 0 && hzIsZero(R.red(a[n-1])) {
		n--
	}
	out := make(hwPoly, n)
	for i := 0; i < n; i++ {
		out[i] = R.red(a[i])
	}
	return out
}

func (R hzRing) wCoef(a hwPoly, i int) hzPoly {
	if i < 0 || i >= len(a) {
		return nil
	}
	return a[i]
}

func (R hzRing) wAdd(a, b hwPoly) hwPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(hwPoly, n)
	for i := 0; i < n; i++ {
		out[i] = hzAdd(R.wCoef(a, i), R.wCoef(b, i))
	}
	return R.wTrim(out)
}

func (R hzRing) wSub(a, b hwPoly) hwPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(hwPoly, n)
	for i := 0; i < n; i++ {
		out[i] = hzSub(R.wCoef(a, i), R.wCoef(b, i))
	}
	return R.wTrim(out)
}

func (R hzRing) wMul(a, b hwPoly) hwPoly {
	ta, tb := R.wTrim(a), R.wTrim(b)
	if len(ta) == 0 || len(tb) == 0 {
		return nil
	}
	out := make(hwPoly, len(ta)+len(tb)-1)
	for i, ca := range ta {
		for j, cb := range tb {
			out[i+j] = hzAdd(out[i+j], hzMul(ca, cb))
		}
	}
	return R.wTrim(out)
}

func (R hzRing) wScale(a hwPoly, c hzPoly) hwPoly {
	out := make(hwPoly, len(a))
	for i := range a {
		out[i] = hzMul(a[i], c)
	}
	return R.wTrim(out)
}

// wDivMod divides a by b over R: a = q*b + r with deg r < deg b. The leading coefficient of b
// must be a unit of R (it is 1 for a monic b, and any nonzero element when R is a field).
func (R hzRing) wDivMod(a, b hwPoly) (q, r hwPoly, ok bool) {
	tb := R.wTrim(b)
	if len(tb) == 0 {
		return nil, nil, false
	}
	invLead, okInv := R.inv(tb[len(tb)-1])
	if !okInv {
		return nil, nil, false
	}
	rem := R.wTrim(a)
	db := len(tb) - 1
	if len(rem) <= db {
		return nil, rem, true
	}
	quo := make(hwPoly, len(rem)-db)
	for len(rem) > db {
		top := len(rem) - 1
		c := R.mul(rem[top], invLead)
		quo[top-db] = c
		for j := 0; j <= db; j++ {
			rem[top-db+j] = R.red(hzSub(rem[top-db+j], hzMul(c, tb[j])))
		}
		rem = R.wTrim(rem)
	}
	return R.wTrim(quo), rem, true
}

// wExtGCD (R a field) returns g (monic), s, t with s*a + t*b = g.
func (R hzRing) wExtGCD(a, b hwPoly) (g, s, t hwPoly, ok bool) {
	r0, r1 := R.wTrim(a), R.wTrim(b)
	s0, s1 := hwPoly{hzInt(1)}, hwPoly(nil)
	t0, t1 := hwPoly(nil), hwPoly{hzInt(1)}
	for len(r1) > 0 {
		q, r, okD := R.wDivMod(r0, r1)
		if !okD {
			return nil, nil, nil, false
		}
		r0, r1 = r1, r
		s0, s1 = s1, R.wSub(s0, R.wMul(q, s1))
		t0, t1 = t1, R.wSub(t0, R.wMul(q, t1))
	}
	if len(r0) == 0 {
		return nil, nil, nil, false
	}
	inv, okI := R.inv(r0[len(r0)-1])
	if !okI {
		return nil, nil, nil, false
	}
	return R.wScale(r0, inv), R.wScale(s0, inv), R.wScale(t0, inv), true
}

func (R hzRing) wIsZero(a hwPoly) bool { return len(R.wTrim(a)) == 0 }

// ---------------------------------------------------------------------------------------
// Hensel lifting of a simple factor (Modern Computer Algebra §15.4: linear lifting; Zassenhaus).
// ---------------------------------------------------------------------------------------

// hessHenselFactor lifts the monic irreducible factor phi (over the field K_q = Q[z]/(q)) of
// F mod q, assumed to occur with multiplicity ONE, to a monic Phi of the same degree with
// Phi = phi mod q and Phi | F mod q^M. F may be non-monic (its coefficients are polynomials in
// z); only the factorization F mod q = phi * hbar with gcd(phi, hbar) = 1 is used. The result is
// verified (F - Phi*H = 0 mod q^M) before it is returned.
func hessHenselFactor(F hwPoly, q hzPoly, phi hwPoly, M int) (hwPoly, bool) {
	if M < 1 {
		M = 1
	}
	R1 := hzRing{q}
	Fbar := R1.wTrim(F)
	phiBar := R1.wTrim(phi)
	if len(phiBar) < 2 {
		return nil, false
	}
	hbar, rem, okD := R1.wDivMod(Fbar, phiBar)
	if !okD || !R1.wIsZero(rem) {
		return nil, false
	}
	g, s, t, okG := R1.wExtGCD(phiBar, hbar)
	if !okG || len(g) != 1 { // monic gcd of degree 0 is the unit 1
		return nil, false
	}
	_ = s

	G := phiBar
	H := hbar
	for k := 1; k < M; k++ {
		qk := hzPow(q, k)
		Rk1 := hzRing{hzPow(q, k+1)}
		E := Rk1.wSub(Rk1.wTrim(F), Rk1.wMul(G, H))
		eps := make(hwPoly, len(E))
		for i, c := range E {
			quo, r, okq := hzDivMod(c, qk)
			if !okq || len(r) != 0 {
				return nil, false
			}
			eps[i] = quo
		}
		epsBar := R1.wTrim(eps)
		_, dG, okM := R1.wDivMod(R1.wMul(epsBar, t), phiBar)
		if !okM {
			return nil, false
		}
		num := R1.wSub(epsBar, R1.wMul(dG, hbar))
		dH, r2, okH := R1.wDivMod(num, phiBar)
		if !okH || !R1.wIsZero(r2) {
			return nil, false
		}
		G = Rk1.wAdd(G, Rk1.wScale(dG, qk))
		H = Rk1.wAdd(H, Rk1.wScale(dH, qk))
	}
	RM := hzRing{hzPow(q, M)}
	if !RM.wIsZero(RM.wSub(RM.wTrim(F), RM.wMul(G, H))) {
		return nil, false
	}
	return RM.wTrim(G), true
}

// ---------------------------------------------------------------------------------------
// Elements of the function field in the coordinates of a model.
// ---------------------------------------------------------------------------------------

// hessElem is sum_k num[k](z) * Y^k / den(z), a function-field element written over ONE common
// denominator in the base variable z of a model (x for the affine model, t = 1/x for the model at
// infinity). den is nonzero.
type hessElem struct {
	num []hzPoly
	den hzPoly
}

// hessCond is the linear condition  sum_j mu_j * a[j] = 0 (mod q^prec)  on the coefficients
// mu_j in Q[z] of a combination sum_j mu_j * omega_j of the basis elements omega_j.
type hessCond struct {
	prec int
	a    []hzPoly
}

// hessLocalPlace is a place whose valuation conditions this file expresses exactly.
type hessLocalPlace interface {
	// ramification is e_P and residueDegree is f_P over the constant field Q.
	ramification() int
	residueDegree() int
	// conds returns linear conditions on mu equivalent to v_P(sum_j mu_j omega_j) >= m, where
	// every omega_j is integral at P. Conditions already implied by the integrality of omega_j
	// are omitted; an empty result means v_P >= m holds identically.
	conds(elems []hessElem, m int) ([]hessCond, error)
	// valuationAtLeast reports whether v_P(u) >= bound for ANY element u of the field.
	valuationAtLeast(u hessElem, bound int) (bool, error)
	describe() string
}

// ---------------------------------------------------------------------------------------
// hessUPlace -- an unramified place.
// ---------------------------------------------------------------------------------------

type hessUPlace struct {
	q       hzPoly // monic irreducible prime of Q[z]
	phi     hwPoly // monic irreducible factor over K_q of the reduction of fw
	fw      hwPoly // the model polynomial in W (non-monic allowed)
	rescale int    // Y = z^rescale * W (0 at a finite prime)

	cachedM   int
	cachedPhi hwPoly
}

func (u *hessUPlace) ramification() int { return 1 }

func (u *hessUPlace) residueDegree() int { return hzDeg(u.q) * (len(u.phi) - 1) }

func (u *hessUPlace) describe() string {
	return fmt.Sprintf("unramified place over q=%s with residue factor of degree %d (rescale %d)", hzString(u.q), len(u.phi)-1, u.rescale)
}

// phiAt returns the Hensel lift of phi modulo q^M (cached; a lift modulo a larger power reduces
// to the smaller one).
func (u *hessUPlace) phiAt(M int) (hwPoly, error) {
	if u.cachedPhi != nil && u.cachedM >= M {
		R := hzRing{hzPow(u.q, M)}
		return R.wTrim(u.cachedPhi), nil
	}
	Phi, ok := hessHenselFactor(u.fw, u.q, u.phi, M)
	if !ok {
		return nil, fmt.Errorf("Hensel lift of the residue factor failed (multiplicity > 1 or inconsistent data)")
	}
	u.cachedPhi, u.cachedM = Phi, M
	return Phi, nil
}

// numeratorCoords returns the coordinates, in the power basis 1, W, ..., W^{f-1} and modulo
// q^M, of N = sum_k num[k] z^{rescale*k} W^k reduced modulo Phi.
func (u *hessUPlace) numeratorCoords(num []hzPoly, M int) (hwPoly, error) {
	Phi, err := u.phiAt(M)
	if err != nil {
		return nil, err
	}
	R := hzRing{hzPow(u.q, M)}
	N := make(hwPoly, len(num))
	for k, c := range num {
		N[k] = R.red(hzShiftUp(c, u.rescale*k))
	}
	_, r, ok := R.wDivMod(N, Phi)
	if !ok {
		return nil, fmt.Errorf("reduction modulo Phi failed")
	}
	f := len(Phi) - 1
	out := make(hwPoly, f)
	for i := 0; i < f; i++ {
		out[i] = R.wCoef(r, i)
	}
	return out, nil
}

func (u *hessUPlace) valuationAtLeast(e hessElem, bound int) (bool, error) {
	s := hzVal(e.den, u.q)
	need := bound + s
	if need <= 0 {
		return true, nil
	}
	coords, err := u.numeratorCoords(e.num, need)
	if err != nil {
		return false, err
	}
	for _, c := range coords {
		if !hzIsZero(c) {
			return false, nil
		}
	}
	return true, nil
}

func (u *hessUPlace) conds(elems []hessElem, m int) ([]hessCond, error) {
	if m <= 0 {
		return nil, nil
	}
	f := len(u.phi) - 1
	R := hzRing{hzPow(u.q, m)}
	perCoord := make([][]hzPoly, f)
	for a := 0; a < f; a++ {
		perCoord[a] = make([]hzPoly, len(elems))
	}
	for j, e := range elems {
		s := hzVal(e.den, u.q)
		// den = q^s * dprime with dprime a unit modulo q.
		dprime, _, _ := hzDivMod(e.den, hzPow(u.q, s))
		dinv, okInv := R.inv(dprime)
		if !okInv {
			return nil, fmt.Errorf("basis element %d: denominator is not a unit away from q", j)
		}
		coords, err := u.numeratorCoords(e.num, m+s)
		if err != nil {
			return nil, err
		}
		for a := 0; a < f; a++ {
			quo, rem, _ := hzDivMod(coords[a], hzPow(u.q, s))
			if len(rem) != 0 {
				// An integral element has v_P >= 0, i.e. every coordinate of the numerator
				// divisible by q^s. Failing that, the basis element is NOT integral at P, or
				// this place does not correspond to the stated factor.
				return nil, fmt.Errorf("basis element %d is not integral at the place (coordinate not divisible by q^%d)", j, s)
			}
			perCoord[a][j] = R.mul(R.red(quo), dinv)
		}
	}
	var out []hessCond
	for a := 0; a < f; a++ {
		nonzero := false
		for _, c := range perCoord[a] {
			if !hzIsZero(c) {
				nonzero = true
			}
		}
		if nonzero {
			out = append(out, hessCond{prec: m, a: perCoord[a]})
		}
	}
	return out, nil
}

// ---------------------------------------------------------------------------------------
// hessTPlace -- the totally ramified place of a simple radical.
// ---------------------------------------------------------------------------------------

type hessTPlace struct {
	q hzPoly // monic irreducible prime
	n int    // degree of the radical: Y^n = g
	v int    // v_q(g), with gcd(n, v) = 1 and v >= 1
}

func (t *hessTPlace) ramification() int { return t.n }

func (t *hessTPlace) residueDegree() int { return hzDeg(t.q) }

func (t *hessTPlace) describe() string {
	return fmt.Sprintf("totally ramified place (e=%d) over q=%s of Y^%d = g with v_q(g)=%d", t.n, hzString(t.q), t.n, t.v)
}

func (t *hessTPlace) valuationAtLeast(e hessElem, bound int) (bool, error) {
	s := hzVal(e.den, t.q)
	for k, c := range e.num {
		if hzIsZero(c) {
			continue
		}
		val := t.n*(hzVal(c, t.q)-s) + k*t.v
		if val < bound {
			return false, nil
		}
	}
	return true, nil
}

func (t *hessTPlace) conds(elems []hessElem, m int) ([]hessCond, error) {
	if m <= 0 {
		return nil, nil
	}
	sStar := 0
	svals := make([]int, len(elems))
	for j, e := range elems {
		svals[j] = hzVal(e.den, t.q)
		if svals[j] > sStar {
			sStar = svals[j]
		}
	}
	var out []hessCond
	for k := 0; k < t.n; k++ {
		// v_P(h_k Y^k) = n*v_q(h_k) + k*v >= m  <=>  v_q(h_k) >= ceil((m - k*v)/n) =: r.
		r := ceilDivInt(m-k*t.v, t.n)
		R := r + sStar
		if R <= 0 {
			continue
		}
		Rg := hzRing{hzPow(t.q, R)}
		a := make([]hzPoly, len(elems))
		any := false
		for j, e := range elems {
			var numk hzPoly
			if k < len(e.num) {
				numk = e.num[k]
			}
			if hzIsZero(numk) {
				continue
			}
			dprime, _, _ := hzDivMod(e.den, hzPow(t.q, svals[j]))
			dinv, okInv := Rg.inv(dprime)
			if !okInv {
				return nil, fmt.Errorf("basis element %d: denominator is not a unit away from q", j)
			}
			a[j] = Rg.mul(Rg.red(hzMul(numk, hzPow(t.q, sStar-svals[j]))), dinv)
			if !hzIsZero(a[j]) {
				any = true
			}
		}
		if any {
			out = append(out, hessCond{prec: R, a: a})
		}
	}
	return out, nil
}

// ---------------------------------------------------------------------------------------
// Norms by dense determinants
// ---------------------------------------------------------------------------------------

// hessNormNumerator returns det of the multiplication-by-u matrix on the power basis
// 1, Y, ..., Y^{n-1} of Q(z)[Y]/(F), for u = sum_k num[k] Y^k (an element with trivial
// denominator). That determinant is N_{K/Q(z)}(u); the norm of num/den is det/den^n. F is monic.
// It is the exact norm, computed without the repo's resultant code, so the self-check built on it
// is independent of Norm().
func hessNormNumerator(num []hzPoly, F []hzPoly) hzPoly {
	n := len(F) - 1
	// col[j] = coordinates of u * Y^j.
	cur := make([]hzPoly, n)
	for k := 0; k < n && k < len(num); k++ {
		cur[k] = num[k]
	}
	M := make([][]hzPoly, n) // M[i][j] = coordinate i of u*Y^j
	for i := range M {
		M[i] = make([]hzPoly, n)
	}
	for j := 0; j < n; j++ {
		for i := 0; i < n; i++ {
			M[i][j] = cur[i]
		}
		// cur <- cur * Y mod F
		next := make([]hzPoly, n)
		top := cur[n-1]
		for i := n - 1; i >= 1; i-- {
			next[i] = cur[i-1]
		}
		for i := 0; i < n; i++ {
			next[i] = hzSub(next[i], hzMul(top, F[i]))
		}
		cur = next
	}
	return hzDetBareiss(M)
}

// hzDetBareiss is the determinant over Q[z] by fraction-free (Bareiss) elimination.
func hzDetBareiss(M [][]hzPoly) hzPoly {
	n := len(M)
	if n == 0 {
		return hzInt(1)
	}
	A := make([][]hzPoly, n)
	for i := range M {
		A[i] = make([]hzPoly, n)
		for j := range M[i] {
			A[i][j] = hzTrim(M[i][j])
		}
	}
	sign := 1
	prev := hzInt(1)
	for k := 0; k < n-1; k++ {
		if hzIsZero(A[k][k]) {
			sw := -1
			for i := k + 1; i < n; i++ {
				if !hzIsZero(A[i][k]) {
					sw = i
					break
				}
			}
			if sw < 0 {
				return nil
			}
			A[k], A[sw] = A[sw], A[k]
			sign = -sign
		}
		for i := k + 1; i < n; i++ {
			for j := k + 1; j < n; j++ {
				num := hzSub(hzMul(A[i][j], A[k][k]), hzMul(A[i][k], A[k][j]))
				quo, _, _ := hzDivMod(num, prev)
				A[i][j] = quo
			}
		}
		prev = A[k][k]
	}
	d := A[n-1][n-1]
	if sign < 0 {
		d = hzNeg(d)
	}
	return d
}

// hessCoordinateMatrix solves (b_1..b_n) M = (v_1..v_n) for M over Q(z) by Cramer's rule on the
// power-basis coordinates, and returns d and M0 = d*M with M0 a polynomial matrix, M0[i][c] the
// i-th coordinate of v_c (any number m >= 1 of targets). d = det(B') * lcm(den v_c) where B'[k][i] = num(b_i)_k is the matrix of
// the (denominator-cleared) b_i. The identity (b) M = (v) is then re-verified in exact dense
// arithmetic, so the result needs no trust in the solve.
func hessCoordinateMatrix(bs, vs []hessElem) ([][]hzPoly, hzPoly, error) {
	n := len(bs)
	m := len(vs)
	Bp := make([][]hzPoly, n)
	for k := range Bp {
		Bp[k] = make([]hzPoly, n)
		for i := range bs {
			if k < len(bs[i].num) {
				Bp[k][i] = bs[i].num[k]
			}
		}
	}
	detB := hzDetBareiss(Bp)
	if hzIsZero(detB) {
		return nil, nil, fmt.Errorf("hessCoordinateMatrix: the infinite basis is k(x)-dependent")
	}
	dv := hzInt(1)
	LL := hzInt(1)
	for _, v := range vs {
		dv = hzLCM(dv, v.den)
		LL = hzLCM(LL, v.den)
	}
	for _, b := range bs {
		LL = hzLCM(LL, b.den)
	}
	d := hzMul(detB, dv)
	M0 := make([][]hzPoly, n)
	for i := range M0 {
		M0[i] = make([]hzPoly, m)
	}
	for c := 0; c < m; c++ {
		quoV, _, _ := hzDivMod(dv, vs[c].den)
		for i := 0; i < n; i++ {
			Ai := make([][]hzPoly, n)
			for k := range Ai {
				Ai[k] = make([]hzPoly, n)
				copy(Ai[k], Bp[k])
				if k < len(vs[c].num) {
					Ai[k][i] = vs[c].num[k]
				} else {
					Ai[k][i] = nil
				}
			}
			M0[i][c] = hzMul(hzMul(hzDetBareiss(Ai), bs[i].den), quoV)
		}
	}
	// Verify  sum_i M0[i][c] num(b_i)_k LL/den(b_i) = d num(v_c)_k LL/den(v_c)  for every c, k.
	for c := 0; c < m; c++ {
		quoRHS, _, _ := hzDivMod(LL, vs[c].den)
		for k := 0; k < n; k++ {
			var lhs hzPoly
			for i := 0; i < n; i++ {
				if k >= len(bs[i].num) {
					continue
				}
				quoB, _, _ := hzDivMod(LL, bs[i].den)
				lhs = hzAdd(lhs, hzMul(hzMul(M0[i][c], bs[i].num[k]), quoB))
			}
			var vk hzPoly
			if k < len(vs[c].num) {
				vk = vs[c].num[k]
			}
			rhs := hzMul(hzMul(d, vk), quoRHS)
			if !hzEq(lhs, rhs) {
				return nil, nil, fmt.Errorf("hessCoordinateMatrix: the solved coordinates do not reconstruct v_%d", c)
			}
		}
	}
	return M0, d, nil
}
