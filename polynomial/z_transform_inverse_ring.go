package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// Exact arithmetic for the inverse Z-transform (z_transform_inverse.go): dense polynomials over
// the coefficient field K = Q(parameters), the residue ring K[t]/(q) of a squarefree factor q of
// the denominator, and power series at infinity. Every operation is exact; nothing is rounded.

// ztiPoly is a dense polynomial over K: p[i] is the coefficient of t^i. ztiTrim drops zero
// leading coefficients, so the zero polynomial is empty and has degree -1.
type ztiPoly []*RationalFunc

func ztiRat(r *big.Rat) *RationalFunc { return NewRationalFuncFromBigRat(r) }

func ztiInt(v int64) *RationalFunc { return NewRationalFuncFromBigRat(big.NewRat(v, 1)) }

func ztiIsZero(c *RationalFunc) bool { return c == nil || c.IsZero() }

func ztiEqual(a, b *RationalFunc) bool { return a.Sub(b).IsZero() }

func ztiTrim(p ztiPoly) ztiPoly {
	for len(p) > 0 && ztiIsZero(p[len(p)-1]) {
		p = p[:len(p)-1]
	}
	return p
}

func ztiDeg(p ztiPoly) int { return len(ztiTrim(p)) - 1 }

func ztiCoeff(p ztiPoly, i int) *RationalFunc {
	if i < 0 || i >= len(p) || p[i] == nil {
		return rationalZero
	}
	return p[i]
}

func ztiAdd(a, b ztiPoly) ztiPoly {
	out := make(ztiPoly, max(len(a), len(b)))
	for i := range out {
		out[i] = ztiCoeff(a, i).Add(ztiCoeff(b, i))
	}
	return ztiTrim(out)
}

func ztiSub(a, b ztiPoly) ztiPoly { return ztiAdd(a, ztiScale(b, ztiInt(-1))) }

func ztiScale(a ztiPoly, c *RationalFunc) ztiPoly {
	if ztiIsZero(c) {
		return nil
	}
	out := make(ztiPoly, len(a))
	for i := range a {
		out[i] = ztiCoeff(a, i).Mul(c)
	}
	return ztiTrim(out)
}

func ztiMul(a, b ztiPoly) ztiPoly {
	a, b = ztiTrim(a), ztiTrim(b)
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(ztiPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = rationalZero
	}
	for i, x := range a {
		if ztiIsZero(x) {
			continue
		}
		for j, y := range b {
			out[i+j] = out[i+j].Add(x.Mul(y))
		}
	}
	return ztiTrim(out)
}

// ztiDivMod divides a by a nonzero b: a = quo*b + rem with deg rem < deg b.
func ztiDivMod(a, b ztiPoly) (quo, rem ztiPoly) {
	b = ztiTrim(b)
	rem = append(ztiPoly(nil), ztiTrim(a)...)
	db := len(b) - 1
	if db < 0 {
		panic("ztiDivMod: division by the zero polynomial")
	}
	if len(rem)-1 < db {
		return nil, rem
	}
	quo = make(ztiPoly, len(rem)-db)
	lead := b[db]
	for len(rem)-1 >= db {
		shift := len(rem) - 1 - db
		c := rem[len(rem)-1].Div(lead)
		quo[shift] = c
		for i := 0; i <= db; i++ {
			rem[shift+i] = rem[shift+i].Sub(c.Mul(b[i]))
		}
		rem = ztiTrim(rem[:len(rem)-1])
	}
	return ztiTrim(quo), rem
}

// ztiPow returns p^k.
func ztiPow(p ztiPoly, k int) ztiPoly {
	out := ztiPoly{rationalOne}
	for i := 0; i < k; i++ {
		out = ztiMul(out, p)
	}
	return out
}

// ztiBinomials returns C(j, i) for 0 <= i <= j <= top.
func ztiBinomials(top int) [][]*big.Int {
	rows := make([][]*big.Int, top+1)
	for j := 0; j <= top; j++ {
		rows[j] = make([]*big.Int, j+1)
		for i := 0; i <= j; i++ {
			rows[j][i] = new(big.Int).Binomial(int64(j), int64(i))
		}
	}
	return rows
}

// ztiBinomialInN returns the coefficients of C(n, k) = n(n-1)...(n-k+1)/k! as a polynomial in n.
func ztiBinomialInN(k int) []*big.Rat {
	coeffs := []*big.Rat{big.NewRat(1, 1)}
	for i := 0; i < k; i++ { // multiply by (n - i)
		next := make([]*big.Rat, len(coeffs)+1)
		for j := range next {
			next[j] = new(big.Rat)
		}
		for j, c := range coeffs {
			next[j+1].Add(next[j+1], c)
			next[j].Sub(next[j], new(big.Rat).Mul(c, big.NewRat(int64(i), 1)))
		}
		coeffs = next
	}
	fact := new(big.Rat).SetInt(new(big.Int).MulRange(1, int64(max(k, 1))))
	for _, c := range coeffs {
		c.Quo(c, fact)
	}
	return coeffs
}

// ztiRing is K[t]/(q) for a monic squarefree q of degree d >= 1. An element stands for its values
// at all the roots of q at once: the principal parts of F(z)/z at every root of q are computed
// with rho = t mod q, never with a chosen root. The ring is a field when q is irreducible, and a
// product of fields (Lang, Algebra, Ch. II Thm 2.1) when it is only squarefree; every step below is
// valid in either case, and an element that cannot be inverted is reported, never guessed.
type ztiRing struct {
	q ztiPoly
}

func newZtiRing(q ztiPoly) (ztiRing, error) {
	q = ztiTrim(q)
	if len(q) < 2 {
		return ztiRing{}, errors.New("a residue ring needs a factor of positive degree")
	}
	return ztiRing{q: ztiScale(q, q[len(q)-1].Inv())}, nil
}

func (r ztiRing) degree() int { return len(r.q) - 1 }

func (r ztiRing) reduce(a ztiPoly) ztiPoly {
	_, rem := ztiDivMod(a, r.q)
	return rem
}

func (r ztiRing) mul(a, b ztiPoly) ztiPoly { return r.reduce(ztiMul(a, b)) }

// inv returns the inverse of a modulo q by the extended Euclidean algorithm over K.
func (r ztiRing) inv(a ztiPoly) (ztiPoly, error) {
	oldR, cur := r.q, r.reduce(a)
	oldS, s := ztiPoly(nil), ztiPoly{rationalOne}
	for len(ztiTrim(cur)) > 0 {
		quo, rem := ztiDivMod(oldR, cur)
		oldR, cur = cur, rem
		oldS, s = s, ztiSub(oldS, ztiMul(quo, s))
	}
	if ztiDeg(oldR) != 0 {
		return nil, fmt.Errorf("an element of K[t]/(q) is a zero divisor (gcd of degree %d)", ztiDeg(oldR))
	}
	return r.reduce(ztiScale(oldS, oldR[0].Inv())), nil
}

// powers returns t^0, ..., t^top reduced modulo q.
func (r ztiRing) powers(top int) []ztiPoly {
	out := make([]ztiPoly, top+1)
	out[0] = r.reduce(ztiPoly{rationalOne})
	for i := 1; i <= top; i++ {
		out[i] = r.mul(out[i-1], ztiPoly{rationalZero, rationalOne})
	}
	return out
}

// taylorAtRoot returns the Taylor coefficients of a at rho = t mod q: a(rho + u) = sum_i A_i u^i
// with A_i = sum_{j >= i} C(j, i) a_j rho^(j-i).
func (r ztiRing) taylorAtRoot(a ztiPoly) []ztiPoly {
	a = ztiTrim(a)
	top := len(a) - 1
	if top < 0 {
		return nil
	}
	pw := r.powers(top)
	binom := ztiBinomials(top)
	out := make([]ztiPoly, top+1)
	for i := 0; i <= top; i++ {
		var acc ztiPoly
		for j := i; j <= top; j++ {
			c := a[j].Mul(ztiRat(new(big.Rat).SetInt(binom[j][i])))
			acc = ztiAdd(acc, ztiScale(pw[j-i], c))
		}
		out[i] = acc
	}
	return out
}

// principalPart returns the principal part of num/den at the roots of q, where q^k divides den
// exactly: num/den = sum_{l=1..k} out[l-1] (z - rho)^-l + (analytic at rho). With
// den(rho + u) = u^k R(u), R(0) a unit, the coefficients are those of the power series
// num(rho + u)/R(u) up to u^(k-1). An error means q^k does not divide den or R(0) is not a unit,
// that is, the factorization handed in is not a squarefree coprime one.
func (r ztiRing) principalPart(num, den ztiPoly, k int) ([]ztiPoly, error) {
	dt := r.taylorAtRoot(den)
	if len(dt) <= k {
		return nil, fmt.Errorf("the factor of degree %d does not divide the denominator %d times", r.degree(), k)
	}
	for i := 0; i < k; i++ {
		if len(ztiTrim(dt[i])) != 0 {
			return nil, fmt.Errorf("the factor of degree %d does not divide the denominator %d times", r.degree(), k)
		}
	}
	inv0, err := r.inv(dt[k])
	if err != nil {
		return nil, fmt.Errorf("the factor of degree %d is not squarefree or not coprime to the rest: %w", r.degree(), err)
	}
	nt := r.taylorAtRoot(num)
	series := make([]ztiPoly, k)
	for m := 0; m < k; m++ {
		var acc ztiPoly
		if m < len(nt) {
			acc = nt[m]
		}
		for i := 1; i <= m && k+i < len(dt); i++ {
			acc = ztiSub(acc, r.mul(dt[k+i], series[m-i]))
		}
		series[m] = r.mul(acc, inv0)
	}
	out := make([]ztiPoly, k)
	for l := 1; l <= k; l++ {
		out[l-1] = series[k-l]
	}
	return out, nil
}

// powerSums returns p_i = sum over the roots of q of rho^i, for i = 0..d-1, by Newton's
// identities: with q = t^d + c_(d-1) t^(d-1) + ... + c_0, p_k = -k c_(d-k) - sum_(i=1..k-1) c_(d-i) p_(k-i).
func (r ztiRing) powerSums() []*RationalFunc {
	d := r.degree()
	p := make([]*RationalFunc, d)
	p[0] = ztiInt(int64(d))
	for k := 1; k < d; k++ {
		acc := r.q[d-k].Mul(ztiInt(int64(-k)))
		for i := 1; i < k; i++ {
			acc = acc.Sub(r.q[d-i].Mul(p[k-i]))
		}
		p[k] = acc
	}
	return p
}

// trace returns the sum of the values of the element a at the roots of q.
func (r ztiRing) trace(a ztiPoly, sums []*RationalFunc) *RationalFunc {
	acc := rationalZero
	for i, c := range r.reduce(a) {
		if !ztiIsZero(c) {
			acc = acc.Add(c.Mul(sums[i]))
		}
	}
	return acc
}

// ztiSeriesAtInfinity returns f(0), ..., f(count-1) with num/den = sum_n f(n) z^-n, for
// deg num <= deg den: with x = 1/z, num/den = x^db num(1/x) / (x^db den(1/x)), a quotient of
// power series in x whose denominator has the nonzero constant term lc(den) (Debnath and Bhatta
// (12.5.1)-(12.5.2): f(n) is the coefficient of z^-n).
func ztiSeriesAtInfinity(num, den ztiPoly, count int) []*RationalFunc {
	num, den = ztiTrim(num), ztiTrim(den)
	db := len(den) - 1
	numRev := func(i int) *RationalFunc { return ztiCoeff(num, db-i) }
	denRev := func(i int) *RationalFunc { return ztiCoeff(den, db-i) }
	lead := den[db].Inv()
	out := make([]*RationalFunc, count)
	for k := 0; k < count; k++ {
		acc := numRev(k)
		for i := 1; i <= k && i <= db; i++ {
			acc = acc.Sub(denRev(i).Mul(out[k-i]))
		}
		out[k] = acc.Mul(lead)
	}
	return out
}
