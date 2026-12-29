package polynomial

// The polylogarithm Li_s(z), integer order s in 0..rsBigPolylogMaxOrder, at 256 bits, for the 256-bit
// recheck of the complex-AD certificate (verifyComplexADAtHighPrecision, extended environment).
//
// WHY. A polylogarithm answer of a parametric integrand carries coefficients with powers of
// 1/(g*d - f*e) (the distance between two poles). At the fixed parameter sets of the certificate the poles can sit
// 0.03 apart, the float64 derivative of the answer then disagrees with the integrand by 5e-6 although the answer is
// exact (the error falls like delta^-6: 1e-8 at delta = 0.08, 2e-11 at 0.23). The certificate resolves such a
// float64 residual at 256 bits ("only a 256-bit pass replaces the float64 verdict"), which needs the function.
//
// THE FUNCTION. Principal branch, cut [1, +inf) (NIST Handbook 25.12.1, 25.12.2):
//
//	|z| <= rsBigPolylogRadius:       the defining series  sum_{n>=1} z^n / n^s            (25.12.1)
//	|z| >= 1/rsBigPolylogRadius:     the inversion formula. It is NIST 25.12.13 at an integer order s with
//	    z = e^(-2 pi i a'), Im a' > 0 (so |z| > 1), zeta(1-s, a') = -B_s(a')/s (25.11.14) and
//	    B_s(1-a') = (-1)^s B_s(a') (24.4.3), a = 1-a' = 1/2 + log(-z)/(2 pi i), 0 < Re a <= 1:
//	    Li_s(z) = (-1)^(s-1) Li_s(1/z) - (2 pi i)^s / s! * B_s(1/2 + log(-z)/(2 pi i)),
//	where log is the principal logarithm and B_s the Bernoulli polynomial; for s = 2 this is
//	Li_2(z) + Li_2(1/z) = -pi^2/6 - log(-z)^2/2 (NIST 25.12.4).
//	order 1: -log(1-z) (25.12.2);  order 0: z/(1-z).
//
// A point with 1/R < |z| < R (near the unit circle, where the series would need too many terms) is NOT evaluated:
// the caller reads that as "256-bit evaluation unavailable", never as a mismatch. The derivative of Li_s is
// Li_(s-1)(z)/z (25.12.1 differentiated), exact in the same arithmetic, so the value is never lifted from
// complex128 and a coefficient times Li_s adds no lift sensitivity.

import (
	"math/big"

	"ferratica/ast"
)

const (
	// Cost guard, not a mathematical limit (CLAUDE.md §7 override, Ferratica-um4m5): the series and the
	// inversion formula below hold for every integer order s >= 2, and rsBigBernoulliPoly(s) is exact for every
	// s. The bound keeps an order typed by a user (polylog(10^6, x)) from costing O(s^2) exact rationals and
	// s multiplications per series term. An order above it is "256-bit evaluation unavailable", never a
	// mismatch. It was 8 until the degree-8 tangent moments x^8*tan(c+d*x), whose answers reach Li_9 with
	// coefficients 8!/d^9, could not be rechecked (RUBI 4.3.11 rows 46, 51, 56). The correct version has no
	// bound and meters the work instead.
	rsBigPolylogMaxOrder = 64
	// |z| bound of the direct series: 0.99 needs about 17,000 terms at 256 bits.
	rsBigPolylogRadiusNum, rsBigPolylogRadiusDen = 99, 100
	rsBigPolylogMaxTerms                         = 40000
)

// rsBigPolylogSeries is sum_{n>=1} z^n/n^s for |z| <= 0.99.
func rsBigPolylogSeries(s int, z rsBigComplex) (rsBigComplex, bool) {
	sum := rsBigZero()
	pow := rsBigOne()
	eps := rsBFloat().SetMantExp(rsBFloat().SetInt64(1), -(rsBigPrec + 12))
	for n := 1; n <= rsBigPolylogMaxTerms; n++ {
		pow = rsBigMul(pow, z)
		den := rsBFloat().SetInt64(1)
		for k := 0; k < s; k++ {
			den.Mul(den, rsBFloat().SetInt64(int64(n)))
		}
		term := rsBigScale(pow, rsBFloat().Quo(rsBFloat().SetInt64(1), den))
		sum = rsBigAdd(sum, term)
		if rsBigAbs(term).Cmp(eps) < 0 && n > 2 {
			return sum, true
		}
	}
	return rsBigComplex{}, false
}

// rsBigBernoulliPoly returns the coefficients c[k] of t^k in B_n(t), exactly (B_1 = -1/2).
func rsBigBernoulliPoly(n int) []*big.Rat {
	b := make([]*big.Rat, n+1)
	b[0] = big.NewRat(1, 1)
	for m := 1; m <= n; m++ {
		acc := new(big.Rat)
		for k := 0; k < m; k++ {
			c := new(big.Rat).SetInt(new(big.Int).Binomial(int64(m+1), int64(k)))
			acc.Add(acc, c.Mul(c, b[k]))
		}
		b[m] = acc.Neg(acc).Quo(acc, new(big.Rat).SetInt64(int64(m+1)))
	}
	coef := make([]*big.Rat, n+1)
	for k := 0; k <= n; k++ {
		c := new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(k)))
		coef[n-k] = c.Mul(c, b[k])
	}
	return coef
}

// rsBigPolylogInversion is the Bernoulli-polynomial term -(2 pi i)^s/s! * B_s(1/2 + log(-z)/(2 pi i)).
func (env *rsBigEnv) rsBigPolylogInversion(s int, z rsBigComplex) (rsBigComplex, bool) {
	lg, ok := env.bigLog(rsBigNeg(z))
	if !ok {
		return rsBigComplex{}, false
	}
	twoPi := rsBFloat().Mul(rsTransConsts().pi, rsBFloat().SetInt64(2))
	twoPiI := rsBigComplex{rsBFloat(), twoPi}
	t, ok := rsBigDiv(lg, twoPiI)
	if !ok {
		return rsBigComplex{}, false
	}
	t = rsBigAdd(t, rsBigReal(rsBFloat().SetFloat64(0.5)))
	coef := rsBigBernoulliPoly(s)
	poly := rsBigZero()
	for k := s; k >= 0; k-- { // Horner
		poly = rsBigMul(poly, t)
		poly = rsBigAdd(poly, rsBigReal(rsBFloat().SetRat(coef[k])))
	}
	pre, ok := rsBigPowInt(twoPiI, s)
	if !ok {
		return rsBigComplex{}, false
	}
	fact := rsBFloat().SetInt64(1)
	for k := 2; k <= s; k++ {
		fact.Mul(fact, rsBFloat().SetInt64(int64(k)))
	}
	pre = rsBigScale(pre, rsBFloat().Quo(rsBFloat().SetInt64(-1), fact))
	return rsBigMul(pre, poly), true
}

// rsBigPolylogInRadius reports |z|^2 <= (num/den)^2 (inside) and |z|^2 >= (den/num)^2 (outside).
func rsBigPolylogRegion(z rsBigComplex) (inside, outside bool) {
	a2 := rsBigAbs2(z)
	r := rsBFloat().Quo(rsBFloat().SetInt64(rsBigPolylogRadiusNum), rsBFloat().SetInt64(rsBigPolylogRadiusDen))
	r2 := rsBFloat().Mul(r, r)
	inside = a2.Cmp(r2) <= 0
	outside = !inside && rsBFloat().Mul(a2, r2).Cmp(rsBFloat().SetInt64(1)) >= 0
	return inside, outside
}

// bigPolylog is Li_s(z) at 256 bits; ok=false for an order outside 0..rsBigPolylogMaxOrder, z = 0 handled as 0,
// z = 1 and points near the unit circle declined.
func (env *rsBigEnv) bigPolylog(s int, z rsBigComplex) (rsBigComplex, bool) {
	if s < 0 || s > rsBigPolylogMaxOrder {
		return rsBigComplex{}, false
	}
	if z.isZero() {
		return rsBigZero(), true
	}
	oneMinus := rsBigSub(rsBigOne(), z)
	switch s {
	case 0:
		return rsBigDiv(z, oneMinus)
	case 1:
		lg, ok := env.bigLog(oneMinus)
		return rsBigNeg(lg), ok
	}
	inside, outside := rsBigPolylogRegion(z)
	switch {
	case inside:
		return rsBigPolylogSeries(s, z)
	case outside:
		inv, ok := rsBigDiv(rsBigOne(), z)
		if !ok {
			return rsBigComplex{}, false
		}
		base, ok := rsBigPolylogSeries(s, inv)
		if !ok {
			return rsBigComplex{}, false
		}
		if s%2 == 0 {
			base = rsBigNeg(base)
		}
		bern, ok := env.rsBigPolylogInversion(s, z)
		if !ok {
			return rsBigComplex{}, false
		}
		return rsBigAdd(base, bern), true
	}
	return rsBigComplex{}, false
}

// evalPolylog is polylog(s, z) with a constant integer order: value and the exact derivative Li_(s-1)(z)*z'/z
// (order 1: z'/(1-z); order 0: z'/(1-z)^2).
func (env *rsBigEnv) evalPolylog(n *ast.CallExpr) (rsBigDual, bool) {
	order, ok := env.eval(n.Args[0])
	if !ok || !order.d.isZero() {
		return rsBigDual{}, false
	}
	oc, ok := order.v.c128()
	if !ok || imag(oc) != 0 || real(oc) != float64(int(real(oc))) {
		return rsBigDual{}, false
	}
	s := int(real(oc))
	z, ok := env.eval(n.Args[1])
	if !ok {
		return rsBigDual{}, false
	}
	value, ok := env.bigPolylog(s, z.v)
	if !ok {
		return rsBigDual{}, false
	}
	if z.d.isZero() {
		return rsBigDual{value, rsBigZero()}, true
	}
	oneMinus := rsBigSub(rsBigOne(), z.v)
	var factor rsBigComplex
	switch {
	case s == 0:
		factor, ok = rsBigDiv(rsBigOne(), rsBigMul(oneMinus, oneMinus))
	case s == 1:
		factor, ok = rsBigDiv(rsBigOne(), oneMinus)
	default:
		if z.v.isZero() {
			return rsBigDual{}, false
		}
		var lower rsBigComplex
		if lower, ok = env.bigPolylog(s-1, z.v); ok {
			factor, ok = rsBigDiv(lower, z.v)
		}
	}
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{value, rsBigMul(factor, z.d)}, true
}

// evalClausen2 is Clausen's Cl_2 at 256 bits, in the continuation of cdClausen2Of (Ferratica-lowhx):
//
//	Cl_2(theta) = (Li_2(e^(i theta)) - Li_2(e^(-i theta))) / (2i),  D Cl_2 = -(log(1 - e^(i theta)) + log(1 - e^(-i theta)))/2
//
// (NIST Handbook 25.12.7 and 25.12.9: on the real line Cl_2 = Im Li_2(e^(i theta)) and D Cl_2 = -ln|2 sin(theta/2)|).
// Both Li_2 values come from bigPolylog, so nothing is lifted from complex128. A theta with e^(+-i theta) near the
// unit circle (|Im theta| < about 0.01) is outside bigPolylog's range and declines: "256-bit evaluation
// unavailable", never a mismatch.
func (env *rsBigEnv) evalClausen2(a rsBigDual) (rsBigDual, bool) {
	iTheta := rsBigMul(rsBigComplex{rsBFloat(), rsBFloat().SetInt64(1)}, a.v)
	e1, ok := env.bigExp(iTheta)
	if !ok {
		return rsBigDual{}, false
	}
	e2, ok := env.bigExp(rsBigNeg(iTheta))
	if !ok {
		return rsBigDual{}, false
	}
	l1, ok := env.bigPolylog(2, e1)
	if !ok {
		return rsBigDual{}, false
	}
	l2, ok := env.bigPolylog(2, e2)
	if !ok {
		return rsBigDual{}, false
	}
	twoI := rsBigComplex{rsBFloat(), rsBFloat().SetInt64(2)}
	value, ok := rsBigDiv(rsBigSub(l1, l2), twoI)
	if !ok {
		return rsBigDual{}, false
	}
	if a.d.isZero() {
		return rsBigDual{value, rsBigZero()}, true
	}
	g1, ok := env.bigLog(rsBigSub(rsBigOne(), e1))
	if !ok {
		return rsBigDual{}, false
	}
	g2, ok := env.bigLog(rsBigSub(rsBigOne(), e2))
	if !ok {
		return rsBigDual{}, false
	}
	slope := rsBigScale(rsBigAdd(g1, g2), rsBFloat().SetFloat64(-0.5))
	return rsBigDual{value, rsBigMul(slope, a.d)}, true
}
