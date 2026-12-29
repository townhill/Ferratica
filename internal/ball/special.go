package ball

import (
	"math"
	"math/big"
)

// Functions that are combinations of the ones in the other files: Airy, Struve and Clausen functions, the inverse error
// functions, the elliptic functions of Jacobi, and the orthogonal polynomials for any degree.

func bothReal(a ...Complex) bool {
	for _, z := range a {
		if !z.IsReal() {
			return false
		}
	}
	return true
}

func realIf(v Complex, real bool) Complex {
	if real {
		v.Im = Int(0)
	}
	return v
}

// smallDegree is the non-negative integer n, exactly, up to the size for which a polynomial is evaluated by its terms.
func smallDegree(n Complex) (int, bool) {
	if !n.IsReal() {
		return 0, false
	}
	k, ok := n.Re.smallInt()
	return k, ok && k >= 0 && k <= 1<<20
}

// ---- Airy functions ----

// airySeriesSize bounds |z| in the Maclaurin series of the Airy functions.
const airySeriesSize = 60

// AiryAi is Ai(z). All Airy functions are entire.
func (c Ctx) AiryAi(z Complex) Complex { return c.airy(z, false, false) }

// AiryBi is Bi(z).
func (c Ctx) AiryBi(z Complex) Complex { return c.airy(z, true, false) }

// AiryAiPrime is Ai'(z).
func (c Ctx) AiryAiPrime(z Complex) Complex { return c.airy(z, false, true) }

// AiryBiPrime is Bi'(z).
func (c Ctx) AiryBiPrime(z Complex) Complex { return c.airy(z, true, true) }

// airy is Ai, Bi or a derivative. With t = z^3/9,
//
//	f = 0F1(; 2/3; t),        g = z*0F1(; 4/3; t),        f' = z^2/2*0F1(; 5/3; t),   g' = 0F1(; 1/3; t),
//	Ai = c1*f - c2*g,         Bi = sqrt(3)*(c1*f + c2*g),
//
// with c1 = Ai(0) = 3^(-2/3)/Gamma(2/3) and c2 = -Ai'(0) = 3^(-1/3)/Gamma(1/3) (NIST 9.2.3-9.2.6, 9.4.1-9.4.4). For large
// |z| they are Bessel functions of zeta = 2/3*z^(3/2) (9.6.2-9.6.9): for Re z >= 0 of K and I at z, and otherwise of J
// at -z, both inside the sectors |ph| < 2*pi/3 where those formulas hold.
func (c Ctx) airy(z Complex, second, slope bool) Complex {
	real := z.IsReal()
	size := z.upper().float()
	third := func(w Ctx, n int64) Real { return w.divInt(Int(n), 3) }
	if size <= airySeriesSize {
		w := c.more(48 + 2*bitsPerE*2/3*math.Pow(size, 1.5))
		t := w.divReal(w.PowInt(z, 3), Int(9))
		series := func(n int64) Complex { return w.hyp(nil, []Complex{FromReal(third(w, n))}, t) }
		even, odd := FromInt(0), FromInt(0)
		if slope {
			even, odd = shiftC(w.Mul(w.Mul(z, z), series(5)), -1), series(1)
		} else {
			even, odd = series(2), w.Mul(z, series(4))
		}
		scale := func(n int64) Real { // 3^(-n/3)/Gamma(n/3)
			return w.mul(w.exp(w.mul(w.log(Int(3)), third(w, -n))), w.RGamma(FromReal(third(w, n))).Re)
		}
		even, odd = w.scale(even, scale(2)), w.scale(odd, scale(1))
		if second {
			return c.roundC(realIf(w.scale(w.Add(even, odd), w.sqrt(Int(3))), real))
		}
		return c.roundC(realIf(w.Sub(even, odd), real))
	}
	left := z.Re.mid.Sign() < 0
	if left {
		z = z.Neg()
	}
	if z.Re.lower().f == 0 && z.Re.upper().cmp(z.Im.lower()) > 0 {
		stop(Precision, "an argument is not known well enough")
	}
	w := c.more(48 + 1.5*math.Max(0, z.log2()))
	root := w.Sqrt(z)
	zeta := w.divReal(shiftC(w.Mul(z, root), 1), Int(3))
	n := int64(1)
	factor := root
	if slope {
		n, factor = 2, z
	}
	plus, minus := FromReal(third(w, n)), FromReal(third(w, -n))
	rootThree := w.sqrt(Int(3))
	var v Complex
	switch {
	case left:
		// Ai(-z) = sqrt(z)/3*(J_(1/3) + J_(-1/3)), Bi(-z) = sqrt(z/3)*(J_(-1/3) - J_(1/3)),
		// Ai'(-z) = z/3*(J_(2/3) - J_(-2/3)), Bi'(-z) = z/sqrt(3)*(J_(-2/3) + J_(2/3))
		a, b := w.BesselJ(plus, zeta), w.BesselJ(minus, zeta)
		switch {
		case !second && !slope:
			v = w.divReal(w.Add(a, b), Int(3))
		case second && !slope:
			v = w.divReal(w.Sub(b, a), rootThree)
		case !second:
			v = w.divReal(w.Sub(a, b), Int(3))
		default:
			v = w.divReal(w.Add(a, b), rootThree)
		}
	case second: // Bi = sqrt(z/3)*(I_(1/3) + I_(-1/3)), Bi' = z/sqrt(3)*(I_(2/3) + I_(-2/3))
		v = w.divReal(w.Add(w.BesselI(plus, zeta), w.BesselI(minus, zeta)), rootThree)
	default: // Ai = sqrt(z/3)/pi*K_(1/3), Ai' = -z/(pi*sqrt(3))*K_(2/3)
		v = w.divReal(w.BesselK(plus, zeta), w.mul(w.pi(), rootThree))
		if slope {
			v = v.Neg()
		}
	}
	return c.roundC(realIf(w.Mul(factor, v), real))
}

// ---- Struve's function ----

// StruveH is H_nu(z) = (z/2)^(nu+1)*sum_k (-1)^k*(z/2)^(2k)/(Gamma(k+3/2)*Gamma(k+nu+3/2)) (NIST 11.2.1), with the principal
// power.
func (c Ctx) StruveH(nu, z Complex) Complex {
	b := c.Add(nu, FromReal(Float(1.5)))
	if isPole(b) {
		// H_(-(n+1/2)) = (-1)^n*J_(n+1/2) (11.4.3), n = -nu - 1/2
		n, _ := b.Re.isInt()
		v := c.BesselJ(nu.Neg(), z)
		if n.Bit(0) == 0 { // nu + 3/2 = 1 - n
			v = v.Neg()
		}
		return v
	}
	size := entire(z)
	if z.IsZero() {
		s, known := c.add(nu.Re, Int(1)).sign()
		if known && s > 0 {
			return FromInt(0)
		}
		if !known {
			stop(Precision, "the sign of an order is not decided")
		}
		stop(Undefined, "Struve's function at its singularity 0")
	}
	c.checkBesselArgument(z)
	w := c.more(32 + 2*bitsPerE*size + math.Max(0, nu.log2()))
	b = w.Add(nu, FromReal(Float(1.5)))
	h := shiftC(z, -1)
	v := w.hyp([]Complex{FromInt(1)}, []Complex{FromReal(Float(1.5)), b}, w.Mul(h, h).Neg())
	v = w.Mul(v, w.Mul(w.RGamma(b), w.Pow(h, w.addInt(nu, 1))))
	return c.roundC(w.divReal(shiftC(v, 1), w.sqrt(w.pi()))) // 1/Gamma(3/2) = 2/sqrt(pi)
}

// ---- the functions of Clausen, and the integral of the arctangent ----

// Clausen2 is Cl_2(u) = sum_k sin(k*u)/k^2 (NIST 25.12.7) for a real u, and (Li_2(e^(iu)) - Li_2(e^(-iu)))/(2i) for the others,
// which is its continuation to the strips between the cuts Re u = 2*pi*k.
func (c Ctx) Clausen2(u Complex) Complex {
	if u.IsZero() {
		return u
	}
	w := c.more(32 + 2*math.Max(0, -u.log2()))
	two := FromInt(2)
	if u.IsReal() {
		return FromReal(c.round(w.Polylog(two, w.Exp(u.mulI())).Im))
	}
	above, below := w.Polylog(two, w.Exp(u.mulI())), w.Polylog(two, w.Exp(u.mulNegI()))
	return c.roundC(shiftC(w.Sub(above, below).mulNegI(), -1))
}

// ArctanIntegral is Ti_2(z) = int_0^z arctan(t)/t dt = (Li_2(i*z) - Li_2(-i*z))/(2i), with the cuts of arctan.
func (c Ctx) ArctanIntegral(z Complex) Complex {
	if z.IsZero() {
		return z
	}
	w := c.more(32)
	two := FromInt(2)
	if z.IsReal() {
		return FromReal(c.round(w.Polylog(two, z.mulI()).Im))
	}
	return c.roundC(shiftC(w.Sub(w.Polylog(two, z.mulI()), w.Polylog(two, z.mulNegI())).mulNegI(), -1))
}

// ---- the inverse error functions ----

// ErfInv is the number y with erf(y) = x, for -1 < x < 1.
func (c Ctx) ErfInv(x Complex) Complex {
	if x.IsZero() {
		return x
	}
	c.checkInverseErf(x)
	size := absBall(x.Re)
	if size.upper().cmp(pow2(-2)) > 0 {
		w := c.more(32)
		y := w.erfcRoot(w.sub(Int(1), size))
		if x.Re.mid.Sign() < 0 {
			y = y.neg()
		}
		return FromReal(c.round(y))
	}
	w := c.more(32)
	start := Float(math.Erfinv(x.Re.approx()))
	if x.log2() < -500 {
		start = w.mul(Real{mid: x.Re.mid}, shift(w.sqrt(w.pi()), -1))
	}
	return FromReal(c.round(w.erfRoot(x.Re, start, func(y Real) Real { return w.Erf(FromReal(y)).Re }, false)))
}

// ErfcInv is the number y with erfc(y) = x, for 0 < x < 2.
func (c Ctx) ErfcInv(x Complex) Complex {
	w := c.more(32)
	rest := FromReal(w.sub(Int(1), x.Re))
	rest.Im = x.Im
	if x.IsReal() && x.Re.upper().cmp(pow2(-1)) < 0 {
		sign, known := x.Re.sign()
		if !known {
			stop(Precision, "an argument cannot be told from 0")
		}
		if sign > 0 {
			return FromReal(c.round(w.erfcRoot(x.Re)))
		}
	}
	return c.roundC(w.ErfInv(rest))
}

func (c Ctx) checkInverseErf(x Complex) {
	if !x.IsReal() {
		if x.Im.HasZero() {
			stop(Precision, "whether an argument is real is not decided")
		}
		stop(Unsupported, "an inverse error function of a number that is not real")
	}
	sign, known := c.sub(Int(1), absBall(x.Re)).sign()
	switch {
	case !known:
		stop(Precision, "an argument cannot be told from the end of the range of an error function")
	case sign <= 0:
		stop(Undefined, "an inverse error function outside the range of the error function")
	}
}

// erfcRoot is the y > 0 with erfc(y) = t, for 0 < t < 1.
func (c Ctx) erfcRoot(t Real) Real {
	if s, known := t.sign(); !known || s < 0 {
		stop(Precision, "an argument cannot be told from the end of the range of an error function")
	}
	var start Real
	if x := t.approx(); x > 1e-8 { // math.Erfcinv(x) is math.Erfinv(1-x)
		start = Float(math.Erfcinv(x))
	} else {
		// erfc(y) ~ e^(-y^2)/(y*sqrt(pi))
		low := Ctx{64, c.work}
		l := -low.log(Real{mid: t.mid}).approx()
		y := math.Sqrt(l)
		for range 40 {
			y = math.Sqrt(l - math.Log(y*math.Sqrt(math.Pi)))
		}
		start = Float(y)
	}
	return c.erfRoot(t, start, func(y Real) Real { return c.Erfc(FromReal(y)).Re }, true)
}

// erfRoot solves f(y) = x for f = erf or erfc by Newton's iteration from start, and proves the root: f is monotonic, so
// v - (f(v)-x)/f'(B) holds it when that lies inside the ball B around v (the interval form of Newton's method).
func (c Ctx) erfRoot(x, start Real, f func(Real) Real, falling bool) Real {
	slope := func(y Real) Real {
		d := c.div(shift(c.exp(c.mul(y, y).neg()), 1), c.sqrt(c.pi()))
		if falling {
			return d.neg()
		}
		return d
	}
	v := start
	target := Real{mid: x.mid}
	for range 2*bitsOf(int(c.Prec)) + 8 {
		step := c.div(c.sub(f(v), target), slope(v))
		v = Real{mid: c.sub(v, step).mid}
		if step.upper().log2() < midMag(v.mid).log2()-float64(c.Prec)*0.9 {
			break
		}
	}
	gap := c.sub(f(v), x)
	step := c.div(gap, slope(v))
	b := v.widen(step.upper().mul(pow2(2)).add(pow2(int(midMag(v.mid).log2()) - int(c.Prec))))
	next := c.sub(v, c.div(gap, slope(b)))
	if !inside(next, b) {
		stop(Precision, "an inverse error function is not enclosed")
	}
	return next
}

// ---- the elliptic functions of Jacobi ----

// Jacobi is sn, cn and dn of (u | m), m = k^2, by the theta functions (NIST 22.2.4-22.2.6): with the nome
// q = e^(-pi*K(1-m)/K(m)) and s = pi*u/(2*K(m)),
//
//	sn = t3(0)*t1(s)/(t2(0)*t4(s)),   cn = t4(0)*t2(s)/(t2(0)*t4(s)),   dn = t4(0)*t3(s)/(t3(0)*t4(s)).
//
// They are single-valued in m, so either side of the cuts of K gives the value. The common factor 2*q^(1/4) of t1 and t2
// cancels.
func (c Ctx) Jacobi(u, m Complex) (sn, cn, dn Complex) {
	real := bothReal(u, m)
	switch {
	case m.IsZero():
		return c.Sin(u), c.Cos(u), FromInt(1)
	case c.Sub(m, FromInt(1)).IsZero():
		sech := c.invC(c.Cosh(u))
		return c.Tanh(u), sech, sech
	}
	w := c.more(48 + math.Max(0, u.log2()))
	k := w.EllipticF(EllipticArgs{T: FromInt(1), M: m})
	other := w.EllipticF(EllipticArgs{T: FromInt(1), M: w.Sub(FromInt(1), m)})
	q := w.Exp(w.scale(w.Div(other, k), w.pi().neg()))
	if real && m.Re.mid.Sign() < 0 || real && m.Re.upper().cmp(pow2(0)) <= 0 {
		q.Im = Int(0) // K(m) is real, and K(1-m) - i*K(m)*(0 or 1)
	}
	angle := w.Div(w.scale(u, w.pi()), shiftC(k, 1))
	if q.upper().cmp(Mag{0.999, 0}) > 0 {
		stop(Limit, "a parameter too close to 1")
	}
	// the terms at s grow at first by e^(2n|Im s|)
	y := angle.Im.upper().float()
	if y > maxSeriesSize {
		stop(Limit, "the argument is too large")
	}
	growth := y * y / math.Max(1e-6, -q.upper().log2()/bitsPerE)
	w = w.more(bitsPerE * 2 * growth)
	t1, t2, t3, t4 := w.thetas(q, angle)
	_, z2, z3, z4 := w.thetas(q, FromInt(0))
	sn = w.Div(w.Mul(z3, t1), w.Mul(z2, t4))
	cn = w.Div(w.Mul(z4, t2), w.Mul(z2, t4))
	dn = w.Div(w.Mul(z4, t3), w.Mul(z3, t4))
	if m.IsReal() && u.Re.IsZero() { // sn is odd and cn, dn are even in u, and all are real for real u
		sn.Re, cn.Im, dn.Im = Int(0), Int(0), Int(0)
	}
	return c.roundC(realIf(sn, real)), c.roundC(realIf(cn, real)), c.roundC(realIf(dn, real))
}

// thetas are t1/(2*q^(1/4)), t2/(2*q^(1/4)), t3 and t4 at s (NIST 20.2.1-20.2.4):
//
//	sum_n (-1)^n*q^(n(n+1))*sin((2n+1)s),  sum_n q^(n(n+1))*cos((2n+1)s),  1 + 2*sum_(n>=1) (+-1)^n*q^(n^2)*cos(2ns).
//
// |sin(ks)|, |cos(ks)| <= e^(k|Im s|), so with Q = |q| and E = e^|Im s| the terms are at most Q^(n(n+1))*E^(2n+1) and
// 2*Q^(n^2)*E^(2n). Their ratios Q^(2n+2)*E^2 and Q^(2n+1)*E^2 fall with n, and once they are below 1/2 the rest is at most
// the last term.
func (c Ctx) thetas(q, s Complex) (t1, t2, t3, t4 Complex) {
	real := bothReal(q, s)
	size := q.upper()
	step := magExp(s.Im.upper().float() * upward) // E
	e2 := step.mul(step)
	square := c.Mul(q, q)
	t1, t2 = c.Sin(s), c.Cos(s)
	t3, t4 = FromInt(1), FromInt(1)
	pronic, perfect := FromInt(1), FromInt(1) // q^(n(n+1)), q^(n^2)
	odd, even := q, square                    // q^(2n+1), q^(2n+2)
	pronicBound, perfectBound := step, pow2(1)
	oddBound := size
	for n := int64(1); ; n++ {
		c.tick(40)
		perfect = c.Mul(perfect, odd)
		pronic = c.Mul(pronic, even)
		perfectBound = perfectBound.mul(oddBound).mul(e2)
		pronicBound = pronicBound.mul(oddBound).mul(size).mul(e2)
		cos := shiftC(c.Mul(perfect, c.Cos(c.scaleInt(s, 2*n))), 1)
		sinOdd, cosOdd := c.sinCosC(c.scaleInt(s, 2*n+1))
		t2 = c.Add(t2, c.Mul(pronic, cosOdd))
		t3 = c.Add(t3, cos)
		alternating := c.Mul(pronic, sinOdd)
		if n%2 == 1 {
			cos, alternating = cos.Neg(), alternating.Neg()
		}
		t1, t4 = c.Add(t1, alternating), c.Add(t4, cos)
		odd, even = c.Mul(odd, square), c.Mul(even, square)
		oddBound = oddBound.mul(size).mul(size) // Q^(2n+1)
		if ratio := oddBound.mul(e2); ratio.cmp(pow2(-1)) < 0 && magMax(perfectBound, pronicBound).log2() < -float64(c.Prec) {
			return t1.widenLike(pronicBound, real), t2.widenLike(pronicBound, real),
				t3.widenLike(perfectBound, real), t4.widenLike(perfectBound, real)
		}
	}
}

// JacobiSN is sn(u | m).
func (c Ctx) JacobiSN(u, m Complex) Complex { v, _, _ := c.Jacobi(u, m); return v }

// JacobiCN is cn(u | m).
func (c Ctx) JacobiCN(u, m Complex) Complex { _, v, _ := c.Jacobi(u, m); return v }

// JacobiDN is dn(u | m).
func (c Ctx) JacobiDN(u, m Complex) Complex { _, _, v := c.Jacobi(u, m); return v }

// ---- the gamma function's relatives ----

// Harmonic is the harmonic number H_z = psi(z+1) + EulerGamma (NIST 5.4.14).
func (c Ctx) Harmonic(z Complex) Complex {
	if n, ok := smallDegree(z); ok && n <= 1<<14 {
		sum := new(big.Rat)
		if n <= 256 {
			for k := 1; k <= n; k++ {
				sum.Add(sum, big.NewRat(1, int64(k)))
			}
			return FromReal(c.Rat(sum))
		}
	}
	w := c.more(16 + 2*math.Max(0, -z.log2()))
	return c.roundC(w.Add(w.Digamma(w.addInt(z, 1)), FromReal(w.EulerGamma())))
}

// Beta is Gamma(a)*Gamma(b)/Gamma(a+b) (NIST 5.12.1).
func (c Ctx) Beta(a, b Complex) Complex {
	w := c.more(24)
	return c.roundC(w.Mul(w.Mul(w.Gamma(a), w.Gamma(b)), w.RGamma(w.Add(a, b))))
}

// ---- orthogonal polynomials, for any degree ----

// binomialRising is Gamma(a+n)/(Gamma(a)*n!), the value (a)_n/n! that scales a polynomial of degree n.
func (c Ctx) binomialRising(a, n Complex) Complex {
	if k, ok := smallDegree(n); ok {
		return c.divReal(c.rising(a, k), c.factorial(k))
	}
	return c.Mul(c.Mul(c.Gamma(c.Add(a, n)), c.RGamma(a)), c.RGamma(c.addInt(n, 1)))
}

// atOne is 2F1(-n, b; d; (1-z)/2), the form of the polynomials that are orthogonal on [-1, 1].
func (c Ctx) atOne(n, b, d, z Complex) Complex {
	return c.Hypergeometric([]Complex{n.Neg(), b}, []Complex{d}, shiftC(c.Sub(FromInt(1), z), -1))
}

func (c Ctx) orthogonal(degree Complex, z Complex, real bool, f func(w Ctx) Complex) Complex {
	n := 0.0
	if k, ok := smallDegree(degree); ok {
		n = float64(k) // the terms of the sum are at most about (3+2|z|)^n
	}
	w := c.more(32 + 2*math.Max(0, degree.log2()) + n*math.Min(4, math.Log2(3+2*z.upper().float())))
	v := f(w)
	if _, polynomial := smallDegree(degree); polynomial {
		v = realIf(v, real)
	}
	return c.roundC(v)
}

// LegendreP is P_n(z) = 2F1(-n, n+1; 1; (1-z)/2) (NIST 14.3.6 for mu = 0), cut along (-inf, -1] unless n is an integer.
func (c Ctx) LegendreP(n, z Complex) Complex {
	return c.orthogonal(n, z, z.IsReal(), func(w Ctx) Complex { return w.atOne(n, w.addInt(n, 1), FromInt(1), z) })
}

// ChebyshevT is T_n(z) = 2F1(-n, n; 1/2; (1-z)/2) (NIST 18.5.7 with 18.7.3).
func (c Ctx) ChebyshevT(n, z Complex) Complex {
	return c.orthogonal(n, z, z.IsReal(), func(w Ctx) Complex { return w.atOne(n, n, half(), z) })
}

// ChebyshevU is U_n(z) = (n+1)*2F1(-n, n+2; 3/2; (1-z)/2) (NIST 18.5.7 with 18.7.4).
func (c Ctx) ChebyshevU(n, z Complex) Complex {
	return c.orthogonal(n, z, z.IsReal(), func(w Ctx) Complex {
		return w.Mul(w.addInt(n, 1), w.atOne(n, w.addInt(n, 2), FromReal(Float(1.5)), z))
	})
}

// GegenbauerC is C_n^(a)(z) = (2a)_n/n!*2F1(-n, n+2a; a+1/2; (1-z)/2) (NIST 18.5.9).
func (c Ctx) GegenbauerC(n, a, z Complex) Complex {
	return c.orthogonal(n, z, bothReal(a, z), func(w Ctx) Complex {
		twice := shiftC(a, 1)
		return w.Mul(w.binomialRising(twice, n), w.atOne(n, w.Add(n, twice), w.Add(a, half()), z))
	})
}

// JacobiP is P_n^(a,b)(z) = (a+1)_n/n!*2F1(-n, n+a+b+1; a+1; (1-z)/2) (NIST 18.5.7).
func (c Ctx) JacobiP(n, a, b, z Complex) Complex {
	return c.orthogonal(n, z, bothReal(a, b, z), func(w Ctx) Complex {
		first := w.addInt(a, 1)
		return w.Mul(w.binomialRising(first, n), w.atOne(n, w.Add(n, w.Add(first, b)), first, z))
	})
}

// LaguerreL is L_n^(a)(z) = (a+1)_n/n!*1F1(-n; a+1; z) (NIST 18.5.12).
func (c Ctx) LaguerreL(n, a, z Complex) Complex {
	return c.orthogonal(n, z, bothReal(a, z), func(w Ctx) Complex {
		first := w.addInt(a, 1)
		return w.Mul(w.binomialRising(first, n), w.Hypergeometric([]Complex{n.Neg()}, []Complex{first}, z))
	})
}

// HermiteH is H_n(z) = 2^n*sqrt(pi)*(1F1(-n/2; 1/2; z^2)/Gamma((1-n)/2) - 2z*1F1((1-n)/2; 3/2; z^2)/Gamma(-n/2)), from
// H_n(z) = 2^n*U(-n/2, 1/2, z^2) (NIST 18.7.19, 12.7.14) and 13.2.42. It is entire in z.
func (c Ctx) HermiteH(n, z Complex) Complex {
	extra := 0.0
	if _, ok := smallDegree(n); !ok {
		extra = 2 * bitsPerE * z.upper().float() * z.upper().float() // H_n decays where both parts grow like e^(z^2)
	}
	return c.orthogonal(n, z, bothReal(n, z), func(w Ctx) Complex {
		w = w.more(extra)
		square := w.Mul(z, z)
		a := shiftC(n.Neg(), -1)
		b := shiftC(w.Sub(FromInt(1), n), -1)
		sum := FromInt(0)
		if r := w.RGamma(b); !r.IsZero() {
			sum = w.Mul(r, w.Hypergeometric([]Complex{a}, []Complex{half()}, square))
		}
		if r := w.RGamma(a); !r.IsZero() {
			odd := w.Mul(r, w.Hypergeometric([]Complex{b}, []Complex{FromReal(Float(1.5))}, square))
			sum = w.Sub(sum, shiftC(w.Mul(z, odd), 1))
		}
		return w.scale(w.Mul(w.Pow(FromInt(2), n), sum), w.sqrt(w.pi()))
	})
}
