package f64eval

import (
	"math"
	"sync"
)

// Special functions of a complex argument: gamma and its logarithm, zeta, the error functions, and the Bessel
// functions J and I of an integer order. The equation numbers are those of the NIST Handbook. A kernel gives
// lostValue where it has no accuracy, and evalf evaluates that call. The measured accuracy is in accuracy.go.

// ---- gamma ----

// stirlingFrom is the size from which Stirling's series is used, and stirlingTerms are its terms: the first one left
// out is below 1e-17 for Re z >= 0.
const (
	stirlingFrom  = 13
	stirlingTerms = 10
)

// stirlingLogGamma is ln Gamma(z) by (5.11.1), for Re z >= 0 and |z| >= stirlingFrom.
func stirlingLogGamma(z complex128) complex128 {
	t := tables()
	w := quotient(1, z)
	w2 := product(w, w)
	sum := complex(0, 0)
	for k := stirlingTerms; k >= 1; k-- {
		sum = product(sum, w2) + complex(t.bernoulli[k]/float64(2*k*(2*k-1)), 0)
	}
	l := complexLog(z)
	x, y := real(z)-0.5, imag(z)
	re := productDifference(x, real(l), y, imag(l)) - real(z)
	im := productDifference(x, imag(l), -y, real(l)) - y
	return complex(re+0.5*math.Log(2*math.Pi), im) + product(sum, w)
}

// shiftedGamma is a = z+n of size stirlingFrom or more, the product z(z+1)...(a-1), and the sum of the arguments of
// its factors, for Re z >= 0: Gamma(z) = Gamma(a)/product (5.5.1).
func shiftedGamma(z complex128) (a, factors complex128, angle float64) {
	a, factors = z, 1
	for size1(a) < stirlingFrom*math.Sqrt2 {
		factors = product(factors, a)
		angle += argument(a)
		a += 1
	}
	return a, factors, angle
}

// fromInteger is z less the nearest integer n, exactly, and whether n is odd.
func fromInteger(z complex128) (rest complex128, odd bool) {
	n := math.Round(real(z))
	return complex(real(z)-n, imag(z)), math.Mod(n, 2) != 0
}

// oneMinusTurn is 1 - e^(2 pi i z) for Im z >= 0, also next to an integer z.
func oneMinusTurn(z complex128) complex128 {
	rest, _ := fromInteger(z)
	x, y := 2*math.Pi*real(rest), -2*math.Pi*imag(rest)
	half := Sin(0.5 * x)
	size := math.Expm1(y) // e^y cos x - 1 = expm1(y) cos x - 2 sin(x/2)^2
	return complex(-(size*Cos(x) - 2*half*half), -math.Exp(y)*Sin(x))
}

// complexLogGamma is the principal ln Gamma, real for z > 0, with the cut z < 0 and its value from above. Left of
// the imaginary axis (5.5.3) gives, with sin(pi z) = (i/2) e^(-i pi z) (1 - e^(2 pi i z)) for Im z >= 0,
//
//	ln Gamma(z) = ln(2 pi) + i pi (z - 1/2) - ln(1 - e^(2 pi i z)) - ln Gamma(1-z),
//
// where the logarithm is principal: both sides are analytic for Im z > 0, and equal at z = 1/2 + 0i.
func complexLogGamma(z complex128) complex128 {
	if !(size1(z) < 1e300) {
		return lostValue
	}
	if real(z) < 0 {
		if imag(z) < 0 {
			v := complexLogGamma(complex(real(z), -imag(z)))
			if !isFinite(v) {
				return v
			}
			return complex(real(v), -imag(v))
		}
		if z == complex(math.Round(real(z)), 0) {
			return lostValue
		}
		turn := complexLog(oneMinusTurn(z))
		other := complexLogGamma(1 - z)
		if !isFinite(turn) || !isFinite(other) {
			return lostValue
		}
		return number(math.Log(2*math.Pi)-math.Pi*imag(z)-real(turn)-real(other),
			math.Pi*(real(z)-0.5)-imag(turn)-imag(other))
	}
	if z == 0 {
		return lostValue
	}
	a, factors, angle := shiftedGamma(z)
	v := stirlingLogGamma(a)
	return number(real(v)-logAbs(factors), imag(v)-angle)
}

// mostTurns bounds the size of an exponent whose imaginary part is still known to 1e-12.
const mostTurns = 4000

// complexGamma is Gamma(z): e^(ln Gamma) to the right, and (5.5.3) to the left of Re z = 1/2.
func complexGamma(z complex128) complex128 {
	if !(size1(z) < 1e300) {
		return lostValue
	}
	if real(z) >= 0.5 || real(z) >= 0 && math.Abs(imag(z)) >= 0.5 {
		a, factors, _ := shiftedGamma(z)
		l := stirlingLogGamma(a)
		if real(l) < -760 {
			return 0
		}
		if size1(l) > mostTurns {
			return lostValue
		}
		return quotient(complexExp(l), factors)
	}
	rest, odd := fromInteger(z)
	if rest == 0 {
		return lostValue
	}
	if math.Abs(imag(z)) < 20 && real(z) > -100 {
		s := product(complexSin(complex(math.Pi*real(rest), math.Pi*imag(rest))), complexGamma(1-z))
		if odd {
			s = -s
		}
		return quotient(math.Pi, s)
	}
	l := complexLogGamma(z)
	switch {
	case real(l) < -760:
		return 0
	case size1(l) > mostTurns:
		return lostValue
	}
	return complexExp(l)
}

// complexFactorial is Gamma(z+1), as z Gamma(z) away from 0, where that avoids the rounding of z+1 next to a pole.
func complexFactorial(z complex128) complex128 {
	if size1(z) < 0.5 || real(z) > 0 {
		return complexGamma(z + 1)
	}
	v := complexGamma(z)
	if !isFinite(v) || v == 0 {
		return lostValue
	}
	return product(z, v)
}

// ---- zeta ----

// zetaMost bounds |Im s|, beyond which the sum is left to evalf.
const zetaMost = 5000

// logIntegers are ln n for the sums of zeta.
var logIntegers = sync.OnceValue(func() []float64 {
	out := make([]float64, zetaMost+50)
	for n := 1; n < len(out); n++ {
		out[n] = math.Log(float64(n))
	}
	return out
})

// complexZeta is the Riemann zeta function: the Euler-Maclaurin formula (25.2.9), and the reflection (25.4.2) left
// of the imaginary axis.
func complexZeta(s complex128) complex128 {
	x, y := real(s), imag(s)
	if s == 1 || math.Abs(y) > zetaMost || x < -1e5 {
		return lostValue
	}
	if x > 60 {
		if y == 0 {
			return complex(1+math.Exp2(-x), 0)
		}
		return 1 + polar(math.Exp2(-x), -y*math.Ln2)
	}
	if x >= 0 || x >= -0.5 && math.Abs(y) < 10 {
		return zetaSum(s)
	}
	// 2 (2 pi)^(s-1) sin(pi s/2) Gamma(1-s) zeta(1-s), with the exponentials together.
	other := zetaSum2(1 - s)
	if !isFinite(other) {
		return lostValue
	}
	exponent := complexLogGamma(1 - s)
	exponent += complex((x-1)*math.Log(2*math.Pi), y*math.Log(2*math.Pi))
	var sine complex128
	if math.Abs(y) < 20 {
		quarter := math.Round(x)
		rest := complex(0.5*math.Pi*(x-quarter), 0.5*math.Pi*y)
		switch int(math.Mod(quarter, 4)+4) & 3 {
		case 0:
			sine = complexSin(rest)
		case 1:
			sine = complexCos(rest)
		case 2:
			sine = -complexSin(rest)
		case 3:
			sine = -complexCos(rest)
		}
	} else {
		// sin w = ±(i/2) e^(∓iw) for Im w >= 10, where the other exponential is below 1e-27 of that.
		up := math.Copysign(1, y)
		exponent += complex(up*0.5*math.Pi*y, -up*0.5*math.Pi*math.Mod(x, 4))
		sine = complex(0, up*0.5)
	}
	if sine == 0 {
		return 0
	}
	if size1(exponent) > 50*mostTurns {
		return lostValue
	}
	return product(product(2*sine, other), complexExp(exponent))
}

// zetaSum2 is zeta(s) for Re s > 1.
func zetaSum2(s complex128) complex128 {
	if real(s) > 60 {
		return complexZeta(s)
	}
	return zetaSum(s)
}

// zetaSum is (25.2.9), with N such that the ratio of the terms of its sum, about (|s|+2k)^2/(2 pi N)^2, stays
// below 1/4.
func zetaSum(s complex128) complex128 {
	t := tables()
	logs := logIntegers()
	n := int(20 + 0.6*math.Abs(imag(s)) + 0.2*math.Abs(real(s)))
	x, y := real(s), imag(s)
	term := func(k int) complex128 {
		size := math.Exp(-x * logs[k])
		if y == 0 {
			return complex(size, 0)
		}
		sin, cos := math.Sincos(y * logs[k])
		return complex(size*cos, -size*sin)
	}
	sum := complex(0, 0)
	for k := n - 1; k >= 1; k-- {
		sum += term(k)
	}
	power := term(n)
	N := float64(n)
	tail := quotient(power*complex(N, 0), s-1) + 0.5*power
	next := product(s, power) / complex(N, 0) // (s)_(2k-1) N^(1-s-2k)
	for k := 1; k <= bernoulliMax; k++ {
		piece := complex(t.bernFact[k], 0) * next
		tail += piece
		if size1(piece) < 1e-18*size1(tail) {
			break
		}
		m := s + complex(float64(2*k), 0)
		next = product(next, product(m-1, m)) / complex(N*N, 0)
	}
	return sum + tail
}

// ---- error functions ----

// expMinusSquare is e^(-z^2-less), with z^2 in two float64 numbers for each part.
func expMinusSquare(z complex128, less float64) complex128 {
	x, y := real(z), imag(z)
	p, pe := twoProd(x, x)
	q, qe := twoProd(y, y)
	re, e := twoSum(q, -p)
	re, e = twoSum(re, e+(qe-pe))
	im, f := twoProd(-2*x, y)
	if !finite(re) || !finite(im) {
		return lostValue
	}
	v := complexExp(complex(re-less, im))
	if !isFinite(v) {
		return v
	}
	return v + product(v, complex(e, f))
}

// erfcRight is erfc z for Re z >= 0 and |z| >= 1: the trapezoidal rule (7.22(i)) for (7.7.2), which reads
//
//	erfc z = (z/pi) e^(-z^2) int e^(-t^2)/(t^2 + z^2) dt.
//
// For the nodes nh the rule exceeds the integral by the residues at t = ±iz, together 2/(e^(2 pi z/h) - 1), and for
// the nodes (n+1/2)h by -2/(e^(2 pi z/h) + 1), when Re z < pi/h, and besides by e^(-(pi/h)^2) of it, below 1e-17
// for h = 1/2. Of the two sets of nodes the one that is farther from iz is taken.
func erfcRight(z complex128) complex128 {
	const h = 0.5
	// The factor e^(-z^2) may be beyond float64 where erfc z, smaller by about |z|, is not.
	less := 0.0
	if y := math.Abs(imag(z)); y > 25 && y > real(z) {
		less = 40
	}
	outer := expMinusSquare(z, less)
	if size1(z) > 1e150 || isLost(outer) || outer == overflow && size1(z) > 1e15 {
		return lostValue
	}
	offset := math.Abs(imag(z))/h - math.Floor(math.Abs(imag(z))/h)
	whole := offset > 0.25 && offset < 0.75
	z2 := product(z, z)
	sum := complex(0, 0)
	if whole {
		sum = quotient(0.5, z2)
	}
	for n := 0; n < 14; n++ {
		t := (float64(n) + 0.5) * h
		if whole {
			t += 0.5 * h
		}
		sum += quotient(complex(math.Exp(-t*t), 0), z2+complex(t*t, 0))
	}
	v := product(product(z, sum), 2*h/math.Pi)
	if outer == overflow {
		return overflow
	}
	v = product(product(v, outer), complex(math.Exp(less), 0))
	if !isFinite(v) {
		return v
	}
	if real(z) < math.Pi/h {
		e := complexExp(complex(2*math.Pi/h*real(z), 2*math.Pi/h*math.Mod(imag(z), h)))
		if whole {
			v += quotient(2, 1-e)
		} else {
			v += quotient(2, 1+e)
		}
	}
	return v
}

// erfSeries is erf z by (7.6.2), for |z| < 1.5.
func erfSeries(z complex128) complex128 {
	z2 := product(z, z)
	term, sum := complex(1, 0), complex(1, 0)
	for k := 1.0; k < 60; k++ {
		term = product(term, z2) * complex(1/(k+0.5), 0)
		sum += term
		if size1(term) < 1e-18*size1(sum) {
			break
		}
	}
	return product(product(z, sum), expMinusSquare(z, 0)) * complex(2/math.SqrtPi, 0)
}

func complexErf(z complex128) complex128 {
	switch {
	case size1(z) < 1.5:
		return erfSeries(z)
	case real(z) == 0:
		return complex(0, realErfi(imag(z)))
	case real(z) < 0:
		return negated(complexErf(-z))
	}
	v := erfcRight(z)
	if !isFinite(v) {
		return v
	}
	return 1 - v
}

func negated(v complex128) complex128 {
	if isFinite(v) {
		return plus(-v)
	}
	return v
}

func complexErfc(z complex128) complex128 {
	switch {
	case size1(z) < 1.5 || real(z) == 0:
		v := complexErf(z)
		if !isFinite(v) {
			return v
		}
		return 1 - v
	case real(z) < 0:
		v := complexErfc(-z)
		if !isFinite(v) {
			return v
		}
		return 2 - v
	}
	return erfcRight(z)
}

// erfi z = -i erf(iz).
func complexErfi(z complex128) complex128 { return turnBack(complexErf(timesI(z))) }

// ---- Bessel functions of integer order ----

// complexBesselJ is J_n(z) for an integer n:
//   - for |z|^2/4 < n+1 or a small |z| the power series (10.2.2), whose terms do not cancel there;
//   - Hankel's expansion (10.17.3) for |z| >= max(besselFar, n^2/2), right of the imaginary axis;
//   - otherwise the recurrence (10.6.1) downwards from an order where J is negligible (J. C. P. Miller), with the
//     factor from e^(-iz) = J_0 + 2 sum (-i)^k J_k, which is (10.12.1) at t = -i, for Im z >= 0, where e^(-iz) is
//     the larger of the two exponentials. The sum then has no cancellation.
func complexBesselJ(n int, z complex128) complex128 {
	sign := 1.0
	if n < 0 { // (10.4.1)
		n = -n
		if n&1 == 1 {
			sign = -sign
		}
	}
	if real(z) < 0 { // (10.11.1)
		z = -z
		if n&1 == 1 {
			sign = -sign
		}
	}
	size := complexAbs(z)
	var v complex128
	switch {
	case size*size <= float64(n+1):
		v = besselPowerSeries(n, z)
	case size >= besselFar && size >= 0.5*float64(n)*float64(n):
		v = hankelJ(n, z)
	case size <= 3000 && n <= 3000:
		if imag(z) < 0 {
			v = complexBesselJ(n, complex(real(z), -imag(z)))
			if isFinite(v) {
				v = complex(real(v), -imag(v))
			}
		} else {
			v = millerJ(n, z)
		}
	default:
		return lostValue
	}
	if !isFinite(v) {
		return v
	}
	return plus(complex(sign*real(v), sign*imag(v)))
}

// besselPowerSeries is (10.2.2) for |z|^2 <= n+1.
func besselPowerSeries(n int, z complex128) complex128 {
	var first complex128
	if n <= 150 {
		first = integerPower(complexValue{v: 0.5 * z}, n, false).v / complex(tables().factorials[n], 0)
	}
	if n > 150 || first == 0 || !isFinite(first) {
		logFactorial, _ := math.Lgamma(float64(n) + 1)
		l := complexLog(0.5 * z)
		l = complex(float64(n)*real(l)-logFactorial, float64(n)*imag(l))
		switch {
		case !isFinite(l):
			return lostValue
		case real(l) < -760:
			return 0
		}
		first = complexExp(l)
	}
	square := product(z, z) * -0.25
	term, sum := complex(1, 0), complex(1, 0)
	for k := 1; k < 60; k++ {
		term = product(term, square) / complex(float64(k)*float64(n+k), 0)
		sum += term
		if size1(term) < 1e-18*size1(sum) {
			break
		}
	}
	return product(first, sum)
}

// hankelJ is (10.17.3) for Re z >= 0.
func hankelJ(n int, z complex128) complex128 {
	four := 4 * float64(n) * float64(n)
	w := quotient(1, 8*z)
	p, q, term, last := complex(1, 0), complex(0, 0), complex(1, 0), math.Inf(1)
	for k := 1.0; k < 200; k++ {
		term = product(term, w) * complex((four-(2*k-1)*(2*k-1))/k, 0)
		size := size1(term)
		if size == 0 || size >= last && k > float64(n) {
			break
		}
		last = size
		switch int(k) & 3 {
		case 1:
			q += term
		case 2:
			p -= term
		case 3:
			q -= term
		default:
			p += term
		}
		if size < 1e-18 {
			break
		}
	}
	// cos and sin of z - (n/2 + 1/4) pi, by the addition theorem; e^|Im z| may be beyond float64 where the value is not.
	x, y := real(z), imag(z)
	shiftSin, shiftCos := sinCosPiOf(0.5*float64(n&3) + 0.25)
	s, c := Sin(x), Cos(x)
	cos, sin := diffOfProducts(c, shiftCos, -s, shiftSin), diffOfProducts(s, shiftCos, c, shiftSin)
	a := math.Abs(y)
	shrink := math.Min(a, 690)
	ch, sh := coshSinhTimes(y, 1, 1)
	if a > largeHyperbolic {
		ch = 0.5 * math.Exp(a-shrink)
		sh = math.Copysign(ch, y)
	} else {
		shrink = 0
	}
	value := product(p, complex(cos*ch, -sin*sh)) - product(q, complex(sin*ch, cos*sh))
	value = product(value, complexSqrt(quotient(2/math.Pi, z)))
	grow := math.Exp(0.5 * shrink)
	return number(real(value)*grow*grow, imag(value)*grow*grow)
}

// millerJ is J_n(z) for Im z >= 0 by the recurrence downwards.
func millerJ(n int, z complex128) complex128 {
	m := math.Max(float64(n), complexAbs(z))
	start := int(m+8*math.Cbrt(m)) + 24
	above, at := complex(0, 0), complex(1e-280, 0)
	w := quotient(2, z)
	sum, value := complex(0, 0), complex(0, 0)
	for k := start; ; k-- {
		if k == n {
			value = at
		}
		weighted := 2 * at
		if k == 0 {
			weighted = at
		}
		switch k & 3 { // (-i)^k
		case 0:
			sum += weighted
		case 1:
			sum += overI(weighted)
		case 2:
			sum -= weighted
		case 3:
			sum += timesI(weighted)
		}
		if k == 0 {
			break
		}
		above, at = at, product(w, at)*complex(float64(k), 0)-above
		if size1(at) > 1e200 {
			const down = 1e-200
			above, at, sum, value = above*down, at*down, sum*down, value*down
		}
	}
	x, y := real(z), imag(z)
	ratio := quotient(value, sum)
	if y == 0 {
		return product(ratio, complex(Cos(x), -Sin(x)))
	}
	return product(ratio, complexExp(complex(y, -x)))
}

// complexBesselI is I_n(z) = (-i)^n J_n(iz), (10.27.6).
func complexBesselI(n int, z complex128) complex128 {
	v := complexBesselJ(n, timesI(z))
	if !isFinite(v) {
		return v
	}
	for range n & 3 {
		v = overI(v)
	}
	return v
}

// complexOfOrder are the kernels of a function of an integer order and a complex argument, by lower-case name.
var complexOfOrder = map[string]func(n int, z complex128) complex128{
	"besselj": complexBesselJ, "bessel_j": complexBesselJ, "besseli": complexBesselI, "bessel_i": complexBesselI,
}
