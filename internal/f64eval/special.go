package f64eval

import "math"

// The special functions of one argument. Each is the principal branch that evalf evaluates,
// where that value is real, and NaN where it is not. An infinity is a pole or an overflow.

// expOver is e^x s/d, without the overflow of e^x alone.
func expOver(x, s, d float64) float64 {
	if math.Abs(x) < 700 {
		return math.Exp(x) * s / d
	}
	w := math.Exp(0.5 * x)
	return w * s / d * w
}

// inverseFactorialSum is sum k!/x^k, the sum of the asymptotic expansion (6.12.2), for x >= 40,
// where its smallest term is below e^(-40).
func inverseFactorialSum(x float64) float64 {
	sum, term := 1.0, 1.0
	for k := 1.0; k < x; k++ {
		term *= k / x
		sum += term
		if term < 1e-17 {
			break
		}
	}
	return sum
}

// realEi is Ei(x) for x > 0. evalf's Ei is the principal gamma + ln z + sum z^k/(k k!), which has the
// imaginary part pi for x < 0. The series is (6.6.1), of positive terms.
func realEi(x float64) float64 {
	switch {
	case math.IsNaN(x) || x < 0:
		return math.NaN()
	case x == 0:
		return math.Inf(-1)
	case math.IsInf(x, 1):
		return x
	case x > 40:
		return expOver(x, inverseFactorialSum(x), x)
	}
	return math.Log(x) + eulerGamma + powerOverFactorial(x)
}

// powerOverFactorial is sum_(k >= 1) x^k/(k k!), for x >= 0.
func powerOverFactorial(x float64) float64 {
	sum, term := 0.0, 1.0
	for k := 1.0; k < 400; k++ {
		term *= x / k
		sum += term / k
		if k > x && term < 1e-17*sum {
			break
		}
	}
	return sum
}

// realLi is li(x) = Ei(ln x), as evalf defines it: real for x > 1. li(0) = 0 is its limit.
func realLi(x float64) float64 {
	switch {
	case x == 0:
		return 0
	case x == 1:
		return math.Inf(-1)
	case x < 1 || math.IsNaN(x):
		return math.NaN()
	}
	return realEi(math.Log(x))
}

// realShi and realChi: their series of positive terms (6.6.5) and (6.6.6) at ix; beyond 40 both are
// Ei(x)/2, to e^(-80) (6.2.15, 6.2.16).
func realShi(x float64) float64 {
	a := math.Abs(x)
	switch {
	case math.IsNaN(x) || a == 0 || math.IsInf(x, 0):
		return x
	case a > 40:
		return math.Copysign(expOver(a, 0.5*inverseFactorialSum(a), a), x)
	}
	sum, term := x, x
	for n := 3.0; n < 400; n += 2 {
		term *= x * x / (n * (n - 1))
		sum += term / n
		if math.Abs(term) < 1e-17*math.Abs(sum) {
			break
		}
	}
	return sum
}

func realChi(x float64) float64 {
	switch {
	case math.IsNaN(x) || x < 0:
		return math.NaN()
	case x == 0:
		return math.Inf(-1)
	case math.IsInf(x, 1):
		return x
	case x > 40:
		return expOver(x, 0.5*inverseFactorialSum(x), x)
	}
	sum, term := 0.0, 1.0
	for n := 2.0; n < 400; n += 2 {
		term *= x * x / (n * (n - 1))
		sum += term / n
		if term < 1e-17*sum {
			break
		}
	}
	return math.Log(x) + eulerGamma + sum
}

// auxiliaryFG is f(x) and g(x) of (6.12.3) and (6.12.4), for x >= 40, where the smallest term is
// below e^(-40).
func auxiliaryFG(x float64) (f, g float64) {
	term := 1.0 // n!/x^n, with sign
	for n := 0.0; n < 40 && math.Abs(term) > 1e-18; n += 2 {
		f += term
		term *= (n + 1) / x
		g += term
		term *= -(n + 2) / x
	}
	return f / x, g / x
}

// realSi sums (6.6.5) in double-double up to 40, where the terms reach e^40/40 and cancel to pi/2, and
// is pi/2 - f cos x - g sin x beyond (6.2.19).
func realSi(x float64) float64 {
	a := math.Abs(x)
	switch {
	case math.IsNaN(x):
		return x
	case math.IsInf(x, 0):
		return math.Copysign(math.Pi/2, x)
	case a > 40:
		f, g := auxiliaryFG(a)
		return math.Copysign(math.Pi/2-(f*Cos(a)+g*Sin(a)), x)
	}
	return sineSeries(x, 1).value()
}

// sineSeries is the sum of the terms (-1)^k x^m/(m! m) with m = first, first+2, ... and k = (m-first)/2.
// For first = 2 the sign of the first term is -, as in (6.6.6).
func sineSeries(x float64, first float64) dd {
	hi, lo := twoProd(x, x)
	square := dd{-hi, -lo}
	term, sum := dd{x, 0}, dd{x, 0}
	if first == 2 {
		term = ddMulD(square, 0.5)
		sum = ddMulD(term, 0.5)
	}
	for m := first + 2; m < 400; m += 2 {
		term = ddDivD(ddMul(term, square), m*(m-1))
		sum = ddAdd(sum, ddDivD(term, m))
		if math.Abs(term.hi) < 1e-20*math.Abs(sum.hi) {
			break
		}
	}
	return sum
}

// realCi is (6.6.6) in double-double up to 40 and f sin x - g cos x beyond (6.2.20).
func realCi(x float64) float64 {
	switch {
	case math.IsNaN(x) || x < 0:
		return math.NaN()
	case x == 0:
		return math.Inf(-1)
	case math.IsInf(x, 1):
		return 0
	case x > 40:
		f, g := auxiliaryFG(x)
		return f*Sin(x) - g*Cos(x)
	}
	return ddAddD(ddAdd(ddGamma, sineSeries(x, 2)), math.Log(x)).value()
}

// realErfi is -i erf(ix): the series (7.6.1), of terms of one sign, up to |x| = 6.4, and
// e^(x^2)/(sqrt(pi) x) sum (2m-1)!!/(2x^2)^m beyond, the expansion (7.12.1) at ix, whose smallest term
// is below e^(-40). There x^2 is split exactly in two, because an error of x^2 is one of the exponent.
func realErfi(x float64) float64 {
	a := math.Abs(x)
	switch {
	case math.IsNaN(x) || math.IsInf(x, 0):
		return x
	case a > 6.4:
		hi, lo := twoProd(a, a)
		sum, term := 1.0, 1.0
		for m := 1.0; m < hi; m++ {
			term *= (2*m - 1) / (2 * hi)
			sum += term
			if term < 1e-17 {
				break
			}
		}
		return math.Copysign(expOver(hi, sum*(1+lo), a*math.Sqrt(math.Pi)), x)
	}
	sum, power := a, a
	for k := 1.0; k < 400; k++ {
		power *= x * x / k
		sum += power / (2*k + 1)
		if power < 1e-17*sum {
			break
		}
	}
	return math.Copysign(sum*(2/math.Sqrt(math.Pi)), x)
}

// fresnel is C(x) or S(x) in the normalization (7.2.7), (7.2.8), of argument pi t^2/2. With
// u = pi x^2/2, the series (7.6.4) and (7.6.6) are summed in double-double for u <= 40; beyond, the
// value is (7.5.3) or (7.5.4) with the expansions (7.12.2) and (7.12.3). x^2 is reduced mod 4
// exactly, so that the angle keeps its accuracy for a large x.
func fresnel(x float64, wantS bool) float64 {
	a := math.Abs(x)
	if math.IsNaN(x) {
		return x
	}
	if a > 1e17 { // f(x) and g(x) are below 1e-17
		return math.Copysign(0.5, x)
	}
	hi, lo := twoProd(a, a)
	if u := ddMul(dd{0.5 * ddPi.hi, 0.5 * ddPi.lo}, dd{hi, lo}); u.hi <= 40 {
		square := ddNeg(ddMul(u, u))
		m, term := 0.0, dd{a, 0} // u^m/m! x, with sign
		if wantS {
			m, term = 1, ddMulD(u, a)
		}
		sum := ddDivD(term, 2*m+1)
		for m += 2; m < 400; m += 2 {
			term = ddDivD(ddMul(term, square), m*(m-1))
			sum = ddAdd(sum, ddDivD(term, 2*m+1))
			if math.Abs(term.hi) < 1e-20*math.Abs(sum.hi) {
				break
			}
		}
		return math.Copysign(sum.value(), x)
	}
	z := math.Pi * a * a
	f, g, term := 0.0, 0.0, 1.0
	for k := 1.0; k < 80 && math.Abs(term) > 1e-18; k += 4 {
		f += term
		term *= k / z
		g += term
		term *= -(k + 2) / z
	}
	f /= math.Pi * a
	g /= math.Pi * a
	s, e := twoSum(math.Mod(hi, 4), math.Mod(lo, 4))
	quarter := math.Round(s)
	r := (math.Pi / 2) * ((s - quarter) + e)
	sin, cos := Sin(r), Cos(r)
	switch int(quarter) & 3 {
	case 1:
		sin, cos = cos, -sin
	case 2:
		sin, cos = -sin, -cos
	case 3:
		sin, cos = -cos, sin
	}
	if wantS {
		return math.Copysign(0.5-(f*cos+g*sin), x)
	}
	return math.Copysign(0.5+(f*sin-g*cos), x)
}

func realFresnelS(x float64) float64 { return fresnel(x, true) }
func realFresnelC(x float64) float64 { return fresnel(x, false) }

// realGamma is Gamma(x). At a pole it is NaN or an infinity.
func realGamma(x float64) float64 {
	if nonPositiveInteger(x) {
		return math.NaN()
	}
	return math.Gamma(x)
}

// realFactorial is Gamma(x + 1), as evalf defines it for every real x; n! for an integer n is
// correctly rounded.
func realFactorial(x float64) float64 {
	if x >= 0 && x <= 170 && isInteger(x) {
		return tables().factorials[int(x)]
	}
	if math.Abs(x) < 1e-3 {
		return 1 + math.Expm1(logGamma1p(x))
	}
	// Gamma(x+1) = x Gamma(x) avoids the rounding of x + 1 next to a pole.
	if x < 0 {
		if isInteger(x) {
			return math.NaN()
		}
		if x < -0.5 {
			return x * realGamma(x)
		}
	}
	return realGamma(x + 1)
}

// realLogGamma is the principal ln Gamma, whose imaginary part is not 0 for x < 0.
func realLogGamma(x float64) float64 {
	if x < 0 {
		return math.NaN()
	}
	v, _ := math.Lgamma(x)
	return v
}

// logGamma1p is ln Gamma(1 + z) for |z| <= 1/2, from (5.7.3).
func logGamma1p(z float64) float64 {
	t := tables()
	sum, power := 0.0, -z
	for k := 2; k < 80; k++ {
		power *= -z
		term := t.zetaPosM1[k] * power / float64(k)
		sum -= term
		if math.Abs(term) < 1e-19*math.Abs(z) {
			break
		}
	}
	return z*(1-eulerGamma) - math.Log1p(z) - sum
}

// realDigamma is psi(x): the recurrence (5.5.2) up to x >= 12, then (5.11.2); the reflection (5.5.4)
// for x < 0.
func realDigamma(x float64) float64 {
	switch {
	case math.IsNaN(x) || math.IsInf(x, -1) || nonPositiveInteger(x):
		return math.NaN()
	case x < 0:
		r := math.Pi * (x - math.Round(x))
		return realDigamma(1-x) - math.Pi*Cos(r)/Sin(r)
	}
	below := 0.0
	for x < 12 {
		below += 1 / x
		x++
	}
	t := tables()
	inv := 1 / (x * x)
	sum, power := 0.0, 1.0
	for k := 1; k <= 12; k++ {
		power *= inv
		sum += t.bernoulli[k] / float64(2*k) * power
	}
	return math.Log(x) - 0.5/x - sum - below
}

// hurwitzPositive is zeta(s, a) for s > 0, s != 1 and a > 0, by the Euler-Maclaurin formula: with
// A = a + N, sum_(n<N) (a+n)^(-s) + A^(1-s)/(s-1) + A^(-s)/2 + sum B_2k/(2k)! (s)_(2k-1) A^(1-s-2k),
// which is (25.11.28) for zeta(s, A). N is taken so that A >= 12 + s/2.
func hurwitzPositive(s, a float64, bernFact *[bernoulliMax + 1]float64) float64 {
	if math.Pow(a, -s) < 1e-290 {
		return hurwitzTiny(s, a, 1, bernFact)
	}
	sum := 0.0
	for limit := 12 + 0.5*s; a < limit; a++ {
		term := math.Pow(a, -s)
		sum += term
		if term < 1e-18*sum && a*term < 1e-18*sum*(s-1) {
			return sum
		}
	}
	power := math.Pow(a, -s)
	tail := power*a/(s-1) + 0.5*power
	factor := s * power / a // (s)_(2k-1) A^(1-s-2k)
	for k := 1; k <= bernoulliMax; k++ {
		term := bernFact[k] * factor
		tail += term
		if math.Abs(term) < 1e-18*math.Abs(tail) {
			break
		}
		m := s + float64(2*k)
		factor *= (m - 1) * m / (a * a)
	}
	return sum + tail
}

// hurwitzTiny is factor zeta(s, a) where a^(-s) is near or below the least float64: the sum of
// hurwitzPositive divided by a^(1-s), of which every term is at most 1, except the first term of the tail,
// which is about 1/(s-1), and then the product by a^(1-s), in steps where that is out of range itself.
func hurwitzTiny(s, a, factor float64, bernFact *[bernoulliMax + 1]float64) float64 {
	first, sum := a, 0.0
	scaled := func() float64 {
		if power := 1 / math.Pow(first, s-1); power >= 0x1p-1022 {
			return factor * power * sum
		}
		step := math.Pow(first, (1-s)/4)
		return factor * step * step * sum * step * step
	}
	for limit := 12 + 0.5*s; a < limit; a++ {
		term := math.Pow(first/a, s) / first
		sum += term
		if term < 1e-18*sum && a*term < 1e-18*sum*(s-1) {
			return scaled()
		}
	}
	power := math.Pow(first/a, s)
	sum += a/first*power/(s-1) + 0.5*power/first
	next := s * power / a / first
	for k := 1; k <= bernoulliMax; k++ {
		term := bernFact[k] * next
		sum += term
		if math.Abs(term) < 1e-18*math.Abs(sum) {
			break
		}
		m := s + float64(2*k)
		next *= (m - 1) * m / a / a
	}
	return scaled()
}

// realPolylog is Li_n(x) for an integer n.
//   - n <= -1: x A_m(x)/(1-x)^(m+1) with m = -n and the Eulerian polynomial A_m(x) = sum_k <m,k> x^k, by
//     applying x d/dx m times to x/(1-x) (the recurrence (26.14.8) is that of the numerators), in
//     double-double.
//   - n >= 2, |x| <= 1/2: the power series (25.12.10).
//   - n >= 2, 1/2 < x <= 1: the expansion (25.12.12) in ln x, in the limit s -> n:
//     ln(x)^(n-1)/(n-1)! (H_(n-1) - ln(-ln x)) + sum_(k != n-1) zeta(n-k) ln(x)^k/k!.
//   - n >= 2, -1 <= x < -1/2: Li_n(x) = 2^(1-n) Li_n(x^2) - Li_n(-x), by sorting the terms of the
//     power series by parity.
//   - n >= 2, x < -1: the inversion Li_n(x) = (-1)^(n-1) Li_n(1/x) - ln(-x)^n/n!
//   - 2 sum_(1 <= k <= n/2) (1 - 2^(1-2k)) zeta(2k) ln(-x)^(n-2k)/(n-2k)!, which is (25.12.4) for n = 2
//     and follows for the others by integrating dx/x.
//
// For n >= 1 and x > 1 the value is not real. ok is false for an order the tables do not reach.
func realPolylog(n int, x float64) (value float64, ok bool) {
	switch {
	case math.IsNaN(x) || math.IsInf(x, 0):
		return math.NaN(), true
	case n == 0:
		return x / (1 - x), true
	case n == 1:
		return -math.Log1p(-x), true
	case n < -eulerianMax || n > zetaTableMax/2:
		return 0, false
	case n < 0:
		coefficients := tables().eulerian[-n]
		if math.Abs(x) > 1 { // A_m(x) = x^(m-1) A_m(1/x): the value is (x/(1-x))^m A_m(1/x)/(1-x)
			sum := dd{}
			for _, c := range coefficients {
				sum = ddAdd(ddDivD(sum, x), c)
			}
			ratio := x / (1 - x)
			return sum.value() * math.Pow(ratio, float64(-n)) / (1 - x), true
		}
		sum := dd{}
		for _, c := range coefficients {
			sum = ddAdd(ddMulD(sum, x), c)
		}
		return x * sum.value() / math.Pow(1-x, float64(1-n)), true
	case x > 1:
		return math.NaN(), true
	}
	t := tables()
	switch {
	case x == 1:
		return t.zetaPos[n], true
	case math.Abs(x) <= 0.5:
		sum, power := x, x
		for k := 2.0; k < 80; k++ {
			power *= x
			term := power / intPower(k, n)
			sum += term
			if math.Abs(term) < 1e-18*math.Abs(sum) {
				break
			}
		}
		return sum, true
	case x > 0:
		mu := math.Log(x)
		sum, power := 0.0, 1.0 // ln(x)^k/k!
		for k := 0; k < 100; k++ {
			if k > 0 {
				power *= mu / float64(k)
			}
			switch {
			case k == n-1:
				sum += power * (t.harmonic[n-1] - math.Log(-mu))
				continue
			case k < n:
				sum += power * t.zetaPos[n-k]
				continue
			case (k-n)%2 == 0 && k > n: // zeta(-2j) = 0
				continue
			}
			term := power * t.zetaNeg[k-n]
			sum += term
			if math.Abs(term) < 1e-19 {
				break
			}
		}
		return sum, true
	case x >= -1:
		square, _ := realPolylog(n, x*x)
		opposite, _ := realPolylog(n, -x)
		return math.Ldexp(square, 1-n) - opposite, true
	}
	inverse, _ := realPolylog(n, 1/x)
	if n%2 == 0 {
		inverse = -inverse
	}
	l := math.Log(-x)
	sum, power := 0.0, 1.0 // l^j/j!, j = n - 2k
	for j := 0; j <= n; j++ {
		if j > 0 {
			power *= l / float64(j)
		}
		if two := n - j; two == 0 {
			sum += power
		} else if two%2 == 0 {
			sum += 2 * (1 - math.Ldexp(1, 1-two)) * t.zetaPos[two] * power
		}
	}
	return inverse - sum, true
}

func intPower(x float64, n int) float64 {
	out := 1.0
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			out *= x
		}
		x *= x
	}
	return out
}

func realDilog(x float64) float64 {
	v, _ := realPolylog(2, x)
	return v
}

// realLambertW is the principal W: real for x >= -1/e. Let q = 1 + e x, in double-double. Where
// q < 0.05 it is the series (4.13.6) in t = sqrt(-2 ln(1 - q)), whose value -1 + t - ... keeps the
// accuracy that W e^W = x loses at the branch point. Elsewhere Halley's iteration solves W e^W = x, or,
// from x = 20, Newton's iteration solves W + ln W = ln x.
func realLambertW(x float64) float64 {
	if math.IsNaN(x) || math.IsInf(x, 1) || x == 0 {
		return x
	}
	q := ddAddD(ddMulD(ddE, x), 1).value()
	switch {
	case q < 0 || math.IsInf(x, -1):
		return math.NaN()
	case q < 0.05:
		t := math.Sqrt(-2 * math.Log1p(-q))
		coefficients := &tables().lambert
		sum := 0.0
		for n := lambertCoeffs - 1; n >= 0; n-- {
			sum = sum*t + coefficients[n]
		}
		return sum
	case x > 20:
		l := math.Log(x)
		w := l - math.Log(l)
		for range 20 {
			step := (w + math.Log(w) - l) * w / (w + 1)
			w -= step
			if math.Abs(step) < 1e-9*w { // the convergence is quadratic
				break
			}
		}
		return w - (w+math.Log(w)-l)*w/(w+1)
	}
	w := math.Log1p(x)
	if x < 0 {
		p := math.Sqrt(2 * q)
		w = -1 + p - p*p/3
	}
	for range 50 {
		e := math.Exp(w)
		f := w - x/e // e^(-w) times w e^w - x
		step := f / (w + 1 - (w+2)*f/(2*w+2))
		w -= step
		if math.Abs(step) < 1e-7*math.Abs(w) { // the convergence is cubic
			break
		}
	}
	return w
}

// reciprocal is f(1/x), and NaN at x = 0, where evalf has no value.
func reciprocal(f func(float64) float64) func(float64) float64 {
	return func(x float64) float64 {
		if x == 0 {
			return math.NaN()
		}
		return f(1 / x)
	}
}

// realFrac is x - trunc(x), exact and with the sign of x.
func realFrac(x float64) float64 {
	_, f := math.Modf(x)
	return f
}

// realMod is x - m floor(x/m), with the sign of m, and NaN for m = 0. math.Mod is exact; the one
// rounding is that of the sum with m, when x and m have opposite signs.
func realMod(x, m float64) float64 {
	r := math.Mod(x, m)
	if r != 0 && (r < 0) != (m < 0) {
		r += m
	}
	return r
}
