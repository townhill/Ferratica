package f64eval

import "math"

// The special functions of several arguments. Each kernel gets its arguments, all finite, and elsewhere,
// the same call evaluated by evalf's evaluator (elsewhere.go), for the arguments the kernel
// does not cover.

type evaluator func(args []float64) float64

// expIntegralCF is e^z E_p(z) for z > 0, by Lentz's method on the even part of the continued fraction
// (8.19.17): 1/(z+p - 1 p/(z+p+2 - 2(p+1)/(z+p+4 - ...))).
func expIntegralCF(p, z float64) float64 {
	b := z + p
	if b == 0 {
		b = 1e-300
	}
	c, d := 1e300, 1/b
	h := d
	for k := 1.0; k < 20000; k++ {
		a := -k * (p + k - 1)
		b += 2
		d = a*d + b
		if d == 0 {
			d = 1e-300
		}
		c = b + a/c
		if c == 0 {
			c = 1e-300
		}
		d = 1 / d
		step := c * d
		h *= step
		if math.Abs(step-1) < 1e-16 || a == 0 {
			break
		}
	}
	return h
}

// smallGamma is Gamma(d, x) for |d| <= 1/2 and 0 < x < 3/2, without the cancellation of
// Gamma(d) - x^d/d at a small d: with L = ln x, the first series of (8.7.3) is
// (Gamma(1+d) - 1)/d - (e^(d L) - 1)/d - sum_(k >= 1) (-1)^k x^(d+k)/(k! (d+k)), and -gamma - L - ...
// at d = 0, which is E_1(x) (6.6.2).
func smallGamma(d, x float64) float64 {
	l := math.Log(x)
	head := -eulerGamma - l
	if d != 0 {
		head = math.Expm1(logGamma1p(d))/d - math.Expm1(d*l)/d
	}
	sum, power := 0.0, 1.0
	for k := 1.0; k < 60; k++ {
		power *= -x / k
		term := power / (d + k)
		sum += term
		if math.Abs(term) < 1e-18 {
			break
		}
	}
	return head - math.Exp(d*l)*sum
}

// powExp is x^s e^(-x) for x > 0, without the overflow or underflow of one factor alone.
func powExp(x, s float64) float64 {
	p, e := math.Pow(x, s), math.Exp(-x)
	if p != 0 && !math.IsInf(p, 1) && e > 1e-290 {
		return p * e
	}
	h := math.Pow(x, s/4) * math.Exp(-x/4)
	return h * h * h * h
}

// upperGamma is Gamma(s, x) for x > 0:
//   - x >= 3/2 and x >= s + 1: x^s e^(-x) times the continued fraction (8.9.2);
//   - s > 1/2 otherwise: Gamma(s) - gamma(s, x), with the series (8.7.3) of positive terms, where
//     gamma(s, x) is below about 2/3 of Gamma(s);
//   - s <= 1/2 and x < 3/2: smallGamma at the d in [-1/2, 1/2] with s - d an integer, then the recurrence
//     Gamma(s, x) = (Gamma(s+1, x) - x^s e^(-x))/s downwards (8.8.2).
func upperGamma(s, x float64) float64 {
	switch {
	case x >= 1.5 && x >= s+1:
		return powExp(x, s) * expIntegralCF(1-s, x)
	case s > 0.5:
		sum, term := 1/s, 1/s
		for k := 1.0; k < 20000; k++ {
			term *= x / (s + k)
			sum += term
			if term < 1e-17*sum {
				break
			}
		}
		return realGamma(s) - powExp(x, s)*sum
	}
	d := s - math.RoundToEven(s) // s = 1/2 is its own d
	value := smallGamma(d, x)
	e := math.Exp(-x)
	for t := d - 1; t >= s-0.25; t-- {
		value = (value - math.Pow(x, t)*e) / t
	}
	return value
}

// gammaPolynomial is Gamma(n, z) for an integer n >= 1 and any real z: e^(-z) times
// p_n = (n-1)! sum_(k<n) z^k/k! (8.4.8), by p_(k+1) = k p_k + z^k in double-double, since the terms
// alternate for z < 0.
func gammaPolynomial(n int, z float64) float64 {
	p, power := dd{1, 0}, dd{1, 0}
	for k := 1; k < n; k++ {
		power = ddMulD(power, z)
		p = ddAdd(ddMulD(p, float64(k)), power)
	}
	if v := p.value(); finite(v) {
		return expOver(-z, v, 1)
	}
	return math.NaN()
}

// incompleteGamma is the upper incomplete gamma function Gamma(s, z). For z < 0 it is real for a
// positive integer s only.
func incompleteGamma(a []float64, _ evaluator) float64 {
	s, z := a[0], a[1]
	switch {
	case z == 0:
		if s > 0 {
			return realGamma(s)
		}
		return math.Inf(1)
	case z < 0:
		if s >= 1 && s <= 170 && isInteger(s) {
			return gammaPolynomial(int(s), z)
		}
		return math.NaN()
	case s < -1000:
		return powExp(z, s) * expIntegralCF(1-s, z)
	}
	return upperGamma(s, z)
}

// expIntegral is E_p(z) = z^(p-1) Gamma(1-p, z) (8.19.1). For z > 0:
//   - z >= 3/2 and p + z >= 2: the continued fraction;
//   - p <= 1/2 otherwise: (8.19.1), where Gamma(1-p, z) is not small;
//   - p > 60 and z < 3/2: sum (-z)^k/(k! (p-1-k)), without the term Gamma(1-p) z^(p-1) of (8.19.10) and
//     the terms beyond k = 40, which are both below 1e-40;
//   - else the recurrence p E_(p+1) = e^(-z) - z E_p upwards (8.19.12) from 1/2 < p <= 3/2.
func expIntegral(a []float64, _ evaluator) float64 {
	p, z := a[0], a[1]
	switch {
	case z == 0:
		if p > 1 {
			return 1 / (p - 1)
		}
		return math.Inf(1)
	case z < 0:
		if p <= 0 && p >= -169 && isInteger(p) {
			return gammaPolynomial(int(1-p), z) * math.Pow(z, p-1)
		}
		return math.NaN()
	case z >= 1.5 && p+z >= 2:
		return math.Exp(-z) * expIntegralCF(p, z)
	case p <= 0.5:
		return math.Pow(z, p-1) * upperGamma(1-p, z)
	case p > 60:
		sum, power := 0.0, 1.0
		for k := 0.0; k <= 40; k++ {
			if k > 0 {
				power *= -z / k
			}
			sum += power / (p - 1 - k)
		}
		return sum
	}
	q := p - math.Ceil(p-1.5)
	value := math.Pow(z, q-1) * smallGamma(1-q, z)
	e := math.Exp(-z)
	for ; q < p-0.5; q++ {
		value = (e - z*value) / q
	}
	return value
}

// hurwitzZeta is zeta(s, x). For s > 0 and x > 0 it is hurwitzPositive. For an integer s >= 2 and
// x < 0, let r = x - floor(x): sum over all integers k of (x+k)^(-s) depends on r only, so
// zeta(s, x) = zeta(s, r) + (-1)^s (zeta(s, 1-r) - zeta(s, 1-x)). For s <= 0 it is evalf's value, except
// where a power of a negative number makes it complex.
func hurwitzZeta(a []float64, elsewhere evaluator) float64 {
	s, x := a[0], a[1]
	switch {
	case s == 1 || x == 0 && s > 0:
		return math.Inf(1)
	case x < 0 && !isInteger(s):
		return math.NaN()
	case s <= 0 || s > 2000:
		return elsewhere(a)
	case x > 0:
		return hurwitzPositive(s, x, &tables().bernFact)
	case isInteger(x):
		return math.NaN()
	}
	b := &tables().bernFact
	r := x - math.Floor(x)
	rest := hurwitzPositive(s, 1-r, b) - hurwitzPositive(s, 1-x, b)
	if math.Mod(s, 2) != 0 {
		rest = -rest
	}
	return hurwitzPositive(s, r, b) + rest
}

// polygamma is psi^(n)(x): (-1)^(n+1) n! zeta(n+1, x) for n >= 1 (25.11.12), ln Gamma for n = -1, and
// evalf's iterated primitives of psi for n <= -2. evalf has no value for another n.
func polygamma(a []float64, elsewhere evaluator) float64 {
	n, x := a[0], a[1]
	switch {
	case !isInteger(n):
		return math.NaN()
	case n == 0:
		return realDigamma(x)
	case n == -1:
		return realLogGamma(x)
	case n < 0 || n > 150:
		return elsewhere(a)
	}
	value := hurwitzZeta([]float64{n + 1, x}, elsewhere) * tables().factorials[int(n)]
	if math.Mod(n, 2) == 0 {
		return -value
	}
	return value
}

func polylog(a []float64, elsewhere evaluator) float64 {
	s, x := a[0], a[1]
	if isInteger(s) && math.Abs(s) <= zetaTableMax {
		if v, ok := realPolylog(int(s), x); ok {
			return v
		}
	}
	if x > 1 && s > 0 {
		return math.NaN()
	}
	return elsewhere(a)
}

// carlson is R_(-a)(1/2, ..., 1/2; z), with z of 3 variables for R_F (a = 1/2) and of 5, the last three
// equal, for R_D (a = 3/2), once the variables are close: A^(-a) sum_N (a)_N/(n/2)_N T_N(Z)
// (19.19.7, 19.19.8) up to N = 7. T_N are the coefficients of prod_j (1 - t Z_j)^(-1/2), so that
// N T_N = sum_(i=1..N) p_i T_(N-i) with p_i = (1/2) sum_j Z_j^i.
func carlson(a float64, z []float64, mean float64) float64 {
	var p, t [8]float64
	for _, v := range z {
		d := 1 - v/mean
		power := 0.5
		for i := 1; i < len(p); i++ {
			power *= d
			p[i] += power
		}
	}
	t[0] = 1
	sum, ratio, half := 1.0, 1.0, 0.5*float64(len(z))
	for n := 1; n < len(t); n++ {
		for i := 1; i <= n; i++ {
			t[n] += p[i] * t[n-i]
		}
		t[n] /= float64(n)
		ratio *= (a + float64(n-1)) / (half + float64(n-1))
		sum += ratio * t[n]
	}
	return sum * math.Pow(mean, -a)
}

// carlsonRF and carlsonRD bring the variables together with the duplication theorem (19.26.18) and
// (19.26.20), each step of which divides their differences by 4: up to |Z_j| < 0.008, where the
// terms left out by carlson are below 1e-16.
func carlsonRF(x, y, z float64) float64 {
	for range 200 {
		mean := (x + y + z) / 3
		if max(math.Abs(x-mean), math.Abs(y-mean), math.Abs(z-mean)) < 0.008*mean {
			return carlson(0.5, []float64{x, y, z}, mean)
		}
		sx, sy, sz := math.Sqrt(x), math.Sqrt(y), math.Sqrt(z)
		l := sx*sy + sx*sz + sy*sz
		x, y, z = (x+l)/4, (y+l)/4, (z+l)/4
	}
	return math.NaN()
}

func carlsonRD(x, y, z float64) float64 {
	sum, scale := 0.0, 1.0
	for range 200 {
		mean := (x + y + 3*z) / 5
		if max(math.Abs(x-mean), math.Abs(y-mean), math.Abs(z-mean)) < 0.008*mean {
			return sum + scale*carlson(1.5, []float64{x, y, z, z, z}, mean)
		}
		sx, sy, sz := math.Sqrt(x), math.Sqrt(y), math.Sqrt(z)
		l := sx*sy + sx*sz + sy*sz
		sum += scale * 3 / (sz * (z + l))
		scale /= 4
		x, y, z = (x+l)/4, (y+l)/4, (z+l)/4
	}
	return math.NaN()
}

// ellipticReduce writes phi = theta + k pi with theta in (-pi/2, pi/2], as evalf does.
func ellipticReduce(phi float64) (theta, k float64) {
	k = math.Ceil(phi/math.Pi - 0.5)
	if k == 0 {
		return phi, 0
	}
	return math.FMA(-k, ddPi.hi, phi) - k*ddPi.lo, k
}

// ellipticFE is F(phi | m), or E(phi | m), in the parameter m = k^2: with s = sin theta, c = cos theta and
// D = 1 - m s^2 = c^2 + (1-m) s^2, F = s R_F(c^2, D, 1) and E = F - (m/3) s^3 R_D(c^2, D, 1) (19.25.5,
// 19.25.9), plus 2k complete integrals (19.2.10). Where D < 0 on the way from 0 to phi, the value is
// not real. For m = 1, E(theta | 1) = sin theta, and F(theta | 1) = arctanh(sin theta) is infinite from
// |phi| = pi/2 on.
func ellipticFE(phi, m float64, second bool) float64 {
	theta, k := ellipticReduce(phi)
	s, c := Sin(theta), Cos(theta)
	if m == 1 {
		switch {
		case second:
			return s + 2*k
		case k != 0:
			return math.NaN()
		}
		return math.Asinh(math.Tan(theta))
	}
	part := func(s, x, d float64) float64 {
		v := s * carlsonRF(x, d, 1)
		if second && m != 0 && s != 0 {
			v -= m / 3 * s * s * s * carlsonRD(x, d, 1)
		}
		return v
	}
	d := c*c + (1-m)*s*s
	if d < 0 || k != 0 && m > 1 {
		return math.NaN()
	}
	value := part(s, c*c, d)
	if k != 0 {
		value += 2 * k * part(1, 0, 1-m)
	}
	return value
}

func ellipticF(a []float64, _ evaluator) float64 { return ellipticFE(a[0], a[1], false) }
func ellipticE(a []float64, _ evaluator) float64 { return ellipticFE(a[0], a[1], true) }

// omegaRoot is exp(2 pi i k/degree), real only when 2k/degree is an integer.
func omegaRoot(a []float64, _ evaluator) float64 {
	degree, k := a[0], a[1]
	if !isInteger(degree) || !isInteger(k) || degree < 1 {
		return math.NaN()
	}
	switch turn := math.Mod(k, degree); {
	case turn == 0:
		return 1
	case 2*math.Abs(turn) == degree:
		return -1
	}
	return math.NaN()
}
