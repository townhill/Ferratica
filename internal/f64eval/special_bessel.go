package f64eval

import (
	"fmt"
	"math"
	"math/cmplx"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// The Bessel functions J, Y, I and K of real order and argument. They are the principal branches that evalf
// evaluates: real for x > 0, for x = 0 where there is no singularity, and for x < 0 only when J or I has an
// integer order. An infinity is the singularity 0 or an overflow.
//
// THE METHODS, for an order nu >= 0 and x > 0, by the equations of the NIST Handbook:
//
//	J  x < besselFar, or x^2/4 <= nu+1   the power series (10.2.2), in double-double
//	Y  x < 2                             Temme's series for the orders mu, mu+1 with |mu| <= 1/2
//	   2 <= x < besselFar                p + iq = (J' + iY')/(J + iY) by a continued fraction, with J of the series
//	J, Y  x >= besselFar                 Hankel's expansions (10.17.3), (10.17.4), at nu where x >= nu^2/2, and
//	                                     at mu, mu+1 with 0 <= mu < 1 otherwise
//	K  x < 2                             Temme's series
//	   2 <= x < besselFar                Steed's continued fraction
//	   x >= besselFar                    the expansion (10.40.2)
//	I  x < besselFar, or x^2/4 <= nu+1   the power series (10.25.2)
//	   x >= max(besselFar, nu^2/2)       the expansion (10.40.1)
//	   otherwise                         the Wronskian (10.28.2) with K and the ratio of (10.33.1)
//
// Y and K go from mu to nu by the recurrences (10.6.1) and (10.29.1), which are stable upwards. So is that of J as
// long as the order is below x; beyond, J comes from the Wronskian (10.5.2) and the ratio of (10.10.1).
//
// Temme's series and the continued fractions of p + iq and K are those of N. M. Temme, On the numerical
// evaluation of the ordinary Bessel function of the second kind, J. Comput. Phys. 21 (1976), 343-350, and of the
// modified Bessel function of the third kind, J. Comput. Phys. 19 (1975), 324-337.
//
// Negative orders are the combinations (10.2.3), (10.4.1), (10.27.1)-(10.27.3) of those of the order -nu.

const (
	// besselFar is where Hankel's expansions take over: at 25 their least term is about e^(-50), and the terms of
	// the power series of J reach e^25, which leaves 20 of the 31 digits of a double-double.
	besselFar = 25
	// besselMaxOrder bounds the steps of a recurrence and of a continued fraction.
	besselMaxOrder = 20000
	besselEps      = 0x1p-54
)

func besselJKernel(a []float64, elsewhere evaluator) float64 {
	return besselAt(a[0], a[1], elsewhere, a, besselFirst)
}

func besselYKernel(a []float64, elsewhere evaluator) float64 {
	return besselAt(a[0], a[1], elsewhere, a, besselSecond)
}

func besselIKernel(a []float64, elsewhere evaluator) float64 {
	return besselAt(a[0], a[1], elsewhere, a, besselModifiedFirst)
}

func besselKKernel(a []float64, elsewhere evaluator) float64 {
	return besselAt(a[0], a[1], elsewhere, a, besselModifiedSecond)
}

type besselKind int

const (
	besselFirst besselKind = iota
	besselSecond
	besselModifiedFirst
	besselModifiedSecond
)

// besselAt reduces to an order nu >= 0 and x > 0. ok = false of a method sends the call to evalf's evaluator.
func besselAt(nu, x float64, elsewhere evaluator, args []float64, kind besselKind) float64 {
	whole := isInteger(nu)
	odd := whole && math.Mod(nu, 2) != 0
	entire := kind == besselFirst || kind == besselModifiedFirst
	sign := 1.0
	if x < 0 {
		if !entire || !whole {
			return math.NaN()
		}
		if odd {
			sign = -1 // (10.11.1), (10.34.1)
		}
		x = -x
	}
	order := math.Abs(nu)
	if nu < 0 && whole && odd && kind <= besselSecond {
		sign = -sign // (10.4.1)
	}
	if x == 0 {
		switch {
		case kind == besselModifiedSecond:
			return math.Inf(1)
		case kind == besselSecond:
			return math.Copysign(math.Inf(1), -sign)
		case order == 0:
			return 1
		case nu > 0 || whole:
			return 0
		}
		return math.NaN()
	}
	var v float64
	ok := true
	if nu >= 0 || whole || kind == besselModifiedSecond {
		switch kind {
		case besselFirst:
			v, ok = besselJ(order, x)
		case besselSecond:
			_, v, ok = besselJY(order, x)
		case besselModifiedFirst:
			v, ok = besselI(order, x)
		default:
			v, ok = besselK(order, x)
		}
	} else {
		sin, cos := sinCosPiOf(order)
		switch kind {
		case besselModifiedFirst:
			var i, k float64
			var okK bool
			i, ok = besselI(order, x)
			k, okK = besselK(order, x)
			v, ok = i+2/math.Pi*sin*k, ok && okK
		default:
			var j, y float64
			j, y, ok = besselJY(order, x)
			if kind == besselFirst {
				v = turned(cos, j) - turned(sin, y)
			} else {
				v = turned(sin, j) + turned(cos, y)
			}
		}
	}
	if !ok {
		return elsewhere(args)
	}
	return sign * v
}

// turned is a*b, and 0 for a = 0 also where b has overflowed.
func turned(a, b float64) float64 {
	if a == 0 {
		return 0
	}
	return a * b
}

// sinCosPiOf is sin(pi a) and cos(pi a) for a >= 0, exact at the multiples of 1/2.
func sinCosPiOf(a float64) (sin, cos float64) {
	a = math.Mod(a, 2)
	quarter := math.Round(2 * a)
	r := math.Pi * (a - quarter/2)
	sin, cos = Sin(r), Cos(r)
	switch int(quarter) & 3 {
	case 1:
		sin, cos = cos, -sin
	case 2:
		sin, cos = -sin, -cos
	case 3:
		sin, cos = -cos, sin
	}
	return sin, cos
}

func besselSeriesReaches(nu, x float64) bool { return x < besselFar || 0.25*x*x <= nu+1 }

// besselPrefactor is (x/2)^nu/Gamma(nu+1).
func besselPrefactor(nu, x float64) float64 {
	h := 0.5 * x
	if nu <= 150 {
		if isInteger(nu) {
			return math.Pow(h, nu) / tables().factorials[int(nu)]
		}
		return math.Pow(h, nu) / math.Gamma(nu+1)
	}
	// Stirling's formula (5.11.1), with the large parts of the exponent taken together.
	n := 1 / (nu * nu)
	return math.Exp(nu*(1+math.Log(h/nu))-(1.0/12-n*(1.0/360-n/1260))/nu) / math.Sqrt(2*math.Pi*nu)
}

// besselSeriesJ sums (10.2.2) in double-double: for x < besselFar the terms cancel by less than e^25.
func besselSeriesJ(nu, x float64) float64 {
	first := besselPrefactor(nu, x)
	if first == 0 {
		return 0
	}
	hi, lo := twoProd(x, x)
	square := dd{-0.25 * hi, -0.25 * lo}
	term, sum := dd{1, 0}, dd{1, 0}
	for k := 1.0; k < 1000; k++ {
		if s, e := twoSum(nu, k); e == 0 && s*k < 1<<53 && isInteger(s) {
			term = ddDivD(ddMul(term, square), s*k)
		} else {
			term = ddDiv(ddMul(term, square), ddMulD(dd{s, e}, k))
		}
		sum = ddAdd(sum, term)
		if math.Abs(term.hi) < 1e-19*math.Abs(sum.hi) && k > 0.5*x {
			break
		}
	}
	return first * sum.value()
}

// besselSeriesI sums (10.25.2), whose terms are positive.
func besselSeriesI(nu, x float64) float64 {
	square := 0.25 * x * x
	term, sum := 1.0, 0.0
	for k := 1.0; k < 1000; k++ {
		term *= square / (k * (nu + k))
		sum += term
		if term < besselEps*sum && k > 0.5*x {
			break
		}
	}
	first := besselPrefactor(nu, x)
	return first + first*sum
}

// hankelJY is (10.17.3) and (10.17.4) for x >= max(besselFar, nu^2/2). The angle x - nu pi/2 - pi/4 is taken apart by
// the addition theorem, so that a large x keeps its accuracy.
func hankelJY(nu, x float64) (j, y float64) {
	four := 4 * nu * nu
	p, q, term, last := 1.0, 0.0, 1.0, math.Inf(1)
	for k := 1.0; k < 200; k++ {
		term *= (four - (2*k-1)*(2*k-1)) / (8 * k * x)
		size := math.Abs(term)
		if size == 0 || size >= last && k > nu {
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
	// sin and cos of nu pi/2 + pi/4 = pi (nu/2 + 1/4)
	shiftSin, shiftCos := sinCosPiOf(0.5*math.Mod(nu, 4) + 0.25)
	s, c := Sin(x), Cos(x)
	cos, sin := diffOfProducts(c, shiftCos, -s, shiftSin), diffOfProducts(s, shiftCos, c, shiftSin)
	size := math.Sqrt(2 / math.Pi / x)
	return size * diffOfProducts(cos, p, sin, q), size * diffOfProducts(sin, p, -cos, q)
}

// diffOfProducts is a*b - c*d with one rounding error of the result besides those of the factors (Kahan).
func diffOfProducts(a, b, c, d float64) float64 {
	w := float64(c * d)
	e := math.FMA(-c, d, w)
	return math.FMA(a, b, -w) + e
}

func besselJ(nu, x float64) (float64, bool) {
	if besselSeriesReaches(nu, x) {
		return besselSeriesJ(nu, x), true
	}
	j, _, ok := besselJY(nu, x)
	return j, ok
}

// besselJY is J and Y of an order nu >= 0 at x > 0.
func besselJY(nu, x float64) (j, y float64, ok bool) {
	if x >= besselFar && x >= 0.5*nu*nu {
		j, y = hankelJY(nu, x)
		return j, y, true
	}
	if x < besselFar {
		steps := math.Round(nu)
		mu := nu - steps
		var y0, y1 float64
		if x < 2 {
			y0, y1 = temmeY(mu, x)
		} else {
			y0, y1 = continuedY(mu, x)
		}
		return besselSeriesJ(nu, x), climb(y0, y1, mu, x, steps, -1), true
	}
	if nu > besselMaxOrder {
		if besselSeriesReaches(nu, x) {
			// Y of so large an order has overflowed: |J Y| > 1/(pi nu) there
			return besselSeriesJ(nu, x), math.Inf(-1), true
		}
		return 0, 0, false
	}
	steps := math.Floor(nu)
	mu := nu - steps
	j0, y0 := hankelJY(mu, x)
	j1, y1 := hankelJY(mu+1, x)
	y = climb(y0, y1, mu, x, steps, -1)
	if nu <= x {
		return climb(j0, j1, mu, x, steps, -1), y, true
	}
	if besselSeriesReaches(nu, x) {
		return besselSeriesJ(nu, x), y, true
	}
	next := climb(y0, y1, mu, x, steps+1, -1)
	r, ok := besselRatio(nu, x, -1)
	if math.IsInf(next, 0) { // J is below the normal numbers: the recurrence once more, times a power of 2
		const scale = 0x1p-900
		next = climb(scale*y0, scale*y1, mu, x, steps+1, -1)
		if math.IsInf(next, 0) {
			return 0, y, true // |J Y_(nu+1)| < 1, and Y_(nu+1) is above 2^1900
		}
		return 2 / (math.Pi * x) / (r*climb(scale*y0, scale*y1, mu, x, steps, -1) - next) * scale, y, ok
	}
	return 2 / (math.Pi * x) / (r*y - next), y, ok
}

// climb goes from the orders mu and mu+1 up to mu+steps by f(m+1) = (2m/x) f(m) + sign f(m-1).
func climb(f0, f1, mu, x, steps, sign float64) float64 {
	if steps < 0 { // mu > 0 rounds up only to steps >= 0
		return math.NaN()
	}
	for i := 1.0; i <= steps; i++ {
		f0, f1 = f1, 2*(mu+i)/x*f1+sign*f0
		if math.IsInf(f0, 0) {
			break
		}
	}
	return f0
}

// besselRatio is J_(nu+1)/J_nu for sign = -1 and nu > x (10.10.1), and I_(nu+1)/I_nu for sign = 1 (10.33.1):
// 1/(2(nu+1)/x + sign/(2(nu+2)/x + sign/...)), by Lentz's method.
func besselRatio(nu, x, sign float64) (float64, bool) {
	b := 2 * (nu + 1) / x
	f, c, d := b, b, 0.0
	for k := 2.0; k < 4*besselMaxOrder; k++ {
		b = 2 * (nu + k) / x
		d = 1 / (b + sign*d)
		c = b + sign/c
		f *= c * d
		if math.Abs(c*d-1) < besselEps*2 {
			return 1 / f, true
		}
	}
	return 0, false
}

// temmeGammas is pi mu/sin(pi mu) and, with 1/Gamma(1+-mu) = e^(-E) e^(-+O) for the even part E and the odd part O of
// ln Gamma(1+mu) (5.7.3), Temme's
//
//	first  = (1/Gamma(1-mu) - 1/Gamma(1+mu))/(2 mu) = e^(-E) sinh(O)/mu,
//	second = (1/Gamma(1-mu) + 1/Gamma(1+mu))/2      = e^(-E) cosh(O),
//
// where e^(-2E) = sin(pi mu)/(pi mu) (5.5.3). |mu| <= 1/2.
func temmeGammas(mu float64) (reflection, first, second, up, down float64) {
	if mu == 0 {
		return 1, -eulerGamma, 1, 1, 1
	}
	t := tables()
	square := mu * mu
	odd, power := -eulerGamma, 1.0 // O/mu = -gamma - sum zeta(2k+1) mu^(2k)/(2k+1)
	for k := 3; k < 80; k += 2 {
		power *= square
		term := t.zetaPos[k] * power / float64(k)
		odd -= term
		if term < 1e-18 {
			break
		}
	}
	angle := math.Pi * mu
	reflection = angle / Sin(angle)
	root := 1 / math.Sqrt(reflection)
	o := odd * mu
	first = root * odd * sinhOver(o)
	second = root * math.Cosh(o)
	return reflection, first, second, math.Exp(o) / root, math.Exp(-o) / root // Gamma(1+mu), Gamma(1-mu)
}

// sinhOver is sinh(t)/t.
func sinhOver(t float64) float64 {
	if math.Abs(t) < 1e-4 {
		return 1 + t*t/6
	}
	return math.Sinh(t) / t
}

// temmeY is Y_mu(x) and Y_(mu+1)(x) for |mu| <= 1/2 and 0 < x < 2.
func temmeY(mu, x float64) (y0, y1 float64) {
	reflection, first, second, up, down := temmeGammas(mu)
	l := math.Ln2 - realLog(x)
	sigma := mu * l
	f := 2 / math.Pi * reflection * (math.Cosh(sigma)*first + sinhOver(sigma)*l*second)
	e := math.Exp(sigma) // (x/2)^(-mu)
	p, q := e*up/math.Pi, down/(e*math.Pi)
	half := 0.0
	if mu != 0 {
		s := Sin(0.5 * math.Pi * mu)
		half = 2 / mu * s * s
	}
	square, c := -0.25*x*x, 1.0
	g := f + half*q
	sum, sum1 := g, p
	for k := 1.0; k < 100; k++ {
		f = (k*f + p + q) / (k*k - mu*mu)
		c *= square / k
		p /= k - mu
		q /= k + mu
		g = f + half*q
		term := c * g
		sum += term
		sum1 += c*p - k*term
		if math.Abs(term)*(1+k) < 1e-18*math.Abs(sum) || c == 0 {
			break
		}
	}
	return -sum, -sum1 * (2 / x)
}

// continuedY is Y_mu(x) and Y_(mu+1)(x) for |mu| <= 1/2 and 2 <= x < besselFar, from J of the series and
//
//	p + iq = (J' + iY')/(J + iY) = -1/(2x) + i + (i/x) (1/4-mu^2)/(2(x+i) + (9/4-mu^2)/(2(x+2i) + ...)).
//
// The real part gives Y = (p J - J')/q, and the imaginary part Y' = p Y + q J.
func continuedY(mu, x float64) (y0, y1 float64) {
	j0 := besselSeriesJ(mu, x) // of an order above -1, for which the series holds as it stands
	slope := mu/x*j0 - besselSeriesJ(mu+1, x)
	a := 0.25 - mu*mu
	h := complex(0, 0)
	if a != 0 {
		b := complex(2*x, 2)
		f, c, d := b, b, complex(0, 0)
		for k := 1.0; k < 2000; k++ {
			ak := complex((k+0.5)*(k+0.5)-mu*mu, 0)
			b += 2i
			d = 1 / (b + ak*d)
			c = b + ak/c
			step := c * d
			f *= step
			if cmplx.Abs(step-1) < 2*besselEps {
				break
			}
		}
		h = complex(0, a/x) / f
	}
	p, q := real(h)-0.5/x, imag(h)+1
	y0 = (p*j0 - slope) / q
	return y0, mu/x*y0 - (p*y0 + q*j0)
}

// besselI is I of an order nu >= 0 at x > 0.
func besselI(nu, x float64) (float64, bool) {
	if besselSeriesReaches(nu, x) {
		return besselSeriesI(nu, x), true
	}
	if x >= 0.5*nu*nu {
		return expOver(x, modifiedExpansion(nu, x, -1), math.Sqrt(2*math.Pi*x)), true
	}
	if nu > besselMaxOrder {
		return 0, false
	}
	steps := math.Floor(nu)
	k0, k1 := scaledK(nu-steps, x)
	k := climb(k0, k1, nu-steps, x, steps, 1)
	next := climb(k0, k1, nu-steps, x, steps+1, 1)
	r, ok := besselRatio(nu, x, 1)
	v := expOver(x, 1/x, next+r*k)
	if math.IsInf(next, 0) || !finite(v) && nu > 0.5*x {
		return 0, false // e^x and K are out of the range where the product need not be
	}
	return v, ok
}

// modifiedExpansion is the sum of (10.40.2) for sign = 1 and of (10.40.1) for sign = -1.
func modifiedExpansion(nu, x, sign float64) float64 {
	four := 4 * nu * nu
	sum, term, last := 1.0, 1.0, math.Inf(1)
	for k := 1.0; k < 200; k++ {
		term *= sign * (four - (2*k-1)*(2*k-1)) / (8 * k * x)
		size := math.Abs(term)
		if size == 0 || size >= last && k > nu {
			break
		}
		last = size
		sum += term
		if size < 1e-18 {
			break
		}
	}
	return sum
}

// scaledK is e^x K_mu(x) and e^x K_(mu+1)(x) for |mu| <= 1 and x >= 2.
func scaledK(mu, x float64) (k0, k1 float64) {
	root := math.Sqrt(math.Pi / 2 / x)
	if x >= besselFar {
		return root * modifiedExpansion(mu, x, 1), root * modifiedExpansion(mu+1, x, 1)
	}
	b := 2 * (1 + x)
	d := 1 / b
	h, step := d, d
	q1, q2 := 0.0, 1.0
	a1 := 0.25 - mu*mu
	q, c, a := a1, a1, -a1
	s := 1 + q*step
	for i := 2.0; i < 2000 && a1 != 0; i++ {
		a -= 2 * (i - 1)
		c = -a * c / i
		q1, q2 = q2, (q1-b*q2)/a
		q += c * q2
		b += 2
		d = 1 / (b + a*d)
		step = (b*d - 1) * step
		h += step
		change := q * step
		s += change
		if math.Abs(change/s) < besselEps {
			break
		}
	}
	k0 = root / s
	return k0, k0 * (mu + x + 0.5 - a1*h) / x
}

// temmeK is K_mu(x) and K_(mu+1)(x) for |mu| <= 1/2 and 0 < x < 2.
func temmeK(mu, x float64) (k0, k1 float64) {
	reflection, first, second, up, down := temmeGammas(mu)
	l := math.Ln2 - realLog(x)
	sigma := mu * l
	f := reflection * (math.Cosh(sigma)*first + sinhOver(sigma)*l*second)
	e := math.Exp(sigma)
	p, q := 0.5*e*up, 0.5*down/e
	square, c := 0.25*x*x, 1.0
	sum, sum1 := f, p
	for k := 1.0; k < 100; k++ {
		f = (k*f + p + q) / (k*k - mu*mu)
		c *= square / k
		p /= k - mu
		q /= k + mu
		term := c * f
		sum += term
		sum1 += c * (p - k*f)
		if term < 1e-18*sum {
			break
		}
	}
	return sum, sum1 * (2 / x)
}

// besselK is K of an order nu >= 0 at x > 0.
func besselK(nu, x float64) (float64, bool) {
	if x < 2 {
		steps := math.Round(nu)
		k0, k1 := temmeK(nu-steps, x)
		return climb(k0, k1, nu-steps, x, steps, 1), true
	}
	// The factor e^(-x), as far as it is a normal number, goes in before the recurrence, whose terms grow up to
	// e^x K_nu(x): that overflows for large orders where K_nu(x) does not.
	w := math.Exp(-math.Min(x, 700))
	var v float64
	if x >= besselFar && x >= 0.5*nu*nu {
		v = w * math.Sqrt(math.Pi/2/x) * modifiedExpansion(nu, x, 1)
	} else {
		if nu > besselMaxOrder {
			return 0, false
		}
		steps := math.Round(nu)
		k0, k1 := scaledK(nu-steps, x)
		v = climb(w*k0, w*k1, nu-steps, x, steps, 1)
	}
	if x <= 700 {
		return v, true
	}
	v *= math.Exp(700 - x)
	if nu > 0.5*x && (v == 0 || math.IsInf(v, 0) || math.IsNaN(v)) {
		return 0, false
	}
	return v, true
}

// zeroFunctions are the zeros of J and Y by their order and index: numbers, which a program computes once.
var zeroFunctions = map[string]func(ball.Ctx, ball.Complex, ball.Complex) ball.Complex{
	"besselj_zero": ball.Ctx.BesselJZero,
	"bessely_zero": ball.Ctx.BesselYZero,
}

// besselZero compiles besselj_zero(n, k) and bessely_zero(n, k) for constants n and k.
func (c *compiler) besselZero(n *ast.CallExpr, zero func(ball.Ctx, ball.Complex, ball.Complex) ball.Complex) error {
	name := n.Callee.Name
	if len(n.Args) != 2 {
		return &UnsupportedError{fmt.Sprintf("%s takes 2 arguments here, got %d", name, len(n.Args))}
	}
	for _, a := range n.Args {
		if err := c.compile(a); err != nil {
			return err
		}
	}
	if !c.constTail(2) {
		return &UnsupportedError{name + "(n, k) has a float64 evaluation only for numbers n and k"}
	}
	c.depth--
	code := c.p.code
	order, index := code[len(code)-2].k, code[len(code)-1].k
	value := math.NaN()
	if finite(order) && finite(index) {
		const work = 5e9 // that of evalf
		stopped := ball.Catch(func() {
			v := zero(ball.NewCtx(80, work), ball.FromReal(ball.Float(order)), ball.FromReal(ball.Float(index)))
			value, _ = v.Re.Mid().Float64()
		})
		if stopped != nil {
			return &UnsupportedError{fmt.Sprintf("%s(%v, %v): %s", name, order, index, stopped.Reason)}
		}
	}
	c.p.code = append(code[:len(code)-2], instr{op: opConst, k: value})
	return nil
}
