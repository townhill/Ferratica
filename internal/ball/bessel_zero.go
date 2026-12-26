package ball

import (
	"math"
	"math/big"
)

// The positive zeros of J_nu and Y_nu for a real order nu, by their index.
//
// THE INDEX is proved with the phase theta of J_mu = M*cos(theta), Y_mu = M*sin(theta), for mu = |nu| (NIST 10.18.4,
// 10.18.6). theta grows from -pi/2 at x = 0, because theta' = 2/(pi*x*M^2) > 0 (10.18.8). So the zeros of J_mu are the
// points where theta = (m-1/2)*pi, and those of Y_mu the points where theta = (m-1)*pi, for m = 1, 2, ... (10.21.12): each
// is met once. J and Y at a point give theta up to a multiple of 2*pi. The multiple comes from bounds of
// theta(b) - theta(a), which follow from Nicholson's integral (10.9.30): with s = x*sinh(t) it is
//
//	x*M^2 = 8/pi^2 * int_0^oo K_0(2s)*cosh(2*mu*arcsinh(s/x))/sqrt(1+s^2/x^2) ds,
//
// where arcsinh(y) <= y and int_0^oo K_0(2s)*cosh(2as) ds = (pi/4)/sqrt(1-a^2) for |a| < 1 (10.43.20 at i*a). Therefore
//
//	x*M^2 <= (2/pi)/sqrt(1-mu^2/x^2),  theta' >= sqrt(1-mu^2/x^2)        for x > mu,
//	x*M^2 >= 2/pi,                     theta' <= 1                       for mu >= 1/2 (cosh(2*mu*u) >= cosh(u)),
//	2/pi*(1-1/(8x^2)) <= x*M^2 <= 2/pi,  1 <= theta' <= 1/(1-1/(8x^2))   for mu < 1/2 (1/sqrt(1+y^2) >= 1-y^2/2).
//
// A step from a to b is short enough when these bounds leave less than one turn open. theta is known at the start: for
// mu >= 1/2 at x = mu, where -pi/2 < theta <= 0 because the first zero of Y_mu is not below mu (10.21.3), and for
// mu < 1/2 at x = 1, where the last line, integrated from infinity with theta - (x-mu*pi/2-pi/4) -> 0 (10.18.18), bounds
// it to 1/7.
//
// A negative order turns the phase: J_(-mu) = M*cos(theta+mu*pi) and Y_(-mu) = M*sin(theta+mu*pi) (10.4.5, 10.2.3).
//
// THE DIGITS. A bracket whose ends have phases on the two sides of the wanted one, less than pi from it, holds that zero
// and no other of the function. Newton's method on the phase refines it, and a change of sign of the function between
// r-e and r+e, evaluated as balls, proves that the zero is within e of r.

const (
	// maxZeroIndex keeps the phases, which are float64 numbers, exact to 1e-6.
	maxZeroIndex = 1e9
	phaseSlack   = 1e-5
)

// BesselJZero is the k-th positive zero of J_nu.
func (c Ctx) BesselJZero(nu, k Complex) Complex { return c.besselZero(nu, k, false) }

// BesselYZero is the k-th positive zero of Y_nu.
func (c Ctx) BesselYZero(nu, k Complex) Complex { return c.besselZero(nu, k, true) }

// besselPhase follows theta for the order mu >= 0.
type besselPhase struct {
	c     Ctx
	order Complex
	mu    float64
}

// phasePoint is theta at x, with theta'.
type phasePoint struct{ x, theta, slope float64 }

func (c Ctx) besselZero(nu, k Complex, second bool) Complex {
	index := zeroIndex(k)
	if !nu.IsReal() {
		stop(Unsupported, "the zeros of a Bessel function are numbered only for a real order")
	}
	if nu.Re.rad.cmp(pow2(-40)) > 0 {
		stop(Precision, "the order of a Bessel function is not known well enough")
	}
	sign, known := nu.Re.sign()
	if !known {
		stop(Precision, "the sign of an order is not decided")
	}
	order := nu
	if sign < 0 {
		order = nu.Neg()
	}
	p := besselPhase{c, order, order.Re.approx()}

	// the phase theta at the zero, over pi
	turns := index - 1
	if !second {
		turns = index - 0.5
	}
	if sign < 0 {
		// theta + mu*pi starts at (mu-1/2)*pi: the first zero of J has the least m with m-1/2 > mu-1/2, and that of Y
		// the least j with j > mu-1/2.
		turns += floorOrder(order, second) - p.mu
		if second {
			turns++
		}
	}
	target := turns * math.Pi

	f := Ctx.BesselJ
	if second {
		f = Ctx.BesselY
	}
	r, lo, hi := p.bracket(target, func(x float64) int {
		s, known := f(p.c.lowPrecision(), nu, FromReal(Float(x))).Re.sign()
		if !known {
			stop(Precision, "a Bessel function cannot be told from 0")
		}
		return s
	})

	w := c.more(40 + math.Max(0, math.Log2(r)))
	x := new(big.Float).SetPrec(w.Prec).SetFloat64(r)
	quarter := shift(w.pi(), -1)
	for good := 20.0; ; good = 2*good - 8 {
		v := w
		v.Prec = min(w.Prec, uint(2*good)+64)
		at := FromReal(Real{mid: x})
		j, y := v.BesselJ(nu, at).Re, v.BesselY(nu, at).Re
		// theta - target = -arctan(J/Y) next to a zero of J, and arctan(Y/J) next to one of Y; 1/theta' = pi*x*M^2/2
		square := v.hypot2(j, y)
		ratio := v.div(j, y)
		if second {
			ratio = v.div(y, j).neg()
		}
		step := v.mul(v.mul(ratio, v.mul(quarter, at.Re)), square)
		x = new(big.Float).SetPrec(w.Prec).Add(x, step.mid)
		if good > float64(w.Prec) {
			break
		}
	}
	size := x.MantExp(nil)
	for e := size - int(c.Prec) - 4; e < size-20; e += 4 {
		w.tick(8)
		radius := pow2(e)
		below, above := new(big.Float).SetPrec(w.Prec).Sub(x, radius.big()), new(big.Float).SetPrec(w.Prec).Add(x, radius.big())
		if below.Cmp(big.NewFloat(lo)) < 0 || above.Cmp(big.NewFloat(hi)) > 0 {
			break
		}
		s1, known1 := f(w, nu, FromReal(Real{mid: below})).Re.sign()
		s2, known2 := f(w, nu, FromReal(Real{mid: above})).Re.sign()
		if known1 && known2 && s1*s2 < 0 {
			// one rounding of below and above lies within the last bit of w
			return c.roundC(FromReal(Real{mid: x, rad: radius.add(pow2(size - int(w.Prec)))}))
		}
	}
	stop(Precision, "a zero of a Bessel function is not isolated")
	return Complex{}
}

func zeroIndex(k Complex) float64 {
	const reason = "the index of a zero of a Bessel function must be a positive integer"
	if !k.IsReal() {
		stop(Unsupported, reason)
	}
	n, whole := k.Re.isInt()
	if !whole {
		if _, holds := k.Re.Nearest(); holds && !k.Re.Exact() {
			stop(Precision, "whether the index of a zero is an integer is not decided")
		}
		stop(Unsupported, reason)
	}
	if n.Sign() <= 0 {
		stop(Unsupported, reason)
	}
	if n.BitLen() > 40 || n.Int64() > maxZeroIndex {
		stop(Limit, "the index of a zero of a Bessel function is too large")
	}
	return float64(n.Int64())
}

// floorOrder is floor(mu), or floor(mu-1/2) with half.
func floorOrder(mu Complex, half bool) float64 {
	a := mu.Re
	if half {
		a = Ctx{Prec: a.mid.Prec() + 64}.add(a, Float(-0.5))
	}
	if n, holds := a.Nearest(); holds {
		if !a.Exact() {
			stop(Precision, "whether an order is an integer is not decided")
		}
		f, _ := new(big.Float).SetInt(n).Float64()
		return f
	}
	return math.Floor(a.approx())
}

func (c Ctx) lowPrecision() Ctx { return Ctx{96, c.work} }

// angle is theta at x up to a multiple of 2*pi, to 1e-9.
func (p besselPhase) angle(x float64) (theta, slope float64) {
	for w := p.c.lowPrecision(); w.Prec < 6000; w.Prec *= 2 {
		at := FromReal(Float(x))
		j, y := w.BesselJ(p.order, at).Re, w.BesselY(p.order, at).Re
		// scaled, since J and Y may be out of the range of float64
		size := magMax(j.upper(), y.upper())
		if j.rad.add(y.rad).cmp(size.mul(pow2(-34))) > 0 {
			continue
		}
		e := -int(math.Ceil(size.log2()))
		a, b := shift(j, e).approx(), shift(y, e).approx()
		return math.Atan2(b, a), 2 / (math.Pi * x * math.Ldexp(a*a+b*b, -2*e))
	}
	stop(Precision, "the phase of a Bessel function is not decided")
	return 0, 0
}

// at is theta at x, which is known to lie between lo and hi.
func (p besselPhase) at(x, lo, hi float64) phasePoint {
	theta, slope := p.angle(x)
	theta += 2 * math.Pi * math.Ceil((lo-phaseSlack-theta)/(2*math.Pi))
	if theta > hi+phaseSlack || theta+2*math.Pi <= hi+phaseSlack {
		stop(Limit, "the phase of a Bessel function could not be followed")
	}
	return phasePoint{x, theta, slope}
}

// growth bounds theta(b) - theta(a) for a <= b, from the start on.
func (p besselPhase) growth(a, b float64) (least, most float64) {
	if p.mu < 0.5 {
		return b - a, b - a + 1/(7*a) // the integral of 1/(8x^2-1) <= 1/(7x^2)
	}
	inner := func(x float64) float64 {
		if x <= p.mu {
			return 0
		}
		return math.Sqrt((x-p.mu)*(x+p.mu)) - p.mu*math.Acos(p.mu/x)
	}
	return math.Max(0, inner(b)-inner(a)), b - a
}

// start is a point next to which theta is known without another.
func (p besselPhase) start() phasePoint {
	if p.mu < 0.5 {
		limit := 1 - (p.mu/2+0.25)*math.Pi
		return p.at(1, limit-1.0/7, limit)
	}
	return p.at(p.mu, -math.Pi/2, 0)
}

// follow is theta at x, from a point where it is known.
func (p besselPhase) follow(from phasePoint, x float64) phasePoint {
	const open = 5 // of the 2*pi
	for from.x != x {
		to := x
		for {
			least, most := p.growth(math.Min(from.x, to), math.Max(from.x, to))
			if most-least <= open {
				if to < from.x {
					least, most = -most, -least
				}
				from = p.at(to, from.theta+least, from.theta+most)
				break
			}
			to = from.x + (to-from.x)/2
		}
	}
	return from
}

// bracket is an approximation r of the zero with theta(r) = target, between two points that enclose no other zero of the
// function whose sign is given.
func (p besselPhase) bracket(target float64, sign func(x float64) int) (r, lo, hi float64) {
	first := p.start()
	// theta(first.x+1) + pi/2 < pi, so that at most one zero of each function lies below
	second := p.follow(first, first.x+1)
	if math.Abs(second.theta-target) < 100*phaseSlack {
		second = p.follow(first, first.x+0.875)
	}
	if target < second.theta {
		hi, lo = second.x, second.x/2
		above := sign(hi)
		for sign(lo) == above {
			hi, lo = lo, lo/2
			if lo < 1e-300 {
				stop(Limit, "a zero of a Bessel function is too small")
			}
		}
		left, right := lo, hi
		for i := 0; i < 30; i++ {
			middle := left + (right-left)/2
			if sign(middle) == above {
				right = middle
			} else {
				left = middle
			}
		}
		return left + (right-left)/2, lo, hi
	}
	// Newton's method from the right, where theta(x) >= x-(mu/2+1/4)*pi for mu >= 1/2; the phase is convex there.
	here := second
	next := math.Max(second.x, target+(p.mu/2+0.25)*math.Pi)
	for i := 0; ; i++ {
		here = p.follow(here, next)
		step := (target - here.theta) / here.slope
		next = math.Max(second.x, here.x+step)
		if math.Abs(step) < 1e-6*math.Max(1, here.x*1e-9) {
			break
		}
		if i > 200 {
			stop(Limit, "a zero of a Bessel function was not found")
		}
	}
	const reach = 0.25
	below, over := p.follow(here, math.Max(second.x, next-reach)), p.follow(here, next+reach)
	if !(below.theta < target-phaseSlack && target-below.theta < 3 && over.theta > target+phaseSlack && over.theta-target < 3) {
		stop(Precision, "a zero of a Bessel function is not isolated")
	}
	return next, below.x, over.x
}
