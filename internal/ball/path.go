package ball

import (
	"math"
	"math/big"
	"math/cmplx"
	"slices"
)

// Side says on which side of a singular point of the path the path passes.
type Side int

const (
	// Below passes the singularity 1/x of (1-t*x)^e so that arg(1-t*x) becomes +pi: the limit from below in x.
	Below Side = iota
	// Above is the limit from above in x.
	Above
	// Principal takes the Cauchy principal value at a simple pole, the mean of the two sides.
	Principal
)

// Factor is (1-t*X)^E in an integrand. Side counts only where X is real and greater than 1.
type Factor struct {
	X, E Complex
	Side Side
}

// maxSteps bounds the discs along one path.
const maxSteps = 4000

// PowerIntegral is int_0^1 t^e*prod_j (1-t*x_j)^(e_j) dt along the segment, each factor continued from 1 at t = 0. For
// Re e <= -1 it is the continuation in e of that integral, which exists unless e is a negative integer.
//
// The integrand f is carried from disc to disc along the path. Around a centre p, with r_j = 1/x_j - p, it satisfies
// f'/f = sum_j e_j/(h-r_j), so with v_j = f/(h-r_j) its Taylor coefficients follow from
//
//	v_j,k = (v_j,(k-1) - f_k)/r_j,   (k+1)*f_(k+1) = sum_j e_j*v_j,k.
//
// |sum_j e_j/(h-r_j)| is majorised by E/(d-h), with E = sum |e_j| and d = min |r_j|, so |f_k| <= |f(p)|*(E)_k/k!*d^(-k), and
// that bounds the tail. The factor t^e is the singularity 0, and a factor with x_j = 1 the singularity 1: there the
// integral is taken from the expansion f = u^e*sum g_k*u^k, whose integral is u^(e+1)*sum g_k*u^k/(e+1+k).
func (c Ctx) PowerIntegral(e Complex, factors []Factor) Complex {
	for i, f := range factors {
		if f.Side == Principal && f.X.IsReal() && c.beyondOne(f.X) {
			var sum Complex
			for k, side := range []Side{Below, Above} {
				one := slices.Clone(factors)
				one[i].Side = side
				v := c.PowerIntegral(e, one)
				if k == 0 {
					sum = v
				} else {
					sum = c.Add(sum, v)
				}
			}
			return shiftC(sum, -1)
		}
	}
	w := c.more(40)
	p := &path{c: w, start: e, end: FromInt(0)}
	var cuts []float64
	for _, f := range factors {
		if f.X.IsZero() || f.E.IsZero() {
			continue
		}
		if d := w.addInt(f.X, -1); d.IsZero() {
			p.end = w.Add(p.end, f.E)
			p.atEnd = true
			continue
		} else if f.X.Im.HasZero() && f.X.Re.approx() > 0.5 {
			if d.HasZero() {
				stop(Precision, "an argument cannot be told from the singularity 1")
			}
			if w.beyondOne(f.X) {
				if !f.X.IsReal() {
					stop(Precision, "the side of a branch cut is not decided")
				}
				t := 1 / f.X.Re.approx()
				if f.Side == Above {
					t = -t
				}
				cuts = append(cuts, t)
			}
		}
		p.xs, p.es = append(p.xs, f.X), append(p.es, f.E)
	}
	if p.atEnd {
		if sign, known := w.add(p.end.Re, Int(1)).sign(); !known {
			stop(Precision, "the convergence of an integral is not decided")
		} else if sign <= 0 {
			stop(Undefined, "an integral that diverges at its end point")
		}
	}
	return c.roundC(p.integrate(cuts))
}

// beyondOne reports that the real part is greater than 1.
func (c Ctx) beyondOne(x Complex) bool {
	s, known := c.sub(x.Re, Int(1)).sign()
	return known && s > 0
}

type path struct {
	c          Ctx
	xs, es     []Complex
	start, end Complex // the exponents of t and of 1-t
	atEnd      bool
}

// clearance is the distance from the point t to the nearest singularity other than itself, a little less.
func (p *path) clearance(t complex128, withStart, withEnd bool) float64 {
	d := math.Inf(1)
	for _, x := range p.xs {
		v := x.approx()
		d = min(d, cmplx.Abs(1-t*v)/cmplx.Abs(v))
	}
	if withStart && !p.start.IsZero() {
		d = min(d, cmplx.Abs(t))
	}
	if withEnd && p.atEnd {
		d = min(d, cmplx.Abs(1-t))
	}
	return d
}

func (p *path) integrate(cuts []float64) Complex {
	c := p.c
	const step = 0.4
	first := min(step*p.clearance(0, false, true), 1)
	last := 1.0
	if p.atEnd {
		last = 1 - min(step*p.clearance(1, true, false), 0.5)
		if first > last {
			first = last
		}
	}
	// the way: straight on, with a detour around each singular point on it
	way := []complex128{complex(last, 0)}
	if len(cuts) > 0 {
		slices.SortFunc(cuts, func(a, b float64) int { return cmpFloat(math.Abs(a), math.Abs(b)) })
		way = way[:0]
		previous := first
		for i, cut := range cuts {
			t, side := math.Abs(cut), -1.0
			if cut < 0 {
				side = 1
			}
			if i > 0 && math.Abs(cuts[i-1]) == t {
				if (cuts[i-1] < 0) != (cut < 0) {
					stop(Unsupported, "two singularities at one point, passed on different sides")
				}
				continue
			}
			r := min(t-previous, last-t)
			for _, x := range p.xs {
				if d := cmplx.Abs(1/x.approx() - complex(t, 0)); d > 1e-13*t {
					r = min(r, d)
				} else if d > 0 && d > 1e-15*t {
					stop(Limit, "two singularities too close together")
				}
			}
			r *= 0.5
			if r <= 1e-12*t {
				stop(Limit, "a singularity too close to the end point")
			}
			way = append(way, complex(t-r, 0), complex(t, side*r), complex(t+r, 0))
			previous = t + r
		}
		way = append(way, complex(last, 0))
	}

	// around t = 0: f = t^start*prod (1-t*x_j)^(e_j), g(0) = 1
	exact := func(t complex128) Complex { return Complex{Float(real(t)), Float(imag(t))} }
	at := complex(first, 0)
	total := p.fromSingular(p.start, p.gs(), p.exponents(false), exact(at), FromInt(1))
	value := p.value(FromInt(0), exact(at), FromInt(1), true)
	for _, target := range way {
		for steps := 0; at != target; steps++ {
			if steps > maxSteps {
				stop(Limit, "the path passes too close to a singularity")
			}
			d := p.clearance(at, true, true)
			next := target
			if r := cmplx.Abs(target - at); r > step*d {
				next = at + (target-at)*complex(step*d/r, 0)
			}
			total = c.Add(total, p.disc(exact(at), exact(next), value))
			value = p.value(exact(at), exact(next), value, false)
			at = next
		}
	}
	if p.atEnd {
		// around t = 1: with u = 1-t, f = u^end*g(u), and g(0) from the value at the last point
		u := exact(1 - at)
		gs, es := p.gsAtEnd(), p.exponents(true)
		g := c.Div(value, c.Pow(u, p.end))
		for i := range gs {
			g = c.Mul(g, c.Pow(c.Sub(FromInt(1), c.Mul(u, gs[i])), es[i].Neg()))
		}
		total = c.Add(total, p.fromSingular(p.end, gs, es, u, g))
	}
	return total
}

func cmpFloat(a, b float64) int {
	switch {
	case a < b:
		return -1
	case a > b:
		return 1
	}
	return 0
}

// exponents are those that belong to gs, or to gsAtEnd.
func (p *path) exponents(atEnd bool) []Complex {
	es := slices.Clone(p.es)
	if atEnd {
		if !p.start.IsZero() {
			es = append(es, p.start)
		}
	} else if p.atEnd {
		es = append(es, p.end)
	}
	return es
}

// gs are the 1/r_j of the factors around t = 0: the x_j, with 1 for the factor of the end point.
func (p *path) gs() []Complex {
	gs := slices.Clone(p.xs)
	if p.atEnd {
		gs = append(gs, FromInt(1))
	}
	return gs
}

// gsAtEnd are the factors in u = 1-t: 1-t*x = (1-x)*(1+u*x/(1-x)), and t = 1-u.
func (p *path) gsAtEnd() []Complex {
	c := p.c
	var gs []Complex
	for _, x := range p.xs {
		gs = append(gs, c.Div(x, c.addInt(x, -1)))
	}
	if !p.start.IsZero() {
		gs = append(gs, FromInt(1))
	}
	return gs
}

// value carries the integrand from the point a to the point b: each factor is multiplied by the principal power of
// (1-b*x)/(1-a*x), which lies in the right half-plane, as b is in the disc around a that is free of singularities.
func (p *path) value(a, b, v Complex, fromStart bool) Complex {
	c := p.c
	for i, x := range p.xs {
		ratio := c.Sub(FromInt(1), c.Mul(b, x))
		if !a.IsZero() {
			ratio = c.Div(ratio, c.Sub(FromInt(1), c.Mul(a, x)))
		}
		v = c.Mul(v, c.Pow(ratio, p.es[i]))
	}
	if p.atEnd {
		ratio := c.Sub(FromInt(1), b)
		if !a.IsZero() {
			ratio = c.Div(ratio, c.Sub(FromInt(1), a))
		}
		v = c.Mul(v, c.Pow(ratio, p.end))
	}
	if !p.start.IsZero() {
		if fromStart {
			v = c.Mul(v, c.Pow(b, p.start))
		} else {
			v = c.Mul(v, c.Pow(c.Div(b, a), p.start))
		}
	}
	return v
}

// taylor calls each(k, f_k*h^k) for the Taylor coefficients of f with f'/f = sum_j e_j/(h-r_j), g_j = 1/r_j, f(0) = v, until
// the rest is below the precision; it returns a bound of the sum of the rest.
func (c Ctx) taylor(gs, es []Complex, h, v Complex, each func(k int, term Complex)) Mag {
	exponent := 0.0
	least := infinite
	for i, g := range gs {
		exponent += es[i].upper().float()
		if !g.IsZero() {
			r := Mag{0.5, 1}.div(g.upper()) // rounded up: allow for it below
			if r.cmp(least) < 0 {
				least = r
			}
		}
	}
	ratio := 0.0
	if !least.isInf() {
		ratio = h.upper().float() / (least.float() * (1 - 1e-12))
	}
	if !(ratio < 0.9) {
		stop(Precision, "the arguments are not known well enough")
	}
	exponent *= 1 + 1e-12
	hs := make([]Complex, len(gs)) // h/r_j
	vs := make([]Complex, len(gs)) // v_j,k*h^(k+1)
	for i := range gs {
		hs[i] = c.Mul(h, gs[i])
		vs[i] = FromInt(0)
	}
	term := v
	bound := v.upper() // |v|*(E)_k/k!*ratio^k
	target := v.upper().log2() - float64(c.Prec)
	for k := 0; ; k++ {
		each(k, term)
		c.tick(8 * len(gs))
		next := FromInt(0)
		for i := range gs {
			vs[i] = c.Mul(hs[i], c.Sub(vs[i], term))
			next = c.Add(next, c.Mul(es[i], vs[i]))
		}
		term = c.divReal(next, Int(int64(k+1)))
		grow := ratio * (exponent + float64(k)) / float64(k+1) * (1 + 1e-12)
		bound = bound.mul(magFloat(grow))
		// the ratio of later bounds is at most ratio*max(1, (E+k+1)/(k+2))
		rho := ratio * math.Max(1, (exponent+float64(k+1))/float64(k+2)) * (1 + 1e-12)
		if rho < 0.95 && bound.log2() < target {
			return bound.mul(magFloat(1 / (1 - rho)))
		}
	}
}

// disc is the integral from a to b inside the disc around a, for the integrand with the value v at a.
func (p *path) disc(a, b, v Complex) Complex {
	c := p.c
	h := c.Sub(b, a)
	var gs []Complex
	for _, x := range p.xs {
		gs = append(gs, c.Div(x, c.Sub(FromInt(1), c.Mul(a, x)))) // 1/(1/x - a)
	}
	es := p.exponents(false)
	if p.atEnd {
		gs = append(gs, c.invC(c.Sub(FromInt(1), a)))
	}
	if !p.start.IsZero() {
		gs, es = append(gs, c.invC(a).Neg()), append(es, p.start)
	}
	sum := FromInt(0)
	rest := c.taylor(gs, es, h, v, func(k int, term Complex) {
		sum = c.Add(sum, c.divReal(term, Int(int64(k+1))))
	})
	return c.Mul(sum.widen(rest), h)
}

// fromSingular is int_0^u s^e*g(s) ds for g with the given factors and g(0) = v.
func (p *path) fromSingular(e Complex, gs, es []Complex, u, v Complex) Complex {
	c := p.c
	sum := FromInt(0)
	e1 := c.addInt(e, 1)
	smallest := infinite // of |e+1+k| from the last k on
	rest := c.taylor(gs, es, u, v, func(k int, term Complex) {
		q := c.addInt(e1, int64(k))
		if q.IsZero() {
			stop(Undefined, "an integral at a pole of its parameter")
		}
		sum = c.Add(sum, c.Div(term, q))
		smallest = q.lower()
		if q.Re.mid.Sign() < 0 {
			smallest = Mag{}
		}
	})
	if smallest.log2() < -20 {
		stop(Precision, "a parameter is too close to a pole")
	}
	sum = sum.widen(rest.div(smallest))
	return c.Mul(sum, c.Pow(u, e1))
}

// AppellF1 is F_1(a; b, d; a+1; x, y) = a*int_0^1 t^(a-1)*(1-t*x)^(-b)*(1-t*y)^(-d) dt (NIST 16.15.1 with gamma = alpha+1),
// continued along the segment from the origin to (x, y); an argument on the cut (1, inf) is the limit from below.
func (c Ctx) AppellF1(a, b, d, x, y Complex) Complex {
	if isPole(a) {
		stop(Undefined, "a lower parameter with a = 0 or a negative integer")
	}
	w := c.more(16)
	v := w.PowerIntegral(w.addInt(a, -1), []Factor{{X: x, E: b.Neg()}, {X: y, E: d.Neg()}})
	v = c.roundC(w.Mul(v, a))
	if a.IsReal() && b.IsReal() && d.IsReal() && x.IsReal() && y.IsReal() && x.Re.approx() <= 1 && y.Re.approx() <= 1 {
		v.Im = Int(0)
	}
	return v
}

// ---- elliptic integrals ----

// EllipticArgs are the arguments of an incomplete elliptic integral with the amplitude phi in the strip
// -pi/2 < Re phi <= pi/2: T = sin phi, the parameter M = k^2, and for the third kind the characteristic N.
type EllipticArgs struct {
	T, M, N Complex
	// AboveEdge: phi lies on the line Re phi = pi/2 with Im phi > 0. The values there are the limit from the left.
	AboveEdge bool
	// OnEdge: phi lies on that line and is not real.
	OnEdge bool
	// RootZero: 1 - M*T^2 is 0 exactly, although the balls do not show it.
	RootZero bool
}

// elliptic is T/2*int_0^1 w^(-1/2)*(1-w*T^2)^(-1/2)*(1-w*M*T^2)^root*(1-w*N*T^2)^(-1) dw, the substitution
// sin t = sqrt(w)*T in NIST 19.2.4 - 19.2.7. The path is the segment from 0 to T in the plane of sin t. It meets the cuts of
// the principal roots only where M*T^2 or T^2 is real and beyond 1, so that off them the value is the integral of the
// principal root. On them:
//
//   - for a real T in [-1, 1], where 1-M*T^2 < 0, the root is +i*sqrt|1-M*T^2|, the limit from below in M;
//   - a pole of the third kind on the real path is passed with the Cauchy principal value;
//   - on the line Re phi = pi/2, every singular point is passed as from inside the strip.
func (c Ctx) elliptic(a EllipticArgs, root float64, third bool) Complex {
	if a.T.IsZero() {
		return a.T
	}
	if root > 0 && a.M.IsReal() && a.M.Re.Exact() && a.M.Re.mid.Cmp(big.NewFloat(1)) == 0 {
		return a.T // the integrand is 1
	}
	w := c.more(16)
	branch, pole := Below, Principal
	if a.OnEdge {
		pole = Below
		if a.AboveEdge {
			branch, pole = Above, Above
		}
	}
	square := w.Mul(a.T, a.T)
	m := w.Mul(a.M, square)
	if a.RootZero {
		m = FromInt(1)
	}
	minus := FromReal(Float(-0.5))
	factors := []Factor{{square, minus, branch}, {m, FromReal(Float(root)), branch}}
	if third {
		factors = append(factors, Factor{w.Mul(a.N, square), FromInt(-1), pole})
	}
	v := w.PowerIntegral(minus, factors)
	if square.IsReal() && a.M.IsReal() && a.N.IsReal() && !a.OnEdge {
		// T is real or imaginary, and the integrand real where 1-M*T^2 >= 0
		if s, known := w.sub(Int(1), m.Re).sign(); known && s >= 0 {
			v.Im = Int(0)
		}
	}
	return shiftC(c.roundC(w.Mul(v, a.T)), -1)
}

// EllipticF is the integral of the first kind F(phi | m).
func (c Ctx) EllipticF(a EllipticArgs) Complex { a.N = FromInt(0); return c.elliptic(a, -0.5, false) }

// EllipticE is the integral of the second kind E(phi | m).
func (c Ctx) EllipticE(a EllipticArgs) Complex { a.N = FromInt(0); return c.elliptic(a, 0.5, false) }

// EllipticPi is the integral of the third kind Pi(n; phi | m).
func (c Ctx) EllipticPi(a EllipticArgs) Complex { return c.elliptic(a, -0.5, true) }

// ---- the generalized hypergeometric function ----

// Hypergeometric is pFq(as; bs; z) (NIST 16.2.1). For p <= q the series converges everywhere. For p = q+1 it is
// continued to the plane cut along [1, inf); on the cut it is the limit from below, and at 1 only 2F1 has a value here,
// Gauss's 15.4.20. For p > q+1 only a series that ends has a value.
func (c Ctx) Hypergeometric(as, bs []Complex, z Complex) Complex {
	// equal upper and lower parameters cancel, unless they are 0, -1, ...
	as, bs = slices.Clone(as), slices.Clone(bs)
	for i := 0; i < len(as); i++ {
		for j, b := range bs {
			if as[i].Exact() && b.Exact() && !isPole(b) && as[i].Re.mid.Cmp(b.Re.mid) == 0 && as[i].Im.mid.Cmp(b.Im.mid) == 0 {
				as, bs = slices.Delete(as, i, i+1), slices.Delete(bs, j, j+1)
				i--
				break
			}
		}
	}
	size := 0.0
	for _, p := range [][]Complex{as, bs} {
		for _, v := range p {
			size += math.Max(0, v.log2())
		}
	}
	ends := slices.ContainsFunc(as, isPole)
	real := z.IsReal() && !slices.ContainsFunc(as, notReal) && !slices.ContainsFunc(bs, notReal)
	switch {
	case ends || z.IsZero():
		return c.roundC(c.more(size*4+24+2*math.Max(0, z.log2())).hyp(as, bs, z))
	case len(as) <= len(bs):
		r := entire(z)
		// the terms grow to about e^((q-p+1)*|z|^(1/(q-p+1)))
		n := float64(len(bs) - len(as) + 1)
		if len(as) == 1 && len(bs) == 1 && z.Re.approx() < 0 {
			// 1F1(a; b; z) = e^z*1F1(b-a; b; -z) (13.2.39) has the terms of one sign for z < 0
			w := c.more(size*4 + 24 + bitsPerE*(r+z.Re.approx()))
			return c.roundC(w.Mul(w.Exp(z), w.hyp([]Complex{w.Sub(bs[0], as[0])}, bs, z.Neg())))
		}
		return c.roundC(c.more(size*4+24+2*bitsPerE*n*math.Pow(r, 1/n)).hyp(as, bs, z))
	case len(as) > len(bs)+1:
		stop(Undefined, "a hypergeometric series that diverges")
	}
	below := c.Sub(FromInt(1), z)
	if below.IsZero() {
		if len(as) != 2 {
			stop(Unsupported, "a hypergeometric function of this order at 1")
		}
		// Gamma(c)*Gamma(c-a-b)/(Gamma(c-a)*Gamma(c-b))
		w := c.more(size*2 + 24)
		excess := w.Sub(w.Sub(bs[0], as[0]), as[1])
		if s, known := excess.Re.sign(); !known {
			stop(Precision, "the convergence of a hypergeometric series is not decided")
		} else if s <= 0 {
			stop(Undefined, "a hypergeometric function at its singularity 1")
		}
		v := w.Mul(w.Mul(w.Gamma(bs[0]), w.Gamma(excess)), w.Mul(w.RGamma(w.Sub(bs[0], as[0])), w.RGamma(w.Sub(bs[0], as[1]))))
		return c.roundC(v)
	}
	if z.upper().float() <= 0.7 {
		return c.roundC(c.more(size*4+24).hyp(as, bs, z))
	}
	if len(as) == 1 { // 1F0(a; ; z) = (1-z)^(-a), from below on the cut: arg(1-z) = pi
		return c.Pow(below, as[0].Neg())
	}
	v := c.roundC(c.more(size*4+40).fuchsian(as, bs, z))
	if real && z.Re.approx() < 1 {
		v.Im = Int(0)
	}
	return v
}

func notReal(a Complex) bool { return !a.IsReal() }

// fuchsian continues the function with p = q+1 >= 2 along a path in the plane cut along [1, inf).
//
// With theta = z*d/dz the equation NIST 16.8.3 is theta*prod(theta+b_i-1) y = z*prod(theta+a_j) y. For
// Y = (y, theta y, ..., theta^(p-1) y) it reads Y' = (B0/z + B1/(1-z))*Y: B0 has ones above the diagonal and the last row
// -beta_k, B1 only the last row alpha_k-beta_k, where alpha_k and beta_k are the coefficients of the two products. Around a centre
// c with d = min(|c|, |c-1|) the matrix is majorised by b/(d-h), b = |B0|+|B1| in the largest-row norm, so the Taylor
// coefficients are at most |Y(c)|*(b)_k/k!*d^(-k).
func (c Ctx) fuchsian(as, bs []Complex, z Complex) Complex {
	n := len(as)
	alpha := c.polyFromRoots(as) // of theta^k, k = 0..n
	low := []Complex{FromInt(0)}
	for _, b := range bs {
		low = append(low, c.addInt(b, -1))
	}
	beta := c.polyFromRoots(low)
	row0, row1 := make([]Complex, n), make([]Complex, n)
	norm0, norm1 := Mag{0.5, 1}, Mag{}
	sum0 := Mag{}
	for k := range n {
		row0[k] = beta[k].Neg()
		row1[k] = c.Sub(alpha[k], beta[k])
		sum0 = sum0.add(row0[k].upper())
		norm1 = norm1.add(row1[k].upper())
	}
	norm0 = magMax(norm0, sum0)
	b := norm0.add(norm1).float() * (1 + 1e-12)

	target := z.approx()
	var way []complex128
	begin := target / complex(2*cmplx.Abs(target), 0)
	if real(target) > 0.5 && math.Abs(imag(target)) < real(target) {
		// around the singularity 1, on the side of z; on the cut from below
		side := -1.0
		if z.IsReal() {
			if real(target) < 1 {
				side = 0
			}
		} else if s, known := z.Im.sign(); known && s > 0 {
			side = 1
		} else if !known {
			if real(target) > 0.999 {
				stop(Precision, "the side of a branch cut is not decided")
			}
			side = 0
		}
		if side != 0 {
			begin = complex(0.35, 0.35*side)
			way = append(way, complex(1, 0.75*side))
		}
	}
	exact := func(t complex128) Complex { return Complex{Float(real(t)), Float(imag(t))} }
	y := c.hypergeometricSeries(as, bs, exact(begin), n)
	at := begin
	here := exact(at)
	way = append(way, target)
	for i, point := range way {
		for steps := 0; ; steps++ {
			if steps > maxSteps {
				stop(Limit, "the argument is too close to the singularity 1 or too large")
			}
			d := math.Min(cmplx.Abs(at), cmplx.Abs(1-at))
			next, done := point, true
			if r := cmplx.Abs(point - at); r > 0.45*d {
				next, done = at+(point-at)*complex(0.4*d/r, 0), false
			}
			there := exact(next)
			if done && i == len(way)-1 {
				there = z
			}
			y = c.fuchsianStep(row0, row1, y, here, there, b)
			at, here = next, there
			if done {
				break
			}
		}
	}
	return y[0]
}

func (c Ctx) polyFromRoots(roots []Complex) []Complex {
	poly := []Complex{FromInt(1)}
	for _, r := range roots { // times theta + r
		next := make([]Complex, len(poly)+1)
		for i := range next {
			next[i] = FromInt(0)
			if i > 0 {
				next[i] = poly[i-1]
			}
			if i < len(poly) {
				next[i] = c.Add(next[i], c.Mul(poly[i], r))
			}
		}
		poly = next
	}
	return poly
}

// fuchsianStep is Y at the point b from Y at the point a. With u = Y/(a+h) and v = Y/(1-a-h),
// u_k = (Y_k - u_(k-1))/a, v_k = (Y_k + v_(k-1))/(1-a), (k+1)*Y_(k+1) = B0*u_k + B1*v_k.
func (c Ctx) fuchsianStep(row0, row1, y []Complex, a, b Complex, norm float64) []Complex {
	n := len(y)
	h := c.Sub(b, a)
	ha, hb := c.Div(h, a), c.Div(h, c.Sub(FromInt(1), a))
	ratio := magMax(ha.upper(), hb.upper()).float() * (1 + 1e-12)
	if !(ratio < 0.9) {
		stop(Precision, "the argument is not known well enough")
	}
	size := Mag{}
	for _, v := range y {
		size = magMax(size, v.upper())
	}
	bound, target := size, size.log2()-float64(c.Prec)
	sum := slices.Clone(y)
	term := slices.Clone(y)
	u, v := make([]Complex, n), make([]Complex, n) // h*u_k*h^k, h*v_k*h^k
	for i := range u {
		u[i], v[i] = FromInt(0), FromInt(0)
	}
	for k := 0; ; k++ {
		c.tick(16 * n)
		for i := range n {
			u[i] = c.Mul(ha, c.Sub(term[i], u[i]))
			v[i] = c.Mul(hb, c.Add(term[i], v[i]))
		}
		last := FromInt(0)
		for i := range n {
			last = c.Add(last, c.Add(c.Mul(row0[i], u[i]), c.Mul(row1[i], v[i])))
		}
		for i := range n {
			next := last
			if i < n-1 {
				next = u[i+1]
			}
			term[i] = c.divReal(next, Int(int64(k+1)))
			sum[i] = c.Add(sum[i], term[i])
		}
		bound = bound.mul(magFloat(ratio * (norm + float64(k)) / float64(k+1) * (1 + 1e-12)))
		rho := ratio * math.Max(1, (norm+float64(k+1))/float64(k+2)) * (1 + 1e-12)
		if rho < 0.95 && bound.log2() < target {
			rest := bound.mul(magFloat(rho / (1 - rho)))
			for i := range sum {
				sum[i] = sum[i].widen(rest)
			}
			return sum
		}
	}
}

// NearestInt is the integer nearest to the real part, for reducing a period.
func (a Complex) NearestInt() *big.Int { return nearestInt(a.Re.mid) }
