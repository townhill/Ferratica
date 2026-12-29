package ball

import (
	"math"
	"math/big"
	"math/cmplx"
)

// LambertW is the principal branch W_0(z) of the solutions of w*e^w = z (NIST 4.13.1), cut along (-inf, -1/e], where
// it is continuous from above.
//
// Newton's iteration gives an approximation v. For f(w) = w*e^w - z and a ball B around v with 0 not in f'(B),
// every root in B lies in N = v - f(v)/f'(B): f(v) - f(w) is v-w times the mean of f' on the segment, which the convex
// f'(B) holds. If N is inside B, there is one: w -> v - f(v)/(that mean) maps B into itself continuously and has a fixed
// point (Brouwer), a root, and 0 not in f'(B) leaves no second one. The range of W_0 is
// {xi+i*eta : -pi < eta < pi, xi > -eta*cot(eta)} (NIST 4.13, Figure 4.13.2); on the cut the root on its boundary with
// eta > 0 is taken. There xi = -eta*cot(eta) and z = -eta/sin(eta)*e^(-eta*cot(eta)), which falls from -1/e to -inf as
// eta goes from 0 to pi, so that root is the only one with 0 < eta < pi.
func (c Ctx) LambertW(z Complex) Complex {
	if z.IsZero() {
		return z
	}
	w := c.more(32)
	onCut := false
	edge := w.addInt(w.scale(z, w.exp(Int(1))), 1) // e*z + 1
	if z.IsReal() {
		sign, known := edge.Re.sign()
		if !known {
			stop(Precision, "an argument cannot be told from the branch point -1/e")
		}
		onCut = sign < 0
	} else if edge.HasZero() {
		stop(Precision, "an argument cannot be told from the branch point -1/e")
	}
	real := z.IsReal() && !onCut
	v := w.lambertApprox(z, onCut)
	if real {
		v.Im = Int(0)
	}
	next := w.lambertRoot(z, v, real)
	if !w.lambertPrincipal(next, onCut) {
		stop(Precision, "the branch of Lambert's function is not decided")
	}
	return c.roundC(next)
}

// lambertRoot is a ball that holds exactly one root of w*e^w = z, near the approximation v (see LambertW).
func (c Ctx) lambertRoot(z, v Complex, real bool) Complex {
	e := c.Exp(v)
	f := c.Sub(c.Mul(v, e), z)
	slope := c.Mul(e, c.addInt(v, 1))
	if slope.HasZero() {
		stop(Precision, "an argument cannot be told from the branch point -1/e")
	}
	step := c.Div(f, slope)
	b := v.widenLike(step.upper().mul(pow2(2)).add(pow2(int(v.log2())-int(c.Prec))), real)
	next := c.Sub(v, c.Div(f, c.Mul(c.Exp(b), c.addInt(b, 1))))
	if !inside(next.Re, b.Re) || !real && !inside(next.Im, b.Im) {
		stop(Precision, "Lambert's function is not separated from its other branches")
	}
	return next
}

// LambertWn is the branch W_n(z), with the cuts of Corless, Gonnet, Hare, Jeffrey and Knuth (NIST 4.13): (-inf, -1/e] for
// n = 0 and (-inf, 0] for the others, each continuous from above in arg z = pi.
//
// For w != 0 with w*e^w = z the number (w + Log w - Log z)/(2*pi*i) is an integer, as its exponential is 1. It is the
// index n of the branch w lies on, except on W_(-1) for -1/e <= z < 0, where w <= -1 is real and the number is 0
// (Jeffrey, Hare and Corless, "Unwinding the branches of the Lambert W function"). So a root is proved to be there by
// lambertRoot, and its branch by that integer.
func (c Ctx) LambertWn(n int, z Complex) Complex {
	if n == 0 {
		return c.LambertW(z)
	}
	if z.IsZero() {
		stop(Undefined, "a branch of Lambert's function at its singularity 0")
	}
	if z.HasZero() {
		stop(Precision, "an argument cannot be told from 0")
	}
	w := c.more(32 + math.Log2(math.Abs(float64(n))+1))
	real := false
	edge := w.addInt(w.scale(z, w.exp(Int(1))), 1) // e*z + 1
	if n == -1 && z.IsReal() {
		if left, known := z.Re.sign(); known && left < 0 {
			sign, known := edge.Re.sign()
			if !known {
				stop(Precision, "an argument cannot be told from the branch point -1/e")
			}
			if sign == 0 {
				return FromInt(-1)
			}
			real = sign > 0
		}
	}
	v := w.lambertNewton(Complex{Real{mid: z.Re.mid}, Real{mid: z.Im.mid}}, w.lambertStart(n, z, edge, real))
	if real {
		v.Im = Int(0)
	}
	next := w.lambertRoot(z, v, real)
	if real {
		if sign, known := w.add(next.Re, Int(1)).sign(); !known || sign > 0 {
			stop(Precision, "the branch of Lambert's function is not decided")
		}
		return c.roundC(next)
	}
	low := Ctx{64 + uint(bitsOf(max(n, -n))), c.work}
	turns := low.div(low.sub(low.add(next.Im, low.arg(next)), low.arg(z)), shift(low.pi(), 1))
	if low.sub(turns, Int(int64(n))).upper().cmp(pow2(-2)) > 0 {
		stop(Precision, "the branch of Lambert's function is not decided")
	}
	return c.roundC(next)
}

// lambertStart is an approximation of W_n(z), n != 0, without a bound: the root of v + Log v = Log z + 2*pi*i*n, or the
// series at -1/e where that is near.
func (c Ctx) lambertStart(n int, z, edge Complex, real bool) Complex {
	low := Ctx{64, c.work}
	point := func(v complex128) Complex { return Complex{Float(realPart(v)), Float(imag(v))} }
	side, known := z.Im.sign()
	if !known {
		stop(Precision, "the side of a branch cut is not decided")
	}
	beside := n == -1 && side >= 0 || n == 1 && side < 0 // the branches that meet W_0 at -1/e
	if beside && edge.log2() < -2 {
		if edge.HasZero() {
			stop(Precision, "an argument cannot be told from the branch point -1/e")
		}
		q := c.Sqrt(shiftC(Complex{Real{mid: edge.Re.mid}, Real{mid: edge.Im.mid}}, 1)).Neg()
		return c.Sub(c.addInt(q, -1), c.divReal(c.Mul(q, q), Int(3)))
	}
	l := low.Log(z).approx() + complex(0, 2*math.Pi*float64(n))
	v := l - cmplx.Log(l)
	if real {
		x := realPart(l) // log(-z) <= -1: v + log(-v) = x
		v = complex(x-math.Log(-x), 0)
		l = complex(x, 0)
	}
	for range 60 {
		log := cmplx.Log(v)
		if real {
			log = complex(math.Log(-realPart(v)), 0)
		}
		d := (v + log - l) * v / (v + 1)
		if cmplx.IsNaN(d) || cmplx.IsInf(d) {
			break
		}
		v -= d
		if cmplx.Abs(d) < 1e-15*cmplx.Abs(v) {
			break
		}
	}
	return point(v)
}

func realPart(v complex128) float64 { return real(v) }

// inside reports that the ball a lies inside b.
func inside(a, b Real) bool {
	d := Ctx{Prec: max(a.mid.Prec(), b.mid.Prec()) + 64}.sub(Real{mid: a.mid}, Real{mid: b.mid})
	return d.upper().add(a.rad).cmp(b.rad) < 0
}

func (c Ctx) lambertPrincipal(v Complex, onCut bool) bool {
	low := c
	eta := absBall(v.Im)
	if v.IsReal() {
		sign, known := low.add(v.Re, Int(1)).sign()
		return known && sign > 0
	}
	if sign, known := low.sub(low.pi(), eta).sign(); !known || sign < 0 {
		return false
	}
	if onCut {
		sign, known := v.Im.sign()
		return known && sign > 0
	}
	if eta.lower().f == 0 {
		sign, known := low.add(v.Re, Int(1)).sign() // -eta*cot(eta) >= -1
		if known && sign > 0 {
			// -eta*cot(eta) <= -1 + eta^2/2 for |eta| <= 1
			return low.sub(low.add(v.Re, Int(1)), shift(low.mul(eta, eta), -1)).lower().f != 0
		}
		return false
	}
	s, co := low.sinCos(eta)
	if s.HasZero() {
		return false
	}
	sign, known := low.add(v.Re, low.div(low.mul(eta, co), s)).sign()
	return known && sign > 0
}

// lambertApprox is an approximation of W_0(z), without a bound.
func (c Ctx) lambertApprox(z Complex, onCut bool) Complex {
	point := func(a Complex) Complex { return Complex{Real{mid: a.Re.mid}, Real{mid: a.Im.mid}} }
	low := Ctx{64, c.work}
	var start complex128
	x := z.approx()
	switch size := z.log2(); {
	case size > 100 || size < -100:
		if size < 0 {
			return point(c.Sub(z, c.Mul(z, z)))
		}
		l := low.Log(z).approx()
		start = l - cmplx.Log(l)
	default:
		p := cmplx.Sqrt(2 * (math.E*x + 1))
		// Beside the cut log(1+z) is nearly real, and the iteration would stay near the real axis, where there is no
		// root. The series at -1/e starts on the right side: Im W_0(z) has the sign of Im z.
		besideCut := onCut || real(x) < 0 && math.Abs(imag(x)) < -real(x)/8
		switch {
		case cmplx.Abs(math.E*x+1) < 0.3 || besideCut && real(x) > -3:
			start = -1 + p - p*p/3 + 11*p*p*p/72
			switch {
			case onCut:
				start = complex(real(start), math.Abs(imag(start)))
			case besideCut:
				start = complex(real(start), math.Copysign(imag(start), imag(x)))
			}
			if edge := low.addInt(low.scale(z, low.exp(Int(1))), 1); edge.log2() < -30 {
				edge = c.addInt(c.scale(z, c.exp(Int(1))), 1)
				q := c.Sqrt(shiftC(edge, 1))
				return c.lambertNewton(point(z), point(c.Sub(c.addInt(q, -1), c.divReal(c.Mul(q, q), Int(3)))))
			}
		case cmplx.Abs(x) > 3:
			l := cmplx.Log(x)
			start = l - cmplx.Log(l)
		default:
			start = cmplx.Log(1 + x)
			if cmplx.IsInf(start) || cmplx.IsNaN(start) {
				start = complex(0.5, 0.5)
			}
		}
		for range 60 { // Halley
			e := cmplx.Exp(start)
			f := start*e - x
			d := f / (e*(start+1) - (start+2)*f/(2*start+2))
			if cmplx.IsNaN(d) || cmplx.IsInf(d) {
				break
			}
			start -= d
			if cmplx.Abs(d) < 1e-15*cmplx.Abs(start) {
				break
			}
		}
	}
	return c.lambertNewton(point(z), Complex{Float(real(start)), Float(imag(start))})
}

func (c Ctx) lambertNewton(z, v Complex) Complex {
	for range bitsOf(int(c.Prec)) + 4 {
		e := c.Exp(v)
		d := c.addInt(v, 1)
		if d.HasZero() {
			stop(Precision, "an argument cannot be told from the branch point -1/e")
		}
		step := c.Div(c.Sub(v, c.Div(z, e)), d)
		v = c.Sub(v, step)
		v = Complex{Real{mid: new(big.Float).Copy(v.Re.mid)}, Real{mid: new(big.Float).Copy(v.Im.mid)}}
		if step.log2() < v.log2()-float64(c.Prec)*0.9 {
			break
		}
	}
	return v
}
