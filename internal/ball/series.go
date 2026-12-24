package ball

import "math"

// maxSeriesSize bounds |z| in the series of an entire function: the sum then needs about 3*|z| bits and terms.
const maxSeriesSize = 60000

// hypergeometricSeries is sum_k (a_1)_k...(a_p)_k/((b_1)_k...(b_q)_k)*z^k/k! (NIST 16.2.1), for p <= q, or p = q+1
// and |z| < 1, or a series that ends. With moments > 1 it also gives sum_k k^i*(term k) for i < moments.
//
// The tail. For j > |b| the ratio of term j+1 to term j is at most
// |z|*prod_i (1 + (|a_i|+B_i)/(j-B_i))*prod 1/(j-B) with the bounds B of the q+1 denominators (|b|, and -1 for k!),
// which falls with j. Once it is rho < 1 the terms from j on sum to at most |term j|/(1-rho). For the moments the ratio
// has the further factor (1+1/j)^i, which falls too.
func (c Ctx) hypergeometricSeries(as, bs []Complex, z Complex, moments int) []Complex {
	c.tick(8)
	zero := make([]Complex, moments)
	for i := range zero {
		zero[i] = FromInt(0)
	}
	sums := zero
	sums[0] = FromInt(1)
	if z.IsZero() {
		return sums
	}
	size := z.upper().float()
	upper := make([]float64, len(as))
	for i, a := range as {
		upper[i] = a.upper().float() * upward
	}
	below := make([]float64, len(bs)+1)
	below[len(bs)] = -1
	for i, b := range bs {
		below[i] = b.upper().float() * upward
	}
	real := z.IsReal()
	for _, p := range [][]Complex{as, bs} {
		for _, v := range p {
			real = real && v.IsReal()
		}
	}
	term := FromInt(1)
	// The terms are bounded apart from their balls, whose radii fall more slowly for a complex z.
	bound, largest := pow2(0), pow2(0)
	for k := int64(0); ; k++ {
		c.tick(4 * (len(as) + len(bs) + 1))
		for _, a := range as {
			factor := c.addInt(a, k)
			term = c.Mul(term, factor)
			bound = bound.mul(factor.upper())
		}
		if term.IsZero() {
			return sums // the series ends
		}
		for _, b := range bs {
			d := c.addInt(b, k)
			if d.IsZero() {
				stop(Undefined, "a lower parameter is 0 or a negative integer")
			}
			term = c.Div(term, d)
			bound = bound.div(d.lower())
		}
		term = c.divReal(c.Mul(term, z), Int(k+1))
		bound = bound.mul(z.upper()).div(Int(k + 1).lower())
		// term is term k+1
		power := Int(1)
		weighted := term
		for i := range moments {
			if i > 0 {
				power = c.mulInt(power, k+1)
				weighted = c.scale(term, power)
			}
			sums[i] = c.Add(sums[i], weighted)
		}
		now := bound
		if moments > 1 {
			now = now.mul(magFloat(math.Pow(float64(k+1), float64(moments-1)) * upward))
		}
		largest = magMax(largest, now)
		if now.log2() > largest.log2()-float64(c.Prec) && now.f != 0 {
			continue
		}
		j := float64(k + 1)
		rho := size * math.Pow(1+1/j, float64(moments-1)) * (1 + 1e-9)
		for i, b := range below {
			if j-b <= 0.5 {
				rho = math.Inf(1)
				break
			}
			if i < len(as) {
				rho *= 1 + (upper[i]+b)/(j-b)
			} else {
				rho /= j - b
			}
		}
		if len(as) > len(below) || !(rho < 1-1e-6) {
			if k > 1<<26 {
				stop(Unsupported, "the hypergeometric series does not converge")
			}
			continue
		}
		tail := now.mul(magFloat(rho / (1 - rho)))
		for i := range sums {
			sums[i] = sums[i].widenLike(tail, real)
		}
		return sums
	}
}

func (c Ctx) hyp(as, bs []Complex, z Complex) Complex { return c.hypergeometricSeries(as, bs, z, 1)[0] }

// entire checks the size of the argument of an entire function's series, and gives it as a float64.
func entire(z Complex) float64 {
	r := z.upper().float()
	if !(r < maxSeriesSize) {
		stop(Limit, "the argument is too large")
	}
	return r
}

func half() Complex { return FromReal(Float(0.5)) }

const bitsPerE = 1.4426950408889634 // log2 e
