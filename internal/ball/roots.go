package ball

import (
	"math"
	"math/big"
	"math/cmplx"
	"slices"
)

// Roots are the roots of the polynomial sum_k coefficients[k]*z^k, whose leading coefficient is not 0. They must be
// simple. A real root of a polynomial with real coefficients has the imaginary part 0 exactly, and of two conjugate
// roots of one, the one in the upper half-plane stands directly before the other.
//
// For approximations z_1, ..., z_n the discs |z - z_i| <= n*|P(z_i)/(a_n*prod_(j != i) (z_i-z_j))| hold all roots, and a
// disc that is disjoint from the others holds exactly one (Smith 1970; Gerschgorin's theorem for the matrix
// diag(z_i) - (q_j)_(ij), whose characteristic polynomial is P/a_n). With real coefficients the conjugate of the root in a
// disc around a real point lies in that disc too, so the root is real.
func (c Ctx) Roots(coefficients []Complex) []Complex {
	n := len(coefficients) - 1
	if n < 1 {
		stop(Undefined, "a polynomial without roots")
	}
	lead := coefficients[n]
	if lead.HasZero() {
		stop(Precision, "whether a leading coefficient is 0 is not decided")
	}
	w := c.more(32 + 8*float64(n))
	real := true
	middle := make([]Complex, n+1) // P/a_n
	for k, a := range coefficients {
		real = real && a.IsReal()
		middle[k] = w.Div(a, lead)
	}
	z := w.rootApproximations(middle)
	if real {
		// approximations in conjugate pairs
		for i := range z {
			if z[i].Im.mid.Sign() != 0 && z[i].Im.mid.MantExp(nil) < z[i].Re.mid.MantExp(nil)-int(w.Prec)/2 {
				z[i].Im = Int(0)
			}
		}
		slices.SortStableFunc(z, func(a, b Complex) int { return -a.Im.mid.Cmp(b.Im.mid) })
		var ordered []Complex
		for _, r := range z {
			if r.Im.mid.Sign() > 0 {
				ordered = append(ordered, r, r.conj())
			} else if r.Im.mid.Sign() == 0 {
				ordered = append(ordered, r)
			}
		}
		if len(ordered) != n {
			stop(Precision, "the roots of a polynomial could not be separated")
		}
		z = ordered
	}
	radii := make([]Mag, n)
	for i := range z {
		w.tick(8 * n)
		value := FromInt(1)
		product := FromInt(1)
		for k := n - 1; k >= 0; k-- {
			value = w.Add(w.Mul(value, z[i]), middle[k])
		}
		for j := range z {
			if j != i {
				product = w.Mul(product, w.Sub(z[i], z[j]))
			}
		}
		if product.HasZero() {
			stop(Precision, "the roots of a polynomial could not be separated")
		}
		radii[i] = value.upper().div(product.lower()).mul(magFloat(float64(n)))
	}
	for i := range z {
		for j := range i {
			if w.Sub(z[i], z[j]).lower().cmp(radii[i].add(radii[j])) <= 0 {
				stop(Precision, "the roots of a polynomial could not be separated")
			}
		}
	}
	for i := range z {
		z[i] = c.roundC(z[i].widenLike(radii[i], real && z[i].IsReal()))
	}
	return z
}

// rootApproximations runs the iteration of Ehrlich and Aberth on the middle of a monic polynomial, first at 128 bits.
func (c Ctx) rootApproximations(p []Complex) []Complex {
	n := len(p) - 1
	size := 0.0 // Fujiwara's bound of the roots, as a power of 2
	for k := range n {
		if l := p[k].log2(); !math.IsInf(l, -1) {
			size = math.Max(size, l/float64(n-k)+1)
		} else if k == 0 {
			size = math.Max(size, -float64(c.Prec))
		}
	}
	z := make([]Complex, n)
	for i := range z {
		start := cmplx.Rect(0.7, 0.4+2*math.Pi*float64(i)/float64(n))
		z[i] = shiftC(Complex{Float(real(start)), Float(imag(start))}, int(math.Ceil(size)))
	}
	middle := func(a Complex) Complex { return Complex{Real{mid: a.Re.mid}, Real{mid: a.Im.mid}} }
	for prec := uint(min(128, c.Prec)); ; prec = min(2*prec, c.Prec) {
		w := Ctx{prec, c.work}
		for step := 0; ; step++ {
			if step > 40+20*n {
				stop(Precision, "the roots of a polynomial could not be separated")
			}
			largest := math.Inf(-1)
			for i := range z {
				w.tick(12 * n)
				value, slope := FromInt(1), FromInt(0)
				for k := n - 1; k >= 0; k-- {
					slope = middle(w.Add(w.Mul(slope, z[i]), value))
					value = middle(w.Add(w.Mul(value, z[i]), middle(p[k])))
				}
				if value.IsZero() {
					continue
				}
				if slope.IsZero() {
					slope = FromReal(Real{mid: new(big.Float).SetMantExp(big.NewFloat(1), -int(prec))})
				}
				newton := middle(w.Div(value, slope))
				sum := FromInt(0)
				for j := range z {
					if d := w.Sub(z[i], z[j]); j != i && !middle(d).IsZero() {
						sum = middle(w.Add(sum, w.invC(middle(d))))
					}
				}
				below := middle(w.Sub(FromInt(1), w.Mul(newton, sum)))
				if !below.IsZero() {
					newton = middle(w.Div(newton, below))
				}
				z[i] = middle(w.Sub(z[i], newton))
				largest = math.Max(largest, newton.log2()-math.Max(z[i].log2(), size-float64(prec)/2))
			}
			if largest < -float64(prec)*0.6 {
				break
			}
		}
		if prec == c.Prec {
			return z
		}
	}
}
