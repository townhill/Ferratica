package polynomial

// Rigorous real-interval arithmetic for the constructibility decision (Ferratica-px7xq).
//
// The exact decision procedure in constructibility_algebraic.go builds, for every algebraic
// subexpression, an annihilating polynomial over Q and then has to choose WHICH irreducible factor
// of it the subexpression is a root of. That choice is made by enclosing the subexpression's real
// value in an interval [lo, hi] and keeping the factors whose interval enclosure contains 0: a
// factor whose enclosure excludes 0 provably does not vanish at the value. Nothing here is an
// approximation that decides anything on its own: an enclosure is either wide enough to separate
// the factors (the choice is then proved) or it is not (the caller raises the precision, and
// finally declines with "unknown").
//
// Endpoints are exact big.Rat values on the dyadic grid Z / 2^p, rounded OUTWARD after every
// product, quotient and root, so every enclosure contains the true value. Sums and differences of
// grid points stay on the grid and need no rounding.

import (
	"errors"
	"math/big"
	"sync"
)

var (
	// errCvPrecision: the enclosure straddles a point the operation cannot cross (0 for a quotient
	// or a root). It is not a verdict; the caller retries at a larger precision.
	errCvPrecision = errors.New("interval enclosure too coarse; more precision is needed")
	// errCvComplex: the value is not a real number (a root of a negative number, a complex literal).
	errCvComplex = errors.New("value is not a real number on the principal branch")
)

// cvIv is the closed real interval [lo, hi].
type cvIv struct{ lo, hi *big.Rat }

func cvPow2(p uint) *big.Int { return new(big.Int).Lsh(big.NewInt(1), p) }

// cvGridFloor returns floor(x * 2^p) / 2^p.
func cvGridFloor(x *big.Rat, p uint) *big.Rat {
	num := new(big.Int).Lsh(x.Num(), p)
	q := new(big.Int).Div(num, x.Denom()) // Euclidean division, the divisor is positive: a floor
	return new(big.Rat).SetFrac(q, cvPow2(p))
}

// cvGridCeil returns ceil(x * 2^p) / 2^p.
func cvGridCeil(x *big.Rat, p uint) *big.Rat {
	num := new(big.Int).Lsh(x.Num(), p)
	num.Neg(num)
	q := new(big.Int).Div(num, x.Denom())
	q.Neg(q)
	return new(big.Rat).SetFrac(q, cvPow2(p))
}

func cvIvPoint(q *big.Rat) cvIv {
	return cvIv{lo: new(big.Rat).Set(q), hi: new(big.Rat).Set(q)}
}

// cvIvOf encloses [lo, hi] on the grid 2^-p (outward rounding).
func cvIvOf(lo, hi *big.Rat, p uint) cvIv {
	return cvIv{lo: cvGridFloor(lo, p), hi: cvGridCeil(hi, p)}
}

func (a cvIv) add(b cvIv) cvIv {
	return cvIv{lo: new(big.Rat).Add(a.lo, b.lo), hi: new(big.Rat).Add(a.hi, b.hi)}
}

func (a cvIv) neg() cvIv {
	return cvIv{lo: new(big.Rat).Neg(a.hi), hi: new(big.Rat).Neg(a.lo)}
}

func (a cvIv) containsZero() bool { return a.lo.Sign() <= 0 && a.hi.Sign() >= 0 }

func (a cvIv) mul(b cvIv, p uint) cvIv {
	prods := [4]*big.Rat{
		new(big.Rat).Mul(a.lo, b.lo), new(big.Rat).Mul(a.lo, b.hi),
		new(big.Rat).Mul(a.hi, b.lo), new(big.Rat).Mul(a.hi, b.hi),
	}
	lo, hi := prods[0], prods[0]
	for _, x := range prods[1:] {
		if x.Cmp(lo) < 0 {
			lo = x
		}
		if x.Cmp(hi) > 0 {
			hi = x
		}
	}
	return cvIvOf(lo, hi, p)
}

// sqr is the square of the interval; it is tighter than mul(a, a) when a straddles 0.
func (a cvIv) sqr(p uint) cvIv {
	l2 := new(big.Rat).Mul(a.lo, a.lo)
	h2 := new(big.Rat).Mul(a.hi, a.hi)
	hi := h2
	if l2.Cmp(h2) > 0 {
		hi = l2
	}
	lo := new(big.Rat)
	if a.lo.Sign() > 0 {
		lo = l2
	} else if a.hi.Sign() < 0 {
		lo = h2
	}
	return cvIvOf(lo, hi, p)
}

// inv is 1/a, defined when a excludes 0.
func (a cvIv) inv(p uint) (cvIv, error) {
	if a.containsZero() {
		return cvIv{}, errCvPrecision
	}
	lo := new(big.Rat).Inv(a.hi)
	hi := new(big.Rat).Inv(a.lo)
	return cvIvOf(lo, hi, p), nil
}

// cvIntRootFloor returns floor(m^(1/n)) for m >= 0, n >= 1, by the integer Newton iteration
// x <- ((n-1) x + floor(m / x^(n-1))) / n started above the root: the iterates decrease strictly
// until they reach the floor, where the next step does not decrease.
func cvIntRootFloor(m *big.Int, n int) *big.Int {
	if m.Sign() <= 0 {
		return new(big.Int)
	}
	if n == 1 {
		return new(big.Int).Set(m)
	}
	if n == 2 {
		return new(big.Int).Sqrt(m)
	}
	x := new(big.Int).Lsh(big.NewInt(1), uint(m.BitLen()/n+1)) // x^n > m
	nn := big.NewInt(int64(n))
	nm1 := big.NewInt(int64(n - 1))
	for {
		xp := new(big.Int).Exp(x, nm1, nil) // x^(n-1)
		y := new(big.Int).Div(m, xp)
		y.Add(y, new(big.Int).Mul(nm1, x))
		y.Div(y, nn)
		if y.Cmp(x) >= 0 {
			return x
		}
		x = y
	}
}

// cvRootBound returns a grid point below (up == false) or above (up == true) x^(1/n), x >= 0.
func cvRootBound(x *big.Rat, n int, p uint, up bool) *big.Rat {
	shift := uint(n) * p
	num := new(big.Int).Lsh(x.Num(), shift)
	var m *big.Int
	if up {
		m = new(big.Int).Neg(new(big.Int).Div(new(big.Int).Neg(num), x.Denom())) // ceil(num / den)
	} else {
		m = new(big.Int).Div(num, x.Denom())
	}
	r := cvIntRootFloor(m, n)
	if up && new(big.Int).Exp(r, big.NewInt(int64(n)), nil).Cmp(m) < 0 {
		r.Add(r, big.NewInt(1))
	}
	return new(big.Rat).SetFrac(r, cvPow2(p))
}

// cvIvRoot is the real n-th root of an interval lying in [0, inf).
func cvIvRoot(a cvIv, n int, p uint) (cvIv, error) {
	if a.hi.Sign() < 0 {
		return cvIv{}, errCvComplex
	}
	if a.lo.Sign() < 0 {
		return cvIv{}, errCvPrecision
	}
	return cvIv{lo: cvRootBound(a.lo, n, p, false), hi: cvRootBound(a.hi, n, p, true)}, nil
}

// cvPolyIv evaluates the polynomial (ascending coefficients) on the interval x by Horner's rule.
// The result encloses {f(t) : t in x}; it overestimates (the dependency problem) but converges to
// f(x) as the width of x goes to 0.
func cvPolyIv(c []*big.Rat, x cvIv, p uint) cvIv {
	acc := cvIvPoint(c[len(c)-1])
	for i := len(c) - 2; i >= 0; i-- {
		acc = acc.mul(x, p).add(cvIvPoint(c[i]))
	}
	return acc
}

// ---------------------------------------------------------------------------------------------
// pi and cos(r*pi), rigorous
// ---------------------------------------------------------------------------------------------

var cvPiCache = struct {
	mu sync.Mutex
	m  map[uint]cvIv
}{m: map[uint]cvIv{}}

// cvAtanInvBounds returns rational bounds lo <= atan(1/k) <= hi with hi - lo < 2^-(p+8).
// atan(1/k) = sum_i (-1)^i / ((2i+1) k^(2i+1)) is alternating with strictly decreasing terms, so the
// value lies between two consecutive partial sums.
func cvAtanInvBounds(k int64, p uint) (*big.Rat, *big.Rat) {
	eps := new(big.Rat).SetFrac(big.NewInt(1), cvPow2(p+8))
	kk := big.NewInt(k)
	k2 := new(big.Int).Mul(kk, kk)
	pw := new(big.Int).Set(kk) // k^(2i+1)
	sum := new(big.Rat)
	for i := int64(0); ; i++ {
		term := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Mul(big.NewInt(2*i+1), pw))
		if i%2 == 0 {
			sum.Add(sum, term)
		} else {
			sum.Sub(sum, term)
		}
		pw = new(big.Int).Mul(pw, k2)
		next := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Mul(big.NewInt(2*i+3), pw))
		if next.Cmp(eps) < 0 {
			other := new(big.Rat)
			if (i+1)%2 == 0 {
				other.Add(sum, next)
			} else {
				other.Sub(sum, next)
			}
			if other.Cmp(sum) < 0 {
				return other, new(big.Rat).Set(sum)
			}
			return new(big.Rat).Set(sum), other
		}
	}
}

// cvPiIv encloses pi on the grid 2^-p, by Machin's formula pi = 16 atan(1/5) - 4 atan(1/239).
func cvPiIv(p uint) cvIv {
	cvPiCache.mu.Lock()
	defer cvPiCache.mu.Unlock()
	if v, ok := cvPiCache.m[p]; ok {
		return v
	}
	lo5, hi5 := cvAtanInvBounds(5, p+4)
	lo239, hi239 := cvAtanInvBounds(239, p+4)
	lo := new(big.Rat).Sub(new(big.Rat).Mul(big.NewRat(16, 1), lo5), new(big.Rat).Mul(big.NewRat(4, 1), hi239))
	hi := new(big.Rat).Sub(new(big.Rat).Mul(big.NewRat(16, 1), hi5), new(big.Rat).Mul(big.NewRat(4, 1), lo239))
	v := cvIvOf(lo, hi, p)
	cvPiCache.m[p] = v
	return v
}

// cvCosPiIv encloses cos(r*pi) for rational r on the grid 2^-p.
//
// The angle is reduced exactly (cos has period 2 in r, is even, and cos((1-t)pi) = -cos(t pi)) to
// t in [0, 1/2], and then to u in [0, 1/4] by cos(t pi) = sin((1/2 - t) pi), so x = u*pi < 0.8 and
// the Taylor series converge fast with SMALL arguments: Horner evaluation on an interval multiplies
// the width by about |x|^2 per step, which is a contraction here (an argument near pi/2 would
// amplify a 2^-96 width by 2^30). With |x| < 1, Taylor's theorem with the Lagrange remainder gives
//
//	cos x = sum_{i<N} (-1)^i x^(2i)/(2i)!        + R,  |R| <= 1/(2N)!
//	sin x = sum_{i<N} (-1)^i x^(2i+1)/(2i+1)!    + R,  |R| <= 1/(2N+1)!.
func cvCosPiIv(r *big.Rat, p uint) cvIv {
	one := big.NewRat(1, 1)
	two := big.NewRat(2, 1)
	half := big.NewRat(1, 2)
	quarter := big.NewRat(1, 4)
	t := new(big.Rat).Set(r)
	q := new(big.Rat).Quo(t, two)
	fl := new(big.Int).Div(q.Num(), q.Denom()) // floor(r/2)
	t.Sub(t, new(big.Rat).Mul(two, new(big.Rat).SetInt(fl)))
	if t.Cmp(one) > 0 {
		t.Sub(two, t)
	}
	negate := false
	if t.Cmp(half) > 0 {
		t.Sub(one, t)
		negate = true
	}
	useSin := t.Cmp(quarter) > 0
	u := t
	if useSin {
		u = new(big.Rat).Sub(half, t)
	}
	pi := cvPiIv(p + 8)
	x := cvIvOf(new(big.Rat).Mul(u, pi.lo), new(big.Rat).Mul(u, pi.hi), p) // u >= 0
	y := x.sqr(p)

	delta := 0
	if useSin {
		delta = 1
	}
	// smallest N with 2^(p+4) < (2N+delta)!
	facts := []*big.Int{}
	f := big.NewInt(1)
	for k := 1; k <= delta; k++ {
		f = new(big.Int).Mul(f, big.NewInt(int64(k)))
	}
	facts = append(facts, f) // facts[i] = (2i+delta)!
	n := 0
	for {
		n++
		f = new(big.Int).Mul(f, big.NewInt(int64((2*n+delta-1)*(2*n+delta))))
		facts = append(facts, f)
		if cvPow2(p+4).Cmp(f) < 0 {
			break
		}
	}
	coef := func(i int) *big.Rat {
		c := new(big.Rat).SetFrac(big.NewInt(1), facts[i])
		if i%2 == 1 {
			c.Neg(c)
		}
		return c
	}
	acc := cvIvPoint(coef(n - 1))
	for i := n - 2; i >= 0; i-- {
		acc = acc.mul(y, p).add(cvIvPoint(coef(i)))
	}
	if useSin {
		acc = acc.mul(x, p)
	}
	bound := cvGridCeil(new(big.Rat).SetFrac(big.NewInt(1), facts[n]), p)
	acc = acc.add(cvIv{lo: new(big.Rat).Neg(bound), hi: bound})
	if negate {
		acc = acc.neg()
	}
	return acc
}
