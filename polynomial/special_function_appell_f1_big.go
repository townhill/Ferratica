package polynomial

// Appell's F1(al; be, bp; al+1; X, Y) at 256 bits and beyond, on the principal branch (the continuation
// along the ray t -> (tX, tY) from the origin, defined on (C \ [1,+inf))^2: the convention of
// cmplxAppellF1Gamma1), for the high-precision recheck of the complex-AD certificate (RUBI batch 22 round 2,
// family F: the float64 sweep cannot decide an F1 answer whose derivative cancels against a small
// integrand, e.g. cot(e+f*x)^3*(a+a*sin(e+f*x))^m).
//
// METHOD. Let g(t) = F1(al; be, bp; al+1; tX, tY). Termwise from the double series NIST Handbook 16.13.1,
// with (al)_N/(al+1)_N = al/(al+N), d/dt [t^al g(t)] = al t^(al-1) h(t) with
//
//	h(t) = (1 - tX)^(-be) (1 - tY)^(-bp)
//
// (the two binomial series 15.4.6), i.e. t g' + al g = al h. Inside max(|X|,|Y|) <= 1/2 the series is summed
// directly. Beyond it, (g, h) is carried along the real segment t in [t0, 1], t0 = 1/(2 max(|X|,|Y|)),
// by Taylor steps about the current point t_c, s = t - t_c, of the two linear equations
//
//	(1 - tX)(1 - tY) h' = [be X (1 - tY) + bp Y (1 - tX)] h,    t g' + al g = al h,
//
// the first the logarithmic derivative of h, the second the equation above. Writing A = 1 - t_c X,
// B = 1 - t_c Y, p0 = A B, p1 = -(A Y + B X), p2 = X Y, r0 = be X B + bp Y A, r1 = -(be + bp) X Y, the
// coefficients of s^n give
//
//	p0 (n+1) h_(n+1) = (r0 - p1 n) h_n + (r1 - p2 (n-1)) h_(n-1),
//	t_c (n+1) g_(n+1) = al h_n - (n + al) g_n.
//
// The local series converge for |s| < min(t_c, |1/X - t_c|, |1/Y - t_c|), the distance to the singular
// points, and each step is at most half of that. No gamma function and no connection formula is used, so
// al complex, al negative non-integer and be, bp anything are all covered; the only exclusions are al a
// nonpositive integer (gamma = al+1 a nonpositive integer, or al = 0), and X or Y on the cut [1, +inf) or
// within 1e-6 of 1. A decline is never a value.

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

const (
	appellBigMaxSteps = 800
	appellBigMaxTerms = 4000
	appellBigGuard    = 96
)

// appellBigSeriesAtOrigin sums the double series 16.13.1 for max(|X|,|Y|) <= 1/2 (blocks by total degree).
func appellBigSeriesAtOrigin(al, be, bp, X, Y bigC, prec uint) (bigC, bool) {
	deg := 2*int(prec) + 64
	a := make([]bigC, deg+1)
	b := make([]bigC, deg+1)
	a[0], b[0] = bigCInt(prec, 1), bigCInt(prec, 1)
	for i := 0; i < deg; i++ {
		fi := bigCInt(prec, int64(i))
		ra, ok1 := be.add(fi).div(bigCInt(prec, int64(i+1)))
		rb, ok2 := bp.add(fi).div(bigCInt(prec, int64(i+1)))
		if !ok1 || !ok2 {
			return bigC{}, false
		}
		a[i+1], b[i+1] = a[i].mul(X).mul(ra), b[i].mul(Y).mul(rb)
	}
	sum := bigCInt(prec, 0)
	small := 0
	for d := 0; d <= deg; d++ {
		block := bigCInt(prec, 0)
		for m := 0; m <= d; m++ {
			block = block.add(a[m].mul(b[d-m]))
		}
		coef, ok := al.div(al.add(bigCInt(prec, int64(d))))
		if !ok {
			return bigC{}, false
		}
		block = block.mul(coef)
		sum = sum.add(block)
		if block.isZero() || block.log2Abs() < sum.log2Abs()-float64(prec)-4 {
			small++
			if small >= 3 {
				return sum, true
			}
		} else {
			small = 0
		}
	}
	return bigC{}, false
}

// appellBigPowerSeries is (1 - z)^(-s) = sum (s)_k/k! z^k for |z| <= 1/2.
func appellBigPowerSeries(s, z bigC, prec uint) (bigC, bool) {
	sum, term := bigCInt(prec, 1), bigCInt(prec, 1)
	for k := 0; k < 2*int(prec)+64; k++ {
		ratio, ok := s.add(bigCInt(prec, int64(k))).div(bigCInt(prec, int64(k+1)))
		if !ok {
			return bigC{}, false
		}
		term = term.mul(z).mul(ratio)
		sum = sum.add(term)
		if term.isZero() || term.log2Abs() < sum.log2Abs()-float64(prec)-4 {
			return sum, true
		}
	}
	return bigC{}, false
}

// appellBigStep advances (g, h) from t_c by the step dt (both complex: the path leaves the real segment
// only to pass below a singular point on it, bigAppellF1G1Cut).
func appellBigStep(al, be, bp, X, Y bigC, tcC, s bigC, g, h bigC, prec uint) (bigC, bigC, bool) {
	one := bigCInt(prec, 1)
	A, B := one.sub(tcC.mul(X)), one.sub(tcC.mul(Y))
	p0 := A.mul(B)
	p1 := A.mul(Y).add(B.mul(X)).scaleInt(-1)
	p2 := X.mul(Y)
	r0 := be.mul(X).mul(B).add(bp.mul(Y).mul(A))
	r1 := be.add(bp).mul(p2).scaleInt(-1)
	gn, hn, hPrev := g, h, bigCInt(prec, 0)
	gSum, sPow := g, bigCInt(prec, 1)
	small := 0
	for n := int64(0); n < appellBigMaxTerms; n++ {
		nBig := bigCInt(prec, n)
		hNum := r0.sub(p1.scaleInt(n)).mul(hn).add(r1.sub(p2.scaleInt(n - 1)).mul(hPrev))
		hNext, ok := hNum.div(p0.scaleInt(n + 1))
		if !ok {
			return bigC{}, bigC{}, false
		}
		gNum := al.mul(hn).sub(nBig.add(al).mul(gn))
		gNext, ok := gNum.div(tcC.scaleInt(n + 1))
		if !ok {
			return bigC{}, bigC{}, false
		}
		sPow = sPow.mul(s)
		term := gNext.mul(sPow)
		gSum = gSum.add(term)
		gn, hPrev, hn = gNext, hn, hNext
		h = h.add(hNext.mul(sPow))
		if term.isZero() || term.log2Abs() < gSum.log2Abs()-float64(prec)-4 {
			small++
			if small >= 4 {
				return gSum, h, true
			}
		} else {
			small = 0
		}
	}
	return bigC{}, bigC{}, false
}

// bigAppellF1G1 is F1(al; be, bp; al+1; X, Y) to about prec bits.
func bigAppellF1G1(al, be, bp, X, Y bigC, prec uint) (bigC, bool) {
	return bigAppellF1G1Cut(al, be, bp, X, Y, prec, false)
}

// appellAlong carries (g, h) from the point from to the point to of the t-plane along the straight segment,
// by steps of at most half the distance to the singular points 0, 1/X and 1/Y.
func appellAlong(al, be, bp, X, Y bigC, xc, yc complex128, from, to bigC, g, h bigC, work uint) (bigC, bigC, bool) {
	end := to.complex128()
	tc := from
	for step := 0; step < appellBigMaxSteps; step++ {
		here := tc.complex128()
		radius := cmplx.Abs(here)
		for _, z := range []complex128{xc, yc} {
			if z != 0 {
				radius = math.Min(radius, cmplx.Abs(1/z-here))
			}
		}
		if radius < 1e-9 {
			return bigC{}, bigC{}, false
		}
		remaining := cmplx.Abs(end - here)
		if remaining == 0 {
			return g, h, true
		}
		last := remaining <= radius/2
		next := to
		if !last {
			next = tc.add(newBigC(work, (end-here)/complex(remaining, 0)*complex(radius/2, 0)))
		}
		var ok bool
		if g, h, ok = appellBigStep(al, be, bp, X, Y, tc, next.sub(tc), g, h, work); !ok {
			return bigC{}, bigC{}, false
		}
		if last {
			return g, h, true
		}
		tc = next
	}
	return bigC{}, bigC{}, false
}

// bigAppellF1G1Cut is bigAppellF1G1 with a choice for an argument ON the cut (1, +inf): with onCut it is
// the limit from below in that argument (in both, when both are on it), and without it a decline.
//
// The convention and its reason are bigHyp2F1Cut's: the factor (1 - tX)^(-be) of h is read with
// arg(1 - X) = +pi, the closed-on-top value of 1 - X. In the t-plane an argument X > 1 puts the singular
// point 1/X on the path [t0, 1], and X - i0 puts it just ABOVE the path, so the path passes BELOW it: it
// leaves the segment at 1/X - rho, goes to 1/X - i*rho and returns at 1/X + rho. rho is half the distance
// from 1/X to the nearest of the other singular point, the start t0 and the end 1, so the detour encloses
// nothing else and the continuation is the one the straight ray defines for X - i0.
func bigAppellF1G1Cut(al, be, bp, X, Y bigC, prec uint, onCut bool) (bigC, bool) {
	work := prec + appellBigGuard
	al, be, bp, X, Y = al.withPrec(work), be.withPrec(work), bp.withPrec(work), X.withPrec(work), Y.withPrec(work)
	if bigCIsNonPositiveInteger(al) {
		return bigC{}, false
	}
	xc, yc := X.complex128(), Y.complex128()
	var cuts []float64 // the singular points 1/X, 1/Y that lie on the path
	for _, z := range []complex128{xc, yc} {
		if cmplx.IsInf(z) || cmplx.IsNaN(z) || cmplx.Abs(z-1) < 1e-6 {
			return bigC{}, false
		}
		if imag(z) == 0 && real(z) >= 1 {
			if !onCut {
				return bigC{}, false
			}
			cuts = append(cuts, 1/real(z))
		}
	}
	m := math.Max(cmplx.Abs(xc), cmplx.Abs(yc))
	if m <= 0.5 {
		return appellBigSeriesAtOrigin(al, be, bp, X, Y, work)
	}
	zero := new(big.Float).SetPrec(work)
	t0f := 0.5 / m
	t0 := new(big.Float).SetPrec(work).SetFloat64(t0f)
	x0, y0 := X.mul(bigC{t0, zero}), Y.mul(bigC{t0, zero})
	g, ok := appellBigSeriesAtOrigin(al, be, bp, x0, y0, work)
	if !ok {
		return bigC{}, false
	}
	h1, ok1 := appellBigPowerSeries(be, x0, work)
	h2, ok2 := appellBigPowerSeries(bp, y0, work)
	if !ok1 || !ok2 {
		return bigC{}, false
	}
	h := h1.mul(h2)
	// The waypoints: a detour below each singular point on the path, in increasing order, then the end 1.
	if len(cuts) == 2 && cuts[0] > cuts[1] {
		cuts[0], cuts[1] = cuts[1], cuts[0]
	}
	if len(cuts) == 2 && cuts[0] == cuts[1] {
		cuts = cuts[:1]
	}
	var path []bigC
	for i, t := range cuts {
		rho := math.Min(t-t0f, 1-t)
		for _, z := range []complex128{xc, yc} {
			if d := cmplx.Abs(1/z - complex(t, 0)); z != 0 && d > 0 {
				rho = math.Min(rho, d)
			}
		}
		if i > 0 {
			rho = math.Min(rho, t-cuts[i-1])
		}
		rho /= 2
		if rho < 1e-9 {
			return bigC{}, false
		}
		path = append(path, newBigC(work, complex(t-rho, 0)), newBigC(work, complex(t, -rho)), newBigC(work, complex(t+rho, 0)))
	}
	path = append(path, bigCInt(work, 1))
	tc := bigC{t0, zero}
	for _, next := range path {
		if g, h, ok = appellAlong(al, be, bp, X, Y, xc, yc, tc, next, g, h, work); !ok {
			return bigC{}, false
		}
		tc = next
	}
	return g, true
}

// bigKernelMemo is what the evaluations of one certificate or sample share: the values of Appell's F1, and the work that
// the kernels of package ball have taken (preExactKernelBudget).
type bigKernelMemo struct {
	appell   bigAppellMemo
	ballWork int64
}

func newBigKernelMemo() *bigKernelMemo { return &bigKernelMemo{appell: bigAppellMemo{}} }

// bigAppellMemo keeps values of bigAppellF1G1 at rsBigPrec by the EXACT bits of (al, be, bp, X, Y). The kernel
// is a pure function of those arguments: it reads nothing of the environment, and in particular not the
// jitter of the lift-sensitivity pass. So a hit returns the very value a second evaluation would compute.
// A jittered ARGUMENT has other bits and misses. One certificate asks for the same value many times: an
// answer of 16 terms over 4 distinct F1 evaluates each four times, and every sample is evaluated three times
// (once plain, twice jittered), about 0.15 s each at 352 working bits (Ferratica-zmfog).
type bigAppellMemo map[string]bigAppellMemoEntry

type bigAppellMemoEntry struct {
	value bigC
	ok    bool
}

func bigAppellMemoKey(args ...bigC) string {
	var b strings.Builder
	for _, a := range args {
		// 'p' with precision 0 is the exact mantissa and binary exponent.
		b.WriteString(a.re.Text('p', 0))
		b.WriteByte(',')
		b.WriteString(a.im.Text('p', 0))
		b.WriteByte(';')
	}
	return b.String()
}

// appellF1G1 is bigAppellF1G1 at rsBigPrec through env.kernels. The stored value is copied out, so a
// caller cannot alter it.
func (env *rsBigEnv) appellF1G1(al, be, bp, X, Y bigC) (bigC, bool) {
	if env.kernels == nil {
		return bigAppellF1G1Cut(al, be, bp, X, Y, rsBigPrec, env.cutValues)
	}
	key := bigAppellMemoKey(al, be, bp, X, Y)
	entry, hit := env.kernels.appell[key]
	if !hit {
		entry.value, entry.ok = bigAppellF1G1Cut(al, be, bp, X, Y, rsBigPrec, env.cutValues)
		env.kernels.appell[key] = entry
	}
	if !entry.ok {
		return bigC{}, false
	}
	return bigC{new(big.Float).Copy(entry.value.re), new(big.Float).Copy(entry.value.im)}, true
}

// evalAppellF1 is AppellF1(al, be, bp, ga, X, Y) with ga = al+1 in the 256-bit environment, and its
// derivative F_X X' + F_Y Y' with F_X = al be/(al+1) F1(al+1; be+1, bp; al+2; X, Y) (and F_Y alike), which
// stay in the gamma = alpha+1 family.
func (env *rsBigEnv) evalAppellF1(n *ast.CallExpr) (rsBigDual, bool) {
	var args [6]rsBigDual
	for i, e := range n.Args {
		v, ok := env.eval(e)
		if !ok || (i < 4 && !v.d.isZero()) {
			return rsBigDual{}, false
		}
		args[i] = v
	}
	in := func(v rsBigComplex) bigC { return bigC{v.re, v.im} }
	out := func(v bigC) rsBigComplex { return rsBigComplex{rsBFloat().Set(v.re), rsBFloat().Set(v.im)} }
	al, be, bp, ga := in(args[0].v), in(args[1].v), in(args[2].v), in(args[3].v)
	if d := ga.sub(al).sub(bigCInt(rsBigPrec, 1)); d.log2Abs() > -float64(rsBigPrec)/2 && !d.isZero() {
		return rsBigDual{}, false // gamma != al+1
	}
	X, Y := in(args[4].v), in(args[5].v)
	one := bigCInt(rsBigPrec, 1)
	f, ok := env.appellF1G1(al, be, bp, X, Y)
	if !ok {
		return rsBigDual{}, false
	}
	if d, ok := env.appellF1ScalingDerivative(al, be, bp, f, args[4], args[5]); ok {
		return rsBigDual{out(f), d}, true
	}
	deriv := bigCInt(rsBigPrec, 0)
	al1 := al.add(one)
	if !args[4].d.isZero() && !be.isZero() {
		g, okG := env.appellF1G1(al1, be.add(one), bp, X, Y)
		c, okC := al.mul(be).div(al1)
		if !okG || !okC {
			return rsBigDual{}, false
		}
		deriv = deriv.add(c.mul(g).mul(in(args[4].d)))
	}
	if !args[5].d.isZero() && !bp.isZero() {
		g, okG := env.appellF1G1(al1, be, bp.add(one), X, Y)
		c, okC := al.mul(bp).div(al1)
		if !okG || !okC {
			return rsBigDual{}, false
		}
		deriv = deriv.add(c.mul(g).mul(in(args[5].d)))
	}
	return rsBigDual{out(f), out(deriv)}, true
}

const (
	// appellScalingToleranceExp: X'/X and Y'/Y that agree to 2^-180 are one number. A rounding pass (rsBigEnv.roundJitterExp)
	// moves each by a few units of 2^-200.
	appellScalingToleranceExp = -180
	// appellScalingMinExp bounds |X| and |Y| below, by 2^-16: the difference in the formula loses that many bits.
	appellScalingMinExp = -16
)

// appellF1ScalingDerivative is the derivative of f = F1(al; be, bp; al+1; X, Y) when X and Y are multiples of ONE function,
// X'/X = Y'/Y = r, as in every answer with the arguments k1*x^n and k2*x^n. It needs no other value of F1, where the
// general formula needs two. From t^al*F1(tX, tY) = al*int_0^t v^(al-1)*(1-vX)^(-be)*(1-vY)^(-bp) dv (NIST Handbook
// 16.15.1 with gamma = al+1, v = tu), the derivative at t = 1 gives
//
//	X*F_X + Y*F_Y = al*((1-X)^(-be)*(1-Y)^(-bp) - F),      and f' = r*(X*F_X + Y*F_Y).
//
// Both sides are analytic in al and in the cut plane, so it holds without the condition Re al > 0 of the integral. It is
// declined on the cut [1, inf), where the powers are read by the convention of bigAppellF1G1Cut.
func (env *rsBigEnv) appellF1ScalingDerivative(al, be, bp, f bigC, X, Y rsBigDual) (rsBigComplex, bool) {
	one := rsBigOne()
	for _, z := range []rsBigDual{X, Y} {
		if z.v.isZero() || rsBigAbs(z.v).MantExp(nil) < appellScalingMinExp || z.v.im.Sign() == 0 && z.v.re.Cmp(one.re) >= 0 {
			return rsBigComplex{}, false
		}
	}
	rate, okX := rsBigDiv(X.d, X.v)
	other, okY := rsBigDiv(Y.d, Y.v)
	if !okX || !okY || rate.isZero() {
		return rsBigComplex{}, false
	}
	if gap := rsBigAbs(rsBigSub(rate, other)); gap.Sign() != 0 && gap.MantExp(nil) > rsBigAbs(rate).MantExp(nil)+appellScalingToleranceExp {
		return rsBigComplex{}, false
	}
	logX, okX := env.bigLog(rsBigSub(one, X.v))
	logY, okY := env.bigLog(rsBigSub(one, Y.v))
	if !okX || !okY {
		return rsBigComplex{}, false
	}
	powers, ok := env.bigExp(rsBigNeg(rsBigAdd(rsBigMul(rsBigFromBigC(be), logX), rsBigMul(rsBigFromBigC(bp), logY))))
	if !ok {
		return rsBigComplex{}, false
	}
	return rsBigMul(rsBigMul(rate, rsBigFromBigC(al)), rsBigSub(powers, rsBigFromBigC(f))), true
}
