package polynomial

// Gauss's hypergeometric function with COMPLEX parameters at any precision, on the principal branch
// (the plane cut along [1, +inf), DLMF 15.2.1), for the 256-bit evaluator of the abstract-function check
// (rsBigEnv, integrate_abstract_function_check.go) and for HypergeometricPFQ with p = 2, q = 1 and complex
// parameters (special_function_pfq.go). RUBI batch 26, family B.
//
// METHOD. Inside |z| <= 1/2 the Gauss series 15.2.1 and its termwise derivative (15.5.1). Beyond, the
// function is continued along the ray from 0 to z, which stays in the cut plane because that plane is
// star-shaped about 0, by Taylor steps of the hypergeometric equation 15.10.1,
//
//	z(1-z) w'' + (c - (a+b+1) z) w' - a b w = 0.
//
// With w = sum_k c_k (z - z0)^k the equation gives
//
//	z0(1-z0)(k+2)(k+1) c_(k+2) = -(k+1)((1-2 z0) k + c - (a+b+1) z0) c_(k+1) + (k+a)(k+b) c_k
//
// (collect the coefficient of (z-z0)^k; k(k-1) + (a+b+1)k + ab = (k+a)(k+b)). The local series converges
// in |z - z0| < min(|z0|, |1 - z0|), the distance to the singular points 0 and 1, and every step is at
// most half of that, so the terms decay like 2^(-k). The continuation needs no gamma function and no
// connection formula, so there are no degenerate parameter differences (15.8 with b - a or c - a - b an
// integer); the only exclusions are c a nonpositive integer, where F is undefined, and z on the cut or at
// 1, where the principal value is a convention this evaluator does not choose: both are declines.
//
// The work is done with guard bits beyond the requested precision; a decline (ok=false) is never a value.

import (
	"math"
	"math/big"
	"math/cmplx"

	"ferratica/ast"
)

const (
	hyp2f1GuardBits = 192
	hyp2f1MaxSteps  = 600
	hyp2f1MaxTerms  = 20000
)

func (a bigC) sub(b bigC) bigC {
	return bigC{new(big.Float).Sub(a.re, b.re), new(big.Float).Sub(a.im, b.im)}
}

func (a bigC) scaleInt(n int64) bigC {
	f := new(big.Float).SetPrec(a.re.Prec()).SetInt64(n)
	return bigC{new(big.Float).Mul(a.re, f), new(big.Float).Mul(a.im, f)}
}

func (a bigC) withPrec(prec uint) bigC {
	return bigC{new(big.Float).SetPrec(prec).Set(a.re), new(big.Float).SetPrec(prec).Set(a.im)}
}

func bigCInt(prec uint, n int64) bigC {
	return bigC{new(big.Float).SetPrec(prec).SetInt64(n), new(big.Float).SetPrec(prec)}
}

// bigCIsNonPositiveInteger reports an exact 0, -1, -2, ....
func bigCIsNonPositiveInteger(a bigC) bool {
	return a.im.Sign() == 0 && a.re.Sign() <= 0 && a.re.IsInt()
}

// hyp2f1AtOrigin sums the Gauss series and its derivative at |z| <= 1/2.
func hyp2f1AtOrigin(a, b, c, z bigC, prec uint) (f, df bigC, ok bool) {
	one := bigCInt(prec, 1)
	f, df = bigCInt(prec, 1), bigCInt(prec, 0)
	term := bigCInt(prec, 1) // t_k without z^k: the coefficient
	power := bigCInt(prec, 1)
	kBig := bigCInt(prec, 0)
	small := 0
	for k := int64(0); k < hyp2f1MaxTerms; k++ {
		// coefficient of z^(k+1)
		num := a.add(kBig).mul(b.add(kBig))
		den := c.add(kBig).mul(kBig.add(one))
		ratio, okD := num.div(den)
		if !okD {
			return bigC{}, bigC{}, false
		}
		term = term.mul(ratio)
		kBig = kBig.add(one)
		// derivative term (k+1)*coef*z^k uses the old power.
		dTerm := term.mul(power).scaleInt(k + 1)
		df = df.add(dTerm)
		power = power.mul(z)
		fTerm := term.mul(power)
		f = f.add(fTerm)
		if term.isZero() {
			return f, df, true
		}
		if dTerm.log2Abs() < math.Max(df.log2Abs(), f.log2Abs())-float64(prec)-4 && fTerm.log2Abs() < f.log2Abs()-float64(prec)-4 {
			small++
			if small >= 3 {
				return f, df, true
			}
		} else {
			small = 0
		}
	}
	return bigC{}, bigC{}, false
}

// hyp2f1Step continues (w, w') from z0 to z1 by the Taylor series of 15.10.1; |z1 - z0| is at most half
// the distance from z0 to {0, 1}.
func hyp2f1Step(a, b, c, z0, z1, w, dw bigC, prec uint) (bigC, bigC, bool) {
	one := bigCInt(prec, 1)
	t := z1.sub(z0)
	lead := z0.mul(one.sub(z0))      // z0(1-z0)
	slope := one.sub(z0.scaleInt(2)) // 1-2 z0
	abOne := a.add(b).add(one)       // a+b+1
	shift := c.sub(abOne.mul(z0))    // c-(a+b+1) z0
	ck, ck1 := w, dw                 // c_k, c_(k+1)
	tk := bigCInt(prec, 1)           // t^k
	sum, dSum := w, dw               // through k = 0 for w and the c_1 term of w'
	sum = sum.add(ck1.mul(t))        // c_1 t
	small := 0
	for k := int64(0); k < hyp2f1MaxTerms; k++ {
		kBig := bigCInt(prec, k)
		num := a.add(kBig).mul(b.add(kBig)).mul(ck).sub(slope.scaleInt(k).add(shift).mul(ck1).scaleInt(k + 1))
		next, ok := num.div(lead.scaleInt((k + 2) * (k + 1)))
		if !ok {
			return bigC{}, bigC{}, false
		}
		tk = tk.mul(t) // t^(k+1)
		dTerm := next.mul(tk).scaleInt(k + 2)
		dSum = dSum.add(dTerm)
		fTerm := next.mul(tk).mul(t)
		sum = sum.add(fTerm)
		ck, ck1 = ck1, next
		scale := math.Max(sum.log2Abs(), dSum.log2Abs())
		if dTerm.log2Abs() < scale-float64(prec)-4 && fTerm.log2Abs() < scale-float64(prec)-4 {
			small++
			if small >= 4 {
				return sum, dSum, true
			}
		} else {
			small = 0
		}
	}
	return bigC{}, bigC{}, false
}

// bigHyp2F1 is F(a, b; c; z) and dF/dz to about prec bits. See the file comment.
func bigHyp2F1(a, b, c, z bigC, prec uint) (f, df bigC, ok bool) {
	return bigHyp2F1Cut(a, b, c, z, prec, false)
}

// hyp2f1Along continues (w, w') from z0 to target along the straight segment between them, by steps of at
// most half the distance to the singular points 0 and 1.
func hyp2f1Along(a, b, c, z0, target, w, dw bigC, work uint) (bigC, bigC, bool) {
	end := target.complex128()
	for step := 0; step < hyp2f1MaxSteps; step++ {
		here := z0.complex128()
		radius := math.Min(cmplx.Abs(here), cmplx.Abs(1-here))
		if radius < 1e-12 {
			return bigC{}, bigC{}, false
		}
		remaining := cmplx.Abs(end - here)
		if remaining == 0 {
			return w, dw, true
		}
		last := remaining <= radius/2
		z1 := target
		if !last {
			z1 = z0.add(newBigC(work, (end-here)/complex(remaining, 0)*complex(radius/2, 0)))
		}
		var ok bool
		if w, dw, ok = hyp2f1Step(a, b, c, z0, z1, w, dw, work); !ok {
			return bigC{}, bigC{}, false
		}
		if last {
			return w, dw, true
		}
		z0 = z1
	}
	return bigC{}, bigC{}, false
}

// bigHyp2F1Cut is bigHyp2F1 with a choice for a point ON the cut (1, +inf): with onCut it is the limit from
// below, F(z - i0), and without it a decline.
//
// WHY FROM BELOW. The cut of F is the cut of the principal powers and logarithms of 1 - z that its
// connection formulas carry (DLMF 15.8.2-15.8.4), and the repo reads those closed on the top of their own
// cut (Corless-Jeffrey 1996, p.28: arg(1 - z) = +pi for z > 1), which is the limit of 1 - z from above,
// i.e. of z from below. An answer such as (1 - z)^(-m)*Hypergeometric2F1(..., z) is then one analytic
// function of z continued to the real axis from one side, factor by factor. It is the convention the
// repo's polylogarithm already has on its cut (1, +inf) (special_function_polylog_big.go), and mpmath's.
//
// HOW. The ray from 0 to z passes through the singular point 1, so the path leaves it at 1 - rho, goes to
// 1 - i*rho and returns to the axis at 1 + rho, rho = min(1, z - 1)/2. The detour stays within rho of 1, so
// it encloses no other singular point (0 and infinity are the only others).
func bigHyp2F1Cut(a, b, c, z bigC, prec uint, onCut bool) (f, df bigC, ok bool) {
	work := prec + hyp2f1GuardBits
	a, b, c, z = a.withPrec(work), b.withPrec(work), c.withPrec(work), z.withPrec(work)
	if bigCIsNonPositiveInteger(c) {
		return bigC{}, bigC{}, false
	}
	target := z.complex128()
	if cmplx.IsInf(target) || cmplx.IsNaN(target) {
		return bigC{}, bigC{}, false
	}
	cut := z.im.Sign() == 0 && z.re.Cmp(new(big.Float).SetInt64(1)) >= 0
	if cut && (!onCut || z.re.Cmp(new(big.Float).SetInt64(1)) == 0) {
		return bigC{}, bigC{}, false // the cut [1, +inf) without a convention, or the singular point 1
	}
	r := cmplx.Abs(target)
	if r <= 0.5 {
		return hyp2f1AtOrigin(a, b, c, z, work)
	}
	// Start at the point of modulus 1/2 on the ray.
	direction := target / complex(r, 0)
	z0 := newBigC(work, direction*0.5)
	w, dw, ok := hyp2f1AtOrigin(a, b, c, z0, work)
	if !ok {
		return bigC{}, bigC{}, false
	}
	var path []bigC
	if cut {
		rho := math.Min(1, real(target)-1) / 2
		if rho < 1e-9 {
			return bigC{}, bigC{}, false
		}
		path = []bigC{newBigC(work, complex(1-rho, 0)), newBigC(work, complex(1, -rho)), newBigC(work, complex(1+rho, 0))}
	}
	path = append(path, z)
	for _, next := range path {
		if w, dw, ok = hyp2f1Along(a, b, c, z0, next, w, dw, work); !ok {
			return bigC{}, bigC{}, false
		}
		z0 = next
	}
	return w, dw, true
}

// cmplxHyp2F1ComplexParams is bigHyp2F1 in complex128, for complex parameters.
func cmplxHyp2F1ComplexParams(a, b, c, z complex128) (w, dw complex128, ok bool) {
	const prec = 128
	f, df, ok := bigHyp2F1(newBigC(prec, a), newBigC(prec, b), newBigC(prec, c), newBigC(prec, z), prec)
	if !ok {
		return 0, 0, false
	}
	return f.complex128(), df.complex128(), true
}

// evalHyp2F1 is Hypergeometric2F1(a, b, c, z) in the 256-bit environment: an exact kernel (no lifted
// complex128 value), with a, b, c constants in the seeded symbol and the derivative w'(z)*D(z).
//
// It is admitted only under rsBigEnv.hyp2f1, which the abstract-function check alone sets. Turned on for
// every extended environment, it lets the pre-exact refuter confirm at 256 bits a float64 mismatch it
// otherwise leaves undecided: the shipped 2F1 answer of 1/sqrt(x^3+x) is then refuted at x = 0.2+1.5i
// (|D(answer) - integrand|/|integrand| = 2, a sign of sqrt(x^3+x) against sqrt(x)*sqrt(1+x^2)) and the
// row becomes Undecided (TestAffArbitration_Hypergeometric2F1NotDowngraded). Whether that answer should
// be withheld is a decision about existing behaviour, not made here.
func (env *rsBigEnv) evalHyp2F1(n *ast.CallExpr) (rsBigDual, bool) {
	var args [4]rsBigDual
	for i, e := range n.Args {
		v, ok := env.eval(e)
		if !ok || (i < 3 && !v.d.isZero()) {
			return rsBigDual{}, false
		}
		args[i] = v
	}
	in := func(v rsBigComplex) bigC { return bigC{v.re, v.im} }
	w, dw, ok := bigHyp2F1Cut(in(args[0].v), in(args[1].v), in(args[2].v), in(args[3].v), rsBigPrec, env.cutValues)
	if !ok {
		return rsBigDual{}, false
	}
	out := func(v bigC) rsBigComplex { return rsBigComplex{rsBFloat().Set(v.re), rsBFloat().Set(v.im)} }
	return rsBigDual{out(w), rsBigMul(out(dw), args[3].d)}, true
}
