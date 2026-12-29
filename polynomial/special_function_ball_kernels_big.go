package polynomial

// Value and derivative at 256 bits of the gamma functions, zeta(s, z), E_s(z), Li_s(z) and the generalized
// hypergeometric function, from the certified kernels of package internal/ball, for the extended environment of the
// 256-bit evaluator (rsBigEnv). The final check refutes an answer only when this evaluator confirms the float64 mismatch
// (preExactBigCompare), so a function it declines can never be refuted, however wrong the answer (Ferratica-2j83o;
// the functions of the first part are in special_function_veto_kernels_big.go).
//
// Every value is a ball with a proved radius, accepted only when that radius is below 2^-256 of it, and never lifted from
// complex128. The conventions are those of the float64 evaluator it confirms (special_function_cdeval.go). The formulas are
// those of the NIST Handbook of Mathematical Functions:
//
//	Gamma(z), Gamma(1+z)    factorial(z) = Gamma(1+z) (5.4.1); D Gamma = Gamma*psi (5.2.2)
//	lnGamma(z)              analytic off (-inf, 0], on that cut the limit from above; D lnGamma = psi (5.2.2)
//	psi(n, z)               the n-th derivative of psi (5.15), for n = -1 lnGamma, for n <= -2 the iterated integral of
//	                        lnGamma from 0; D psi(n, z) = psi(n+1, z)
//	zeta(s, z)              Hurwitz's function with principal powers of z+k; D_z = -s*zeta(s+1, z) (25.11.17), which is -1
//	                        for s = 0, where zeta(0, z) = 1/2 - z (25.11.13)
//	Ei(s, z)                E_s(z) = z^(s-1)*Gamma(1-s, z) with principal powers (8.19.1); D_z = -E_(s-1)(z) (8.19.13)
//	polylog(s, z)           Li_s(z) (25.12.10), cut along [1, inf); D_z = Li_(s-1)(z)/z. Orders 1, 2, 3, ... are read by
//	                        evalPolylog's kernel first
//	pFq(a; b; z)            16.2.1, principal branch; D = prod(a)/prod(b)*pFq(a+1; b+1; z) (16.3.1). Kummer's M(a, b, z) is
//	                        1F1 (13.2.2, 13.3.15). 2F1 is evalHyp2F1's kernel
//
// The orders s and n and the parameters a and b must not depend on the variable. A pole, a point on the cut [1, inf) of
// a p+1Fp, or a value that takes more than ballKernelWork is declined: "no value at 256 bits", never a mismatch.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

const (
	// ballKernelWork bounds the work of one attempt at a kernel value, in multiplications of 64-bit words: about 0.1 s,
	// which M(a, b, z) reaches near |z| = 2000. A call needs a value and a slope, each in up to four attempts, so it takes
	// 0.8 s at the most. The refuter evaluates a sample up to five times; preExactKernelBudget bounds the sum over the
	// samples. CLAUDE.md section 7: a hang guard. Beyond it the sample is left undecided, as every sample was before this
	// kernel; the correct version has no bound.
	ballKernelWork = int64(1e8)
	// ballPolygammaMaxOrder bounds |n| in psi(n, z). cdEval, which screens every sample, stops at 30.
	ballPolygammaMaxOrder = 200
	// ballOrderToleranceExp: an order within 2^-100 of an integer is that integer. A rounding pass (rsBigEnv.roundJitterExp)
	// moves an exact integer by 2^-200 at most.
	ballOrderToleranceExp = -100
)

// ballFunction is a function of one complex argument in package ball.
type ballFunction func(c ball.Ctx, z ball.Complex) ball.Complex

// ballComplex is the ball of radius 0 at a finite number.
func ballComplex(v bigC) ball.Complex {
	return ball.Complex{Re: ball.BigFloat(v.re), Im: ball.BigFloat(v.im)}
}

// ballValue is a value of package ball to rsBigPrec bits, relative to its size, or the reason there is none, with the work
// it took. Each attempt at a higher precision has the whole of work. A value next to a zero loses the bits that a second
// or a third attempt adds.
func ballValue(work int64, f func(c ball.Ctx) ball.Complex) (value bigC, spent int64, reason string) {
	reason = "the function was not evaluated to enough digits"
	for prec := uint(rsBigPrec + 32); prec <= 8*rsBigPrec; prec *= 2 {
		var v ball.Complex
		c := ball.NewCtx(prec, work)
		stopped := ball.Catch(func() { v = f(c) })
		spent += work - c.Left()
		if stopped != nil {
			reason = stopped.Reason
			if stopped.Kind != ball.Precision {
				return bigC{}, spent, reason
			}
			continue
		}
		if ballHasBits(v, rsBigPrec) {
			return bigC{rsBFloat().Set(v.Re.Mid()), rsBFloat().Set(v.Im.Mid())}, spent, ""
		}
	}
	return bigC{}, spent, reason
}

// ballDual is value(z) with the derivative slope(z)*z'. The slope is not evaluated for a constant argument.
func (env *rsBigEnv) ballDual(z rsBigDual, value, slope ballFunction) (rsBigDual, bool) {
	at := bigCFromRSBig(z.v)
	if at.re.IsInf() || at.im.IsInf() {
		return rsBigDual{}, false
	}
	arg := ballComplex(at)
	kernel := func(f ballFunction) (rsBigComplex, bool) {
		v, spent, reason := ballValue(ballKernelWork, func(c ball.Ctx) ball.Complex { return f(c, arg) })
		if env.kernels != nil {
			env.kernels.ballWork += spent
		}
		if reason != "" {
			return rsBigComplex{}, false
		}
		return rsBigFromBigC(v), true
	}
	v, ok := kernel(value)
	if !ok {
		return rsBigDual{}, false
	}
	if z.d.isZero() {
		return rsBigDualConst(v), true
	}
	d, ok := kernel(slope)
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{v, rsBigMul(d, z.d)}, true
}

// evalBallKernelCall evaluates a call of one of the functions of this file; handled is false for every other call.
func (env *rsBigEnv) evalBallKernelCall(n *ast.CallExpr) (out rsBigDual, handled, ok bool) {
	if n.Callee == nil {
		return rsBigDual{}, false, false
	}
	name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
	switch len(n.Args) {
	case 1:
		switch name {
		case "gamma", "factorial", "lngamma", "loggamma", "digamma", "psi":
			out, ok = env.evalGammaFunction(name, n.Args[0])
			return out, true, ok
		}
	case 2:
		switch name {
		case "psi", "polygamma":
			out, ok = env.evalPolygamma(n)
			return out, true, ok
		case "zeta":
			out, ok = env.evalHurwitzZeta(n)
			return out, true, ok
		case "ei":
			out, ok = env.evalExpIntegralE(n)
			return out, true, ok
		case "polylog", "polylogarithm":
			if out, ok = env.evalPolylog(n); !ok { // special_function_polylog_big.go
				out, ok = env.evalPolylogAnyOrder(n)
			}
			return out, true, ok
		}
	case 3:
		if isKummerMSpelling(n.Callee.Name) {
			if out, ok = env.evalKummerMShifted(n); !ok { // rootsum_highprec_kummer.go
				out, ok = env.evalPFQ(n.Args[:1], n.Args[1:2], n.Args[2])
			}
			return out, true, ok
		}
		if a, b, z, isPFQ := pfqCallLists(n); isPFQ {
			out, ok = env.evalPFQ(a, b, z)
			return out, true, ok
		}
	}
	return rsBigDual{}, false, false
}

// evalGammaFunction is Gamma, factorial, lnGamma or psi of one argument.
func (env *rsBigEnv) evalGammaFunction(name string, arg ast.Expr) (rsBigDual, bool) {
	z, ok := env.eval(arg)
	if !ok {
		return rsBigDual{}, false
	}
	trigamma := func(c ball.Ctx, z ball.Complex) ball.Complex { return c.Polygamma(1, z) }
	switch name {
	case "lngamma", "loggamma":
		return env.ballDual(z, ball.Ctx.LogGamma, ball.Ctx.Digamma)
	case "digamma", "psi":
		return env.ballDual(z, ball.Ctx.Digamma, trigamma)
	case "factorial":
		z.v = rsBigAdd(z.v, rsBigOne())
	}
	return env.ballDual(z, ball.Ctx.Gamma, func(c ball.Ctx, z ball.Complex) ball.Complex {
		return c.Mul(c.Gamma(z), c.Digamma(z))
	})
}

// evalPolygamma is psi(n, z) for a constant integer n.
func (env *rsBigEnv) evalPolygamma(n *ast.CallExpr) (rsBigDual, bool) {
	order, ok := env.evalConstant(n.Args[0])
	if !ok {
		return rsBigDual{}, false
	}
	k, ok := rsBigNearInteger(order)
	if !ok || k > ballPolygammaMaxOrder || k < -ballPolygammaMaxOrder {
		return rsBigDual{}, false
	}
	z, ok := env.eval(n.Args[1])
	if !ok {
		return rsBigDual{}, false
	}
	at := func(k int) ballFunction {
		return func(c ball.Ctx, z ball.Complex) ball.Complex { return c.Polygamma(k, z) }
	}
	return env.ballDual(z, at(k), at(k+1))
}

// evalOrderAndArgument evaluates the arguments of f(s, z) with a constant s.
func (env *rsBigEnv) evalOrderAndArgument(n *ast.CallExpr) (order rsBigComplex, z rsBigDual, ok bool) {
	if order, ok = env.evalConstant(n.Args[0]); !ok {
		return rsBigComplex{}, rsBigDual{}, false
	}
	z, ok = env.eval(n.Args[1])
	return order, z, ok
}

// evalExpIntegralE is Ei(s, z) = E_s(z) for a constant s.
func (env *rsBigEnv) evalExpIntegralE(n *ast.CallExpr) (rsBigDual, bool) {
	order, z, ok := env.evalOrderAndArgument(n)
	if !ok {
		return rsBigDual{}, false
	}
	s := ballComplex(bigCFromRSBig(order))
	return env.ballDual(z, func(c ball.Ctx, z ball.Complex) ball.Complex {
		return c.ExpIntegralE(s, z)
	}, func(c ball.Ctx, z ball.Complex) ball.Complex {
		return c.ExpIntegralE(c.Sub(s, ball.FromInt(1)), z).Neg()
	})
}

// evalPolylogAnyOrder is polylog(s, z) = Li_s(z) for a constant s, off the cut [1, inf).
func (env *rsBigEnv) evalPolylogAnyOrder(n *ast.CallExpr) (rsBigDual, bool) {
	order, z, ok := env.evalOrderAndArgument(n)
	if !ok || z.v.isZero() || z.v.im.Sign() == 0 && z.v.re.Cmp(rsBigOne().re) >= 0 {
		return rsBigDual{}, false
	}
	if k, whole := rsBigNearInteger(order); whole {
		order = rsBigFromBigC(bigCInt(rsBigPrec, int64(k))) // Li_0, Li_-1, ... are the rational functions
	}
	s := ballComplex(bigCFromRSBig(order))
	return env.ballDual(z, func(c ball.Ctx, z ball.Complex) ball.Complex {
		return c.Polylog(s, z)
	}, func(c ball.Ctx, z ball.Complex) ball.Complex {
		return c.Div(c.Polylog(c.Sub(s, ball.FromInt(1)), z), z)
	})
}

// evalHurwitzZeta is zeta(s, z) for a constant s.
func (env *rsBigEnv) evalHurwitzZeta(n *ast.CallExpr) (rsBigDual, bool) {
	order, z, ok := env.evalOrderAndArgument(n)
	if !ok {
		return rsBigDual{}, false
	}
	s := ballComplex(bigCFromRSBig(order))
	value := func(c ball.Ctx, z ball.Complex) ball.Complex { return c.HurwitzZeta(s, z) }
	if order.isZero() {
		return env.ballDual(z, value, func(ball.Ctx, ball.Complex) ball.Complex { return ball.FromInt(-1) })
	}
	return env.ballDual(z, value, func(c ball.Ctx, z ball.Complex) ball.Complex {
		return c.Mul(s, c.HurwitzZeta(c.Add(s, ball.FromInt(1)), z)).Neg()
	})
}

// evalPFQ is pFq(a; b; z) for constant parameters.
func (env *rsBigEnv) evalPFQ(aExprs, bExprs []ast.Expr, zExpr ast.Expr) (rsBigDual, bool) {
	a, okA := env.evalConstants(aExprs)
	b, okB := env.evalConstants(bExprs)
	z, okZ := env.eval(zExpr)
	if !okA || !okB || !okZ {
		return rsBigDual{}, false
	}
	if len(a) == 2 && len(b) == 1 {
		return env.hyp2F1Dual(a[0], a[1], b[0], z) // special_function_hyp2f1_big.go
	}
	if len(a) == len(b)+1 && !env.cutValues && z.v.im.Sign() == 0 && z.v.re.Cmp(rsBigOne().re) >= 0 {
		return rsBigDual{}, false // the cut [1, +inf), as in bigHyp2F1Cut
	}
	value := func(c ball.Ctx, z ball.Complex) ball.Complex {
		return c.Hypergeometric(ballComplexes(a), ballComplexes(b), z)
	}
	slope := func(c ball.Ctx, z ball.Complex) ball.Complex {
		factor := ball.FromInt(1)
		shifted := func(parameters []bigC, fold func(factor, v ball.Complex) ball.Complex) []ball.Complex {
			up := ballComplexes(parameters)
			for i, v := range up {
				factor = fold(factor, v)
				up[i] = c.Add(v, ball.FromInt(1))
			}
			return up
		}
		upper, lower := shifted(a, c.Mul), shifted(b, c.Div)
		if factor.IsZero() {
			return factor
		}
		return c.Mul(factor, c.Hypergeometric(upper, lower, z))
	}
	return env.ballDual(z, value, slope)
}

func ballComplexes(values []bigC) []ball.Complex {
	out := make([]ball.Complex, len(values))
	for i, v := range values {
		out[i] = ballComplex(v)
	}
	return out
}

// evalConstant is the value of an expression that does not depend on the variable, and is finite.
func (env *rsBigEnv) evalConstant(e ast.Expr) (rsBigComplex, bool) {
	v, ok := env.eval(e)
	if !ok || !v.d.isZero() || v.v.re.IsInf() || v.v.im.IsInf() {
		return rsBigComplex{}, false
	}
	return v.v, true
}

func (env *rsBigEnv) evalConstants(list []ast.Expr) ([]bigC, bool) {
	out := make([]bigC, len(list))
	for i, e := range list {
		v, ok := env.evalConstant(e)
		if !ok {
			return nil, false
		}
		out[i] = bigCFromRSBig(v)
	}
	return out, true
}

// rsBigNearInteger is the integer within 2^ballOrderToleranceExp of a real number.
func rsBigNearInteger(v rsBigComplex) (int, bool) {
	f, _ := v.re.Float64()
	if v.im.Sign() != 0 || f > 1<<30 || f < -(1<<30) {
		return 0, false
	}
	half := big.NewFloat(0.5)
	if v.re.Sign() < 0 {
		half.Neg(half)
	}
	whole, _ := rsBFloat().Add(v.re, half).Int64() // truncation toward 0
	gap := rsBFloat().Sub(v.re, rsBFloat().SetInt64(whole))
	if gap.Sign() != 0 && gap.MantExp(nil) > ballOrderToleranceExp {
		return 0, false
	}
	return int(whole), true
}
