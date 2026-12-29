package polynomial

// 256-bit complex dual-number evaluation of a rendered root-sum answer (Ferratica-bv3j).
//
// WHY THIS EXISTS. rsEval (rootsum_rendered_verify.go) is float64 forward-mode AD. It is the fast
// path, and it is right for almost every answer, but a root-sum template is a sum of O(1) terms
// whose roots enter through polynomials with coefficients that span many orders of magnitude, so
// float64 can disagree with itself without any mathematical disagreement: a correct answer for
// (a+b*x)^(4/3)/((c+d*x)^(4/3)*(e+f*x)^3) differentiates to the integrand to 1e-65 in 256-bit
// arithmetic and to only 0.54 in float64, and a 1e-9 relative perturbation of one root of
// (a+b*x^2)^(5/2)/(c+d*x^2) moves D(answer) by a factor of 250. A float64 DISAGREEMENT is therefore
// evidence of nothing until it survives a re-evaluation of the same sample here; this evaluator is
// the arbiter, never the first line.
//
// WHAT IS EXACT AND WHAT IS NOT. Every algebraic operation (+ - * /, integer and rational powers,
// principal square and q-th roots) and every derivative factor is computed in 256-bit arithmetic.
// So are the VALUES of exp, log, sin, cos, tan, sinh, cosh and tanh (and of sec, csc and cot,
// which are quotients of the exact sin and cos, and of coth, sech and csch, quotients of the exact
// sinh and cosh): rsKExp, rsKLn, rsKSinCos and rsKSinhCosh below
// are real big.Float kernels (argument reduction plus a Taylor or atanh series, carried at
// rsBigWork = rsBigPrec + 64 bits and rounded to rsBigPrec), and the complex functions are
// assembled from them with the principal arguments of Corless-Jeffrey 1996, so an identity
// between exact values (sin^2 + cos^2 = 1, exp(x)*exp(-x) = 1, tan(x/2) = sin x/(1 + cos x))
// holds to about 2^-250 here, not to the 1e-16 of a complex128. An exact value is not jittered
// and does not advance env.liftSeq (Ferratica-mdz9k).
//
// What is STILL LIFTED: atan, asin and arccos OFF their cuts (ON a cut each is the exact counter-clockwise
// value, bigInverse in rootsum_highprec_inverse_cuts.go, Ferratica-1n986),
// Si/Ci, Shi/Chi, Ei, li and erf/erfc/erfi when the extended evaluator is enabled, and
// any exp, sin, cos or tan whose argument has |Re| or |Im| above rsBigTransMax (1e4: beyond it
// the exponent of the result and the cost of the argument reduction are no longer bounded), which
// falls back to the old lift. A hyperbolic function with such an argument is lifted only by the
// extended evaluator and declined by the plain one (evalHyperbolicCall, Ferratica-hcfu5).
// A LIFTED value is evaluated by math/cmplx
// at the nearest complex128 of the 256-bit argument and widened back. Their derivative FACTORS
// (1/v, 1/(1+v^2), 1/sqrt(1-v^2), ...) are exact algebraic functions of the argument and ARE
// computed at 256 bits. So a disagreement that is carried ONLY by a catastrophically cancelled
// LIFTED value (a c(x)*atanh(v) term whose c depends on x, cancelling to 1e-17 of its size) is
// not resolvable by re-evaluating here: a correct answer that relies on an identity between
// lifted values times a huge coefficient differs from the integrand by (lifting error) x
// (coefficient), and that difference is real in this evaluator. The float64 cancellation guard
// does NOT protect against it: maxTermMag tracks only the terms of a root-sum block, and the
// cancellation here is in the TEMPLATE. So a 256-bit disagreement is not self-evidently a
// disagreement of the antiderivative, and the caller must ask whether the lifted values could
// explain it: rsBigLiftSensitivity re-evaluates the sample with every lifted value perturbed by a
// relative 1e-13 (about 450 unit roundoffs, a different pattern per call so that identities
// between two lifted values are exercised), and a disagreement no larger than the response to a
// 1e-14 perturbation (rsLiftErrBound) is ADJUDICATED AS AMBIGUOUS, not as a mismatch
// (rsClassifySample). An answer whose transcendental values are all exact has sensitivity 0, so
// its 256-bit disagreement is decided on its own size. Root-sum coefficients c(z) are constants
// in x for every answer the pipeline emits (the derivative then sees log only through v'/v,
// which is exact), so the response is zero on the corpus and nothing is lost there.
//
// pi and e (the symbol `e` is Euler's number, as in rsEval and in the field builder) are read at the working precision,
// see evalNode.
//
// BRANCHES. Square roots, logarithms and rational powers are the principal branches (Corless-
// Jeffrey 1996, p.28: -pi < arg z <= pi, closed on the top of the cut). A rational power l^(p/q) is
// exp((p/q) Log l), which for q = 2 is sqrt(l)^p and for q > 2 is the principal q-th root to the
// p. The float64 path rejects every sample within 1e-8 (relative) of a principal cut, so the two
// evaluators are never asked to disagree about a sheet.
//
// NOT A CERTIFICATE. This is numerical evidence like the rest of the rendered verifier; it never
// upgrades a status and a failure here (ok=false) is a decline, never a mismatch.

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"sync"

	"ferratica/ast"
)

// rsBigPrec is the working precision in bits (about 77 decimal digits).
const rsBigPrec = 256

// rsBigMaxExpNumerator and rsBigMaxExpDenominator bound a rational exponent p/q. Anything larger
// is not a radical or a polynomial power any real answer contains, and a repeated squaring of a
// huge exponent is a way to stall the verifier.
const (
	rsBigMaxExpNumerator   = 4096
	rsBigMaxExpDenominator = 64
)

// rsBigComplex is an immutable 256-bit complex number: every operation returns fresh big.Floats.
type rsBigComplex struct{ re, im *big.Float }

func rsBFloat() *big.Float { return new(big.Float).SetPrec(rsBigPrec) }

func rsBigReal(f *big.Float) rsBigComplex { return rsBigComplex{f, rsBFloat()} }

func rsBigZero() rsBigComplex { return rsBigComplex{rsBFloat(), rsBFloat()} }

func rsBigOne() rsBigComplex { return rsBigComplex{rsBFloat().SetInt64(1), rsBFloat()} }

// rsBigFromComplex widens a complex128 exactly. ok=false for NaN and Inf, which big.Float cannot
// hold (SetFloat64(NaN) panics).
func rsBigFromComplex(c complex128) (rsBigComplex, bool) {
	if math.IsNaN(real(c)) || math.IsNaN(imag(c)) || math.IsInf(real(c), 0) || math.IsInf(imag(c), 0) {
		return rsBigComplex{}, false
	}
	return rsBigComplex{rsBFloat().SetFloat64(real(c)), rsBFloat().SetFloat64(imag(c))}, true
}

// c128 rounds to the nearest complex128. ok=false when either part overflows float64.
//
// A zero imaginary part is returned as +0, whatever sign the big.Float carried. The principal
// branch is closed on the top of the cut (Corless-Jeffrey 1996, p.28: -pi < arg z <= pi), so the
// negative real number -2 has argument +pi; a -0 imaginary part, produced by negating a real, would
// make math/cmplx pick the bottom of the cut instead (Atan2(-0, -2) = -pi) and the lifted
// log/pow/q-th-root seed would disagree with rsBigSqrt about the sheet.
func (a rsBigComplex) c128() (complex128, bool) {
	r, _ := a.re.Float64()
	i, _ := a.im.Float64()
	if math.IsInf(r, 0) || math.IsInf(i, 0) {
		return 0, false
	}
	if i == 0 {
		i = math.Copysign(0, 1)
	}
	return complex(r, i), true
}

func (a rsBigComplex) isZero() bool { return a.re.Sign() == 0 && a.im.Sign() == 0 }

func rsBigAdd(a, b rsBigComplex) rsBigComplex {
	return rsBigComplex{rsBFloat().Add(a.re, b.re), rsBFloat().Add(a.im, b.im)}
}

func rsBigSub(a, b rsBigComplex) rsBigComplex {
	return rsBigComplex{rsBFloat().Sub(a.re, b.re), rsBFloat().Sub(a.im, b.im)}
}

func rsBigNeg(a rsBigComplex) rsBigComplex {
	return rsBigComplex{rsBFloat().Neg(a.re), rsBFloat().Neg(a.im)}
}

func rsBigMul(a, b rsBigComplex) rsBigComplex {
	re := rsBFloat().Sub(rsBFloat().Mul(a.re, b.re), rsBFloat().Mul(a.im, b.im))
	im := rsBFloat().Add(rsBFloat().Mul(a.re, b.im), rsBFloat().Mul(a.im, b.re))
	return rsBigComplex{re, im}
}

func rsBigScale(a rsBigComplex, f *big.Float) rsBigComplex {
	return rsBigComplex{rsBFloat().Mul(a.re, f), rsBFloat().Mul(a.im, f)}
}

func rsBigAbs2(a rsBigComplex) *big.Float {
	return rsBFloat().Add(rsBFloat().Mul(a.re, a.re), rsBFloat().Mul(a.im, a.im))
}

func rsBigAbs(a rsBigComplex) *big.Float { return rsBFloat().Sqrt(rsBigAbs2(a)) }

// rsBigDiv is a/b; ok=false for b = 0.
func rsBigDiv(a, b rsBigComplex) (rsBigComplex, bool) {
	d := rsBigAbs2(b)
	if d.Sign() == 0 {
		return rsBigComplex{}, false
	}
	re := rsBFloat().Add(rsBFloat().Mul(a.re, b.re), rsBFloat().Mul(a.im, b.im))
	im := rsBFloat().Sub(rsBFloat().Mul(a.im, b.re), rsBFloat().Mul(a.re, b.im))
	return rsBigComplex{rsBFloat().Quo(re, d), rsBFloat().Quo(im, d)}, true
}

// rsBigSqrt is the principal square root (arg in (-pi/2, pi/2], so sqrt of a negative real is
// +i*sqrt|a|). Both branches of the case split avoid the cancellation r -+ Re a.
func rsBigSqrt(a rsBigComplex) rsBigComplex {
	if a.isZero() {
		return rsBigZero()
	}
	r := rsBigAbs(a)
	two := rsBFloat().SetInt64(2)
	if a.re.Sign() >= 0 {
		u := rsBFloat().Sqrt(rsBFloat().Quo(rsBFloat().Add(r, a.re), two))
		v := rsBFloat().Quo(a.im, rsBFloat().Mul(two, u))
		return rsBigComplex{u, v}
	}
	v := rsBFloat().Sqrt(rsBFloat().Quo(rsBFloat().Sub(r, a.re), two))
	if a.im.Sign() < 0 {
		v.Neg(v)
	}
	u := rsBFloat().Quo(a.im, rsBFloat().Mul(two, v))
	return rsBigComplex{u, v}
}

// rsBigPowInt is a^n by repeated squaring (n may be negative); ok=false for 0^negative.
func rsBigPowInt(a rsBigComplex, n int) (rsBigComplex, bool) {
	if n < 0 {
		p, ok := rsBigPowInt(a, -n)
		if !ok {
			return rsBigComplex{}, false
		}
		return rsBigDiv(rsBigOne(), p)
	}
	res := rsBigOne()
	base := a
	for n > 0 {
		if n&1 == 1 {
			res = rsBigMul(res, base)
		}
		n >>= 1
		if n > 0 {
			base = rsBigMul(base, base)
		}
	}
	return res, true
}

// rsBigRoot is the principal q-th root exp(Log(a)/q), q >= 1. For q >= 3 it is Newton's iteration
// on w^q = a seeded with the complex128 principal root: the seed is within 1e-15 of the principal
// root and every other root is 2*pi/q away in argument, so the iteration cannot land on a
// different sheet unless the argument of a is within 1e-15 of the cut, which the caller's cut
// guard excludes.
func rsBigRoot(a rsBigComplex, q int) (rsBigComplex, bool) {
	switch {
	case q == 1:
		return a, true
	case q == 2:
		return rsBigSqrt(a), true
	}
	if a.isZero() {
		return rsBigZero(), true
	}
	ac, ok := a.c128()
	if !ok || ac == 0 || cmplx.Abs(ac) == 0 {
		return rsBigComplex{}, false
	}
	seed := cmplx.Pow(ac, complex(1/float64(q), 0))
	w, ok := rsBigFromComplex(seed)
	if !ok || w.isZero() {
		return rsBigComplex{}, false
	}
	qf := rsBFloat().SetInt64(int64(q))
	tol := rsBFloat().SetMantExp(rsBFloat().SetInt64(1), -(rsBigPrec - 16))
	for it := 0; it < 60; it++ {
		wq1, ok := rsBigPowInt(w, q-1)
		if !ok {
			return rsBigComplex{}, false
		}
		f := rsBigSub(rsBigMul(wq1, w), a)
		fp := rsBigScale(wq1, qf)
		st, ok := rsBigDiv(f, fp)
		if !ok {
			return rsBigComplex{}, false
		}
		w = rsBigSub(w, st)
		if rsBigAbs(st).Cmp(rsBFloat().Mul(rsBigAbs(w), tol)) <= 0 {
			return w, true
		}
	}
	return rsBigComplex{}, false
}

// rsBigDual carries a value and its derivative with respect to the seeded symbol.
type rsBigDual struct{ v, d rsBigComplex }

func rsBigDualConst(c rsBigComplex) rsBigDual { return rsBigDual{c, rsBigZero()} }

// rsBigEnv is the 256-bit counterpart of rsEnv. syms are looked up by the exact name first, then by
// the lower-cased name, exactly as rsEnv does.
type rsBigEnv struct {
	syms   map[string]rsBigDual
	blocks []numericRootSumBlock
	// roots[i] is the full root multiset of block i's defining polynomial at the current binding.
	roots [][]rsBigComplex
	// jitter, jitterPattern and liftSeq drive the sensitivity pass (rsLiftJitter): jitter is 0 in
	// an ordinary evaluation, liftSeq counts the lifted values taken so far.
	jitter        float64
	jitterPattern int
	liftSeq       int
	// liftShift, when not 0, moves every lifted value v by liftShift*(1+|v|), with weights between 1/2 and 3/2
	// (liftsMatter).
	liftShift float64
	// roundJitterExp is the size of a rounding pass (rsRoundErrBoundExp), 0 in an ordinary evaluation;
	// roundSeq counts the values scaled so far.
	roundJitterExp int
	roundSeq       int
	// extended admits the functions the float64 complex-AD evaluator cdEval (complex_ad_verifier.go)
	// supports but rsEval does not: cbrt, arccos, Si, Ci, Shi, Chi, Ei, li, erf, erfc, erfi, and a power
	// with a NON-constant (or irrational) exponent u^w = exp(w*log u). It is OFF for every root-sum caller; only the
	// independent refuters (the pre-exact acceptance gate, preexact_acceptance.go, and the complex-AD
	// certificate) turn it on, so that a float64 disagreement on such an answer can be adjudicated
	// here instead of being left undecidable (Ferratica-23vv). The VALUE of a general power
	// is the exact kernel (Ferratica-mdz9k); arccos is lifted from complex128 like atan, so
	// the lift-sensitivity guard applies to it. It also lets a hyperbolic argument beyond
	// rsBigTransMax fall back to the lift; within that range sinh, cosh and their quotients are
	// exact in BOTH environments (evalHyperbolicCall, Ferratica-hcfu5).
	extended bool
	// kernels, when not nil, keeps the values of bigAppellF1G1 by their exact arguments and counts the work of the ball
	// kernels (bigKernelMemo).
	kernels *bigKernelMemo
	// liftCalls sends a call this evaluator declines to the float64 evaluator cdEval and widens its value
	// (liftCall, answer_numeric_eval.go). Only the value evaluator of that file sets it: a lifted call has no
	// derivative, so every symbol must be a constant there.
	liftCalls bool
	// liftErr is the reason the first lifted call failed (answer_numeric_eval.go).
	liftErr string
	// valueKernels evaluates sin and cos of a large real argument (rsBigTrigReductionBits), Ei, li, Si, Ci, Shi, Chi, erf, erfc, erfi, FresnelS, FresnelC, LambertW and the
	// upper incomplete gamma function with the arbitrary-precision kernels of
	// special_function_value_kernels_big.go instead of lifting them from float64. Those kernels return no
	// derivative, and exact values would change what the verifiers can decide, so only the value evaluator
	// (answer_numeric_eval.go) sets it.
	valueKernels bool
	// cutValues gives Hypergeometric2F1 and AppellF1 a value ON their cut (1, +inf): the limit from below
	// (bigHyp2F1Cut). Off, a point on the cut is a decline, as it is for every verifier: only the value
	// evaluator (answer_numeric_eval.go) sets it.
	cutValues bool
	// realAxis is the 256-bit counterpart of cdRealAxisKey (complex_ad_verifier.go): the point is real, the
	// bindings are the real-axis gate's (real, or the principal root of a negative parameter for a root
	// symbol), and every node that is real, or imaginary, up to rounding is made exactly so
	// (rsBigSnapRealAxis), so that a branch-sensitive function reads a negative real from ABOVE whichever way
	// the number was computed, as cdEval does in its real-axis mode. Off for every caller except the
	// confirmation of a real-axis refutation (verifyComplexADAtHighPrecisionRealAxis, Ferratica-7j1i5).
	realAxis bool
	// axisNoise replaces cdRealAxisNoise in real-axis mode when it is not 0.
	axisNoise float64
	// wideExp evaluates exp, sinh and cosh of a real argument up to rsBigWideExpMax by the exact kernel
	// instead of lifting them, whose float64 value overflows. Only AnswerEvaluator.EvalReal sets it.
	wideExp bool
	// shared, when not nil, keeps the values of the nodes that occur more than once in the expressions of a system
	// (shared_values.go). Only AnswerEvaluator sets it.
	shared *sharedValues
}

// rsBigSnapRealAxis is cdSnapRealAxis at 256 bits, with the same bound cdRealAxisNoise: the argument given
// there (a genuine part of a node at a real point is rarely 13 orders of magnitude below the node) does not
// depend on the precision, and a value lifted from complex128 carries float64 noise here too. Terms that cancel
// do have such parts: a refutation repeats the evaluation with a finer bound (axisNoise, real_line_refuter.go).
func rsBigSnapRealAxis(z rsBigComplex) rsBigComplex {
	return rsBigSnapRealAxisWithin(z, cdRealAxisNoise)
}

func rsBigSnapRealAxisWithin(z rsBigComplex, noise float64) rsBigComplex {
	if z.re == nil || z.im == nil {
		return z
	}
	if z.im.Sign() == 0 { // the real part is then as large as z
		return rsBigComplex{z.re, rsBFloat()}
	}
	bound := rsBFloat().Mul(rsBigAbs(z), rsBFloat().SetFloat64(noise))
	re, im := z.re, z.im
	if im.Sign() == 0 || rsBFloat().Abs(im).Cmp(bound) <= 0 {
		im = rsBFloat()
	}
	if re.Sign() != 0 && rsBFloat().Abs(re).Cmp(bound) <= 0 {
		re = rsBFloat()
	}
	return rsBigComplex{re, im}
}

// newRsBigEnv builds an environment binding every entry of binding as a constant. ok=false when a
// binding value is not finite.
func newRsBigEnv(binding map[string]complex128) (*rsBigEnv, bool) {
	env := &rsBigEnv{syms: make(map[string]rsBigDual, len(binding)+2)}
	for k, v := range binding {
		c, ok := rsBigFromComplex(v)
		if !ok {
			return nil, false
		}
		env.syms[k] = rsBigDualConst(c)
	}
	return env, true
}

func (env *rsBigEnv) lookup(name string) (rsBigDual, bool) {
	if v, ok := env.syms[name]; ok {
		return v, true
	}
	if v, ok := env.syms[strings.ToLower(name)]; ok {
		return v, true
	}
	return rsBigDual{}, false
}

// rsLiftJitter and rsLiftErrBound quantify the effect of lifting (see the file header). The
// sensitivity pass multiplies the k-th lifted value by 1 + rsLiftJitter*w_k, w_k in (-1, 1) a
// deterministic quasi-random sequence, and the relative error of a lifted value is bounded, very
// generously, by rsLiftErrBound (100 unit roundoffs: argument rounding amplified by the
// function's condition number, plus the library's own error). To first order the lifting error can
// therefore move D(answer) - integrand by at most sensitivity * rsLiftErrBound / rsLiftJitter.
const (
	rsLiftJitter   = 1e-13
	rsLiftErrBound = 1e-14
)

// rsLiftWeight is the k-th weight of jitter pattern `pattern`, in (-1, 1): the fractional part of
// (k+1) times an irrational, mapped to (-1, 1). Distinct per call and per pattern, so two lifted
// values that cancel in a correct identity are perturbed differently.
func rsLiftWeight(pattern, k int) float64 {
	phi := [...]float64{0.6180339887498949, 0.7548776662466927}[pattern&1]
	_, f := math.Modf(float64(k+1)*phi + 0.5*float64(pattern))
	if f < 0 {
		f++
	}
	return 2*f - 1
}

// A rounding pass (rsBigEnv.roundJitterExp = -n) multiplies the value and the derivative of every operation
// and call, and the constants pi and e, by 1 + 2^-n*w_k with the weights of rsRoundWeight. It is the
// counterpart of the lift jitter for the roundings of this evaluator itself. A literal exponent is read from
// the tree and is not touched, so a power keeps its branch.
//
// rsRoundErrBoundExp is a generous bound for the relative rounding error of one such value: 2^16 unit
// roundoffs (an integer power up to rsBigMaxExpNumerator loses 2^12). A pass of this size therefore shows how
// far rounding can move a quantity. It is not extrapolated from a larger pass, because the response need not
// be linear: exp(10^120*(exp(2)*exp(3) - exp(5))^2) is 1 here and moves by about 2^-67, but by exp(2^12) in a pass
// of size 2^-200.
//
// That movement alone does not make a disagreement rounding noise. A quantity that JUMPS moves by about its
// own size however small the perturbation is: a quotient by a divisor that is 0 up to rounding, or a
// logarithm whose argument lies on the cut. A second pass of size 2^rsRoundWideExp tells them apart: 2^40
// times the perturbation moves the difference of two equal terms by 2^40 times as much, its square root by
// 2^20, and a jump no further. rsRoundGrowthExp is the growth asked for.
const (
	rsRoundErrBoundExp = -(rsBigPrec - 16)
	rsRoundWideExp     = -200
	rsRoundGrowthExp   = 8
)

// rsRoundWeight is the k-th weight of a rounding pass, in (-1, 1): the SplitMix64 mix of k. The weights of
// rsLiftWeight will not do. They are linear in k modulo 2, so their combinations can vanish: the terms 10^18
// of (10^9+u)^2 - (10^9)^2 - ... then moved by 2^-229 instead of 2^-200, and the noise left by them looked
// like a disagreement.
func rsRoundWeight(k int) float64 {
	z := (uint64(k) + 1) * 0x9e3779b97f4a7c15
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb
	z ^= z >> 31
	return float64(int64(z)>>11) / (1 << 52)
}

// jitterRounding scales the value and the derivative of one node in a rounding pass.
func (env *rsBigEnv) jitterRounding(u rsBigDual) rsBigDual {
	scale := func(z rsBigComplex) rsBigComplex {
		w := rsBFloat().SetFloat64(rsRoundWeight(env.roundSeq))
		env.roundSeq++
		return rsBigScale(z, w.Add(rsBFloat().SetInt64(1), w.SetMantExp(w, env.roundJitterExp)))
	}
	return rsBigDual{scale(u.v), scale(u.d)}
}

// isRounded reports whether the value of the node is rounded by this evaluator: an operation, a call, or one
// of the constants pi and e (the symbols that are not bound).
func (env *rsBigEnv) isRounded(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr, *ast.CallExpr:
		return true
	case *ast.Symbol:
		_, bound := env.lookup(n.Name)
		return !bound
	}
	return false
}

// lift evaluates fn at the complex128 nearest to a and widens the result back to 256 bits. In a
// sensitivity pass (env.jitter != 0) the result is scaled by 1 + env.jitter*w_k.
func (env *rsBigEnv) lift(a rsBigComplex, fn func(complex128) complex128) (rsBigComplex, bool) {
	c, ok := a.c128()
	if !ok {
		return rsBigComplex{}, false
	}
	v := fn(c)
	if env.jitter != 0 {
		v *= complex(1+env.jitter*rsLiftWeight(env.jitterPattern, env.liftSeq), 0)
	}
	if env.liftShift != 0 {
		v += complex(env.liftShift*(1+cmplx.Abs(v))*(1+rsLiftWeight(0, env.liftSeq)/2), 0)
	}
	env.liftSeq++
	return rsBigFromComplex(v)
}

// --- exact transcendental values (Ferratica-mdz9k) --------------------------------------
//
// WHY. A correct answer such as ((tan(u/2)^2 + 1)/(tan(u/2)^2 - 1))*log(tan(u/2) - 1) - ... has
// coefficients that are quotients of lifted tan values, and its derivative equals the integrand
// only through identities (1 + tan^2 = sec^2, ...) between transcendental VALUES. With the values
// lifted from complex128 the identity holds to 1e-16 times the coefficient, and the lift-
// sensitivity guard (rsBigLiftSensitivity) then, correctly, refuses to call the sample either way.
// Computing the values at the working precision removes the cause instead of classifying it.
//
// THE KERNELS are real big.Float routines at rsBigWork = rsBigPrec + 64 bits; the complex
// functions below are assembled from them and rounded to rsBigPrec.
//
//   - rsKExp: x = k*ln2 + r with |r| <= ln2/2, e^r by Taylor on r/2^rsBigExpHalvings followed by
//     that many squarings (each squaring doubles the relative error, so 24 of them cost 24 of the
//     64 guard bits), then scaling by 2^k.
//   - rsKLn (x > 0): x = m*2^e with m in [1/sqrt 2, sqrt 2), ln x = e*ln2 + 2*atanh((m-1)/(m+1))
//     by the odd series; |(m-1)/(m+1)| <= 0.1716, so about 5 bits a term.
//   - rsKSinCos: x = k*(pi/2) + r, |r| <= pi/4, Taylor for sin r and cos r, then the quadrant.
//   - rsKSinhCosh: Taylor for |x| < 1 (no cancellation: all terms positive), else from rsKExp.
//   - rsKAtan2: atan on [0, 1] by the half-angle map t -> t/(1 + sqrt(1 + t^2)) (six maps take 1
//     below 0.0123) and the odd series, the octant by atan(t) = pi/2 - atan(1/t); then the quadrant. A point ON
//     the negative real axis has argument +pi (closed on the top of the cut, Corless-Jeffrey 1996
//     p.28), the convention rsBigComplex.c128 documents; the sign of a zero imaginary part is
//     ignored, so -0 and +0 are the same point here.
//
// pi and ln 2 are computed once (rsTransConsts) by Machin's pi = 16 atan(1/5) - 4 atan(1/239) and
// ln 2 = 2 atanh(1/3), at rsBigWork + 32 bits and rounded to rsBigWork.
//
// WHAT IS NOT EXACT. An argument with |Re| or |Im| above rsBigTransMax is not evaluated by these
// kernels (rsBigTransInRange): the caller falls back to the old lift, which counts as lifted
// (jittered, advances liftSeq). The magnitude is not a limit for log, whose cost does not depend
// on it.

const (
	// rsBigWork is the working precision of the transcendental kernels.
	rsBigWork = rsBigPrec + 64
	// rsBigTransMax bounds |Re z| and |Im z| for exp, sin, cos, tan, sinh, cosh, tanh.
	rsBigTransMax = 1e4
	// rsBigTrigReductionBits bounds the size of a real argument of sin and cos in the value evaluator.
	rsBigTrigReductionBits = 40
	// rsBigWideExpMax is the bound for a real argument of exp, sinh and cosh with rsBigEnv.wideExp. The
	// reduction by ln 2 then loses 30 bits and the squarings of rsKExp 24, of the 64 guard bits, and the
	// result stays inside the exponent range of big.Float (2^31).
	rsBigWideExpMax = 1e9
	// rsBigExpHalvings is the number of argument halvings (and squarings) in rsKExp.
	rsBigExpHalvings = 24
)

func rsWF() *big.Float { return new(big.Float).SetPrec(rsBigWork) }

type rsBigTransConstants struct{ pi, halfPi, ln2 *big.Float }

var (
	rsBigTransOnce sync.Once
	rsBigTransC    rsBigTransConstants
)

// rsTransConsts returns pi, pi/2 and ln 2 at rsBigWork bits, computing them on first use.
func rsTransConsts() *rsBigTransConstants {
	rsBigTransOnce.Do(func() {
		const cp = rsBigWork + 32
		inv := func(n int64) *big.Float {
			return new(big.Float).SetPrec(cp).Quo(new(big.Float).SetPrec(cp).SetInt64(1), new(big.Float).SetPrec(cp).SetInt64(n))
		}
		a5 := rsOddSeries(inv(5), true, cp)
		a239 := rsOddSeries(inv(239), true, cp)
		pi := new(big.Float).SetPrec(cp).Mul(a5, new(big.Float).SetPrec(cp).SetInt64(16))
		pi.Sub(pi, new(big.Float).SetPrec(cp).Mul(a239, new(big.Float).SetPrec(cp).SetInt64(4)))
		ln2 := rsOddSeries(inv(3), false, cp)
		ln2.Mul(ln2, new(big.Float).SetPrec(cp).SetInt64(2))
		piW := rsWF().Set(pi)
		rsBigTransC = rsBigTransConstants{
			pi:     piW,
			halfPi: rsWF().SetMantExp(piW, -1),
			ln2:    rsWF().Set(ln2),
		}
	})
	return &rsBigTransC
}

// rsOddSeries is sum_{k>=0} (+-1)^k t^(2k+1)/(2k+1) at prec bits (alt: alternating, atan; else
// atanh), for |t| < 1, summed until a term is below 2^-(prec+4) of the sum.
func rsOddSeries(t *big.Float, alt bool, prec uint) *big.Float {
	nf := func() *big.Float { return new(big.Float).SetPrec(prec) }
	sum := nf().Set(t)
	if t.Sign() == 0 {
		return sum
	}
	t2 := nf().Mul(t, t)
	pw := nf().Set(t)
	for k := int64(1); k < 100000; k++ {
		pw.Mul(pw, t2)
		term := nf().Quo(pw, nf().SetInt64(2*k+1))
		if alt && k&1 == 1 {
			sum.Sub(sum, term)
		} else {
			sum.Add(sum, term)
		}
		if term.Sign() == 0 || term.MantExp(nil) < sum.MantExp(nil)-int(prec)-4 {
			break
		}
	}
	return sum
}

// rsKExp is e^x for a finite x with |x| <= rsBigTransMax.
func rsKExp(x *big.Float) *big.Float {
	one := rsWF().SetInt64(1)
	if x.Sign() == 0 {
		return one
	}
	c := rsTransConsts()
	q, _ := rsWF().Quo(x, c.ln2).Float64()
	k := int(math.Round(q))
	r := rsWF().Sub(x, rsWF().Mul(rsWF().SetInt64(int64(k)), c.ln2))
	if r.Sign() != 0 {
		r.SetMantExp(r, -rsBigExpHalvings)
	}
	sum := rsWF().SetInt64(1)
	term := rsWF().SetInt64(1)
	for n := int64(1); n < 1000 && r.Sign() != 0; n++ {
		term.Mul(term, r)
		term.Quo(term, rsWF().SetInt64(n))
		sum.Add(sum, term)
		if term.Sign() == 0 || term.MantExp(nil) < -(rsBigWork+4) {
			break
		}
	}
	for i := 0; i < rsBigExpHalvings; i++ {
		sum.Mul(sum, sum)
	}
	return sum.SetMantExp(sum, k)
}

// rsKLn is ln x for x > 0 (finite).
func rsKLn(x *big.Float) *big.Float {
	m := rsWF().Set(x)
	e := m.MantExp(m) // x = m * 2^e, m in [1/2, 1)
	if mf, _ := m.Float64(); mf < 0.7071067811865476 {
		m.SetMantExp(m, 1)
		e--
	}
	one := rsWF().SetInt64(1)
	t := rsWF().Quo(rsWF().Sub(m, one), rsWF().Add(m, one))
	s := rsOddSeries(t, false, rsBigWork)
	s.SetMantExp(s, 1) // 2*atanh(t) = ln m
	if e != 0 {
		s.Add(s, rsWF().Mul(rsWF().SetInt64(int64(e)), rsTransConsts().ln2))
	}
	return s
}

// rsKSinCos returns sin x and cos x for a finite x with |x| <= 2^rsBigTrigReductionBits.
func rsKSinCos(x *big.Float) (sin, cos *big.Float) {
	if x.Sign() == 0 {
		return rsWF(), rsWF().SetInt64(1)
	}
	c := rsTransConsts()
	q, _ := rsWF().Quo(x, c.halfPi).Float64()
	k := int64(math.Round(q))
	r := rsWF().Sub(x, rsWF().Mul(rsWF().SetInt64(k), c.halfPi))
	// Taylor: sin r = sum (-1)^n r^(2n+1)/(2n+1)!, cos r = sum (-1)^n r^(2n)/(2n)!.
	sr, cr := rsWF().Set(r), rsWF().SetInt64(1)
	if r.Sign() != 0 {
		r2 := rsWF().Mul(r, r)
		ts, tc := rsWF().Set(r), rsWF().SetInt64(1)
		for n := int64(1); n < 1000; n++ {
			tc.Mul(tc, r2)
			tc.Quo(tc, rsWF().SetInt64((2*n-1)*(2*n)))
			tc.Neg(tc)
			ts.Mul(ts, r2)
			ts.Quo(ts, rsWF().SetInt64((2*n)*(2*n+1)))
			ts.Neg(ts)
			sr.Add(sr, ts)
			cr.Add(cr, tc)
			if (ts.Sign() == 0 || ts.MantExp(nil) < sr.MantExp(nil)-(rsBigWork+4)) &&
				(tc.Sign() == 0 || tc.MantExp(nil) < -(rsBigWork+4)) {
				break
			}
		}
	}
	switch ((k % 4) + 4) % 4 {
	case 0:
		return sr, cr
	case 1:
		return cr, sr.Neg(sr)
	case 2:
		return sr.Neg(sr), cr.Neg(cr)
	}
	return cr.Neg(cr), sr
}

// rsKSinhCosh returns sinh x and cosh x for a finite x with |x| <= rsBigTransMax.
func rsKSinhCosh(x *big.Float) (sinh, cosh *big.Float) {
	if x.Sign() == 0 {
		return rsWF(), rsWF().SetInt64(1)
	}
	if xf, _ := x.Float64(); math.Abs(xf) < 1 {
		// c_n = x^(2n)/(2n)!, s_n = c_n*x/(2n+1): every term is positive, nothing cancels.
		x2 := rsWF().Mul(x, x)
		sh, ch := rsWF().Set(x), rsWF().SetInt64(1)
		c := rsWF().SetInt64(1)
		for n := int64(1); n < 1000; n++ {
			c.Mul(c, x2)
			c.Quo(c, rsWF().SetInt64((2*n-1)*(2*n)))
			ch.Add(ch, c)
			s := rsWF().Mul(c, x)
			s.Quo(s, rsWF().SetInt64(2*n+1))
			sh.Add(sh, s)
			if c.Sign() == 0 || c.MantExp(nil) < -(rsBigWork+4) {
				break
			}
		}
		return sh, ch
	}
	ex := rsKExp(rsWF().Abs(x))
	ei := rsWF().Quo(rsWF().SetInt64(1), ex)
	sh := rsWF().Sub(ex, ei)
	sh.SetMantExp(sh, -1)
	ch := rsWF().Add(ex, ei)
	ch.SetMantExp(ch, -1)
	if x.Sign() < 0 {
		sh.Neg(sh)
	}
	return sh, ch
}

// rsKAtanPos is atan t for t in [0, 1].
func rsKAtanPos(t *big.Float) *big.Float {
	if t.Sign() == 0 {
		return rsWF()
	}
	one := rsWF().SetInt64(1)
	a := rsWF().Set(t)
	halvings := 0
	for af, _ := a.Float64(); af > 0.02 && halvings < 40; af, _ = a.Float64() {
		// atan a = 2 atan(a/(1 + sqrt(1 + a^2)))
		d := rsWF().Sqrt(rsWF().Add(one, rsWF().Mul(a, a)))
		d.Add(d, one)
		a.Quo(a, d)
		halvings++
	}
	res := rsOddSeries(a, true, rsBigWork)
	if halvings > 0 {
		res.SetMantExp(res, halvings)
	}
	return res
}

// rsKAtan2 is the principal argument of x + i*y in (-pi, pi], with a zero y read as +0 (so the
// negative real axis has argument +pi). (0, 0) has no argument: ok=false.
func rsKAtan2(y, x *big.Float) (*big.Float, bool) {
	c := rsTransConsts()
	xs, ys := x.Sign(), y.Sign()
	switch {
	case xs == 0 && ys == 0:
		return nil, false
	case ys == 0:
		if xs > 0 {
			return rsWF(), true
		}
		return rsWF().Set(c.pi), true
	case xs == 0:
		if ys > 0 {
			return rsWF().Set(c.halfPi), true
		}
		return rsWF().Neg(c.halfPi), true
	}
	ax, ay := rsWF().Abs(x), rsWF().Abs(y)
	var a *big.Float // the angle of (|x|, |y|) in (0, pi/2)
	if ay.Cmp(ax) <= 0 {
		a = rsKAtanPos(rsWF().Quo(ay, ax))
	} else {
		a = rsWF().Sub(c.halfPi, rsKAtanPos(rsWF().Quo(ax, ay)))
	}
	if xs < 0 {
		a = rsWF().Sub(c.pi, a) // second or third quadrant: pi - a
	}
	if ys < 0 {
		a.Neg(a)
	}
	return a, true
}

// rsBigTransInRange reports whether |Re a| and |Im a| are at most rsBigTransMax.
func rsBigTransInRange(a rsBigComplex) bool {
	for _, p := range []*big.Float{a.re, a.im} {
		if p.IsInf() {
			return false
		}
		f, _ := p.Float64()
		if math.IsNaN(f) || math.Abs(f) > rsBigTransMax {
			return false
		}
	}
	return true
}

func rsRound(w *big.Float) *big.Float { return rsBFloat().Set(w) }

// rsBigExactExp is e^a. ok=false (out of range) means "use the lift", not "decline".
func rsBigExactExp(a rsBigComplex) (rsBigComplex, bool) {
	if !rsBigTransInRange(a) {
		return rsBigComplex{}, false
	}
	ea := rsKExp(a.re)
	if a.im.Sign() == 0 {
		return rsBigComplex{rsRound(ea), rsBFloat()}, true
	}
	s, c := rsKSinCos(a.im)
	return rsBigComplex{rsRound(rsWF().Mul(ea, c)), rsRound(rsWF().Mul(ea, s))}, true
}

// rsBigExactLog is the principal logarithm ln|a| + i*Arg a, Arg in (-pi, pi]. ok=false for a = 0
// or a non-finite part (a decline, as before: log 0 is not a finite value).
func rsBigExactLog(a rsBigComplex) (rsBigComplex, bool) {
	if a.isZero() || a.re.IsInf() || a.im.IsInf() {
		return rsBigComplex{}, false
	}
	if a.im.Sign() == 0 {
		lr := rsKLn(rsWF().Abs(a.re))
		if a.re.Sign() > 0 {
			return rsBigComplex{rsRound(lr), rsBFloat()}, true
		}
		return rsBigComplex{rsRound(lr), rsRound(rsTransConsts().pi)}, true
	}
	re, im := rsWF().Set(a.re), rsWF().Set(a.im)
	n2 := rsWF().Add(rsWF().Mul(re, re), rsWF().Mul(im, im))
	lr := rsKLn(n2)
	lr.SetMantExp(lr, -1) // ln|a| = ln(|a|^2)/2
	arg, ok := rsKAtan2(im, re)
	if !ok {
		return rsBigComplex{}, false
	}
	return rsBigComplex{rsRound(lr), rsRound(arg)}, true
}

// rsBigExactSinCos is (sin a, cos a): sin(x+iy) = sin x cosh y + i cos x sinh y and
// cos(x+iy) = cos x cosh y - i sin x sinh y. ok=false: out of range, use the lift.
func rsBigExactSinCos(a rsBigComplex) (sin, cos rsBigComplex, ok bool) {
	if !rsBigTransInRange(a) {
		return rsBigComplex{}, rsBigComplex{}, false
	}
	sx, cx := rsKSinCos(a.re)
	if a.im.Sign() == 0 {
		return rsBigComplex{rsRound(sx), rsBFloat()}, rsBigComplex{rsRound(cx), rsBFloat()}, true
	}
	sh, ch := rsKSinhCosh(a.im)
	sin = rsBigComplex{rsRound(rsWF().Mul(sx, ch)), rsRound(rsWF().Mul(cx, sh))}
	cos = rsBigComplex{rsRound(rsWF().Mul(cx, ch)), rsRound(rsWF().Neg(rsWF().Mul(sx, sh)))}
	return sin, cos, true
}

// rsBigExactSinhCosh is (sinh a, cosh a): sinh(x+iy) = sinh x cos y + i cosh x sin y and
// cosh(x+iy) = cosh x cos y + i sinh x sin y. ok=false: out of range, use the lift.
func rsBigExactSinhCosh(a rsBigComplex) (sinh, cosh rsBigComplex, ok bool) {
	if !rsBigTransInRange(a) {
		return rsBigComplex{}, rsBigComplex{}, false
	}
	shx, chx := rsKSinhCosh(a.re)
	if a.im.Sign() == 0 {
		return rsBigComplex{rsRound(shx), rsBFloat()}, rsBigComplex{rsRound(chx), rsBFloat()}, true
	}
	sy, cy := rsKSinCos(a.im)
	sinh = rsBigComplex{rsRound(rsWF().Mul(shx, cy)), rsRound(rsWF().Mul(chx, sy))}
	cosh = rsBigComplex{rsRound(rsWF().Mul(chx, cy)), rsRound(rsWF().Mul(shx, sy))}
	return sinh, cosh, true
}

// bigExp, bigLog, bigSinCos and bigSinhCosh are the evaluator's entry points for the exact
// values: the exact kernel when it applies, otherwise the lift (which is jittered and counted).
// An exact value never touches env.jitter or env.liftSeq.
func (env *rsBigEnv) bigExp(a rsBigComplex) (rsBigComplex, bool) {
	if v, ok := rsBigExactExp(a); ok {
		return v, true
	}
	if env.inWideExpRange(a) {
		return rsBigReal(rsRound(rsKExp(a.re))), true
	}
	return env.lift(a, cmplx.Exp)
}

// inWideExpRange reports whether wideExp applies to exp, sinh and cosh of a.
func (env *rsBigEnv) inWideExpRange(a rsBigComplex) bool {
	if !env.wideExp || a.im.Sign() != 0 || a.re.IsInf() {
		return false
	}
	x, _ := a.re.Float64()
	return math.Abs(x) <= rsBigWideExpMax
}

func (env *rsBigEnv) bigLog(a rsBigComplex) (rsBigComplex, bool) {
	return rsBigExactLog(a)
}

// The inverse hyperbolic VALUES as exact logarithms (NIST Handbook 4.37.16, 4.37.21, 4.37.24), so that an answer
// dividing by a + b*asinh(u) keeps its identities at the working precision instead of the 1e-16 of a complex128 lift.
//
// They must equal the complex128 functions everywhere, ON the cuts too, or a 256-bit recheck overturns a correct
// rejection: on a cut the handbook gives both sides (4.37.25), and a single value is a convention, now the
// counter-clockwise one of cmplxInverseCCW (inverse_function_cuts.go) and bigInverse
// (rootsum_highprec_inverse_cuts.go, Ferratica-1n986), which apply it before and after these kernels.
// The kernels below are the OFF-cut computation: bigAtanh uses the quotient form, bigAsinh is conjugate-
// symmetric, and bigAcosh is already the ABOVE value on all of (-inf, 1].
func (env *rsBigEnv) bigAsinh(z rsBigComplex) (rsBigComplex, bool) {
	if z.im.Sign() < 0 {
		v, ok := env.bigAsinh(rsBigComplex{z.re, rsBFloat().Neg(z.im)})
		if !ok {
			return rsBigComplex{}, false
		}
		return rsBigComplex{v.re, rsBFloat().Neg(v.im)}, true
	}
	return env.bigLog(rsBigAdd(z, rsBigSqrt(rsBigAdd(rsBigOne(), rsBigMul(z, z)))))
}

func (env *rsBigEnv) bigAcosh(z rsBigComplex) (rsBigComplex, bool) {
	half := rsBFloat().SetFloat64(0.5)
	plus := rsBigSqrt(rsBigScale(rsBigAdd(z, rsBigOne()), half))
	minus := rsBigSqrt(rsBigScale(rsBigSub(z, rsBigOne()), half))
	v, ok := env.bigLog(rsBigAdd(plus, minus))
	if !ok {
		return rsBigComplex{}, false
	}
	return rsBigScale(v, rsBFloat().SetInt64(2)), true
}

func (env *rsBigEnv) bigAtanh(z rsBigComplex) (rsBigComplex, bool) {
	quotient, ok := rsBigDiv(rsBigAdd(rsBigOne(), z), rsBigSub(rsBigOne(), z))
	if !ok {
		return rsBigComplex{}, false
	}
	v, ok := env.bigLog(quotient)
	if !ok {
		return rsBigComplex{}, false
	}
	return rsBigScale(v, rsBFloat().SetFloat64(0.5)), true
}

func (env *rsBigEnv) bigSinCos(a rsBigComplex) (sin, cos rsBigComplex, ok bool) {
	if s, c, exact := rsBigExactSinCos(a); exact {
		return s, c, true
	}
	if env.valueKernels && a.im.Sign() == 0 && !a.re.IsInf() && a.re.MantExp(nil) <= rsBigTrigReductionBits {
		// The reduction by pi/2 loses that many of the 64 guard bits at most.
		s, c := rsKSinCos(a.re)
		return rsBigComplex{rsRound(s), rsBFloat()}, rsBigComplex{rsRound(c), rsBFloat()}, true
	}
	sin, ok1 := env.lift(a, cmplx.Sin)
	cos, ok2 := env.lift(a, cmplx.Cos)
	return sin, cos, ok1 && ok2
}

func (env *rsBigEnv) bigSinhCosh(a rsBigComplex) (sinh, cosh rsBigComplex, ok bool) {
	if s, c, exact := rsBigExactSinhCosh(a); exact {
		return s, c, true
	}
	if env.inWideExpRange(a) {
		s, c := rsKSinhCosh(a.re)
		return rsBigReal(rsRound(s)), rsBigReal(rsRound(c)), true
	}
	sinh, ok1 := env.lift(a, cmplx.Sinh)
	cosh, ok2 := env.lift(a, cmplx.Cosh)
	return sinh, cosh, ok1 && ok2
}

// evalTop runs eval and turns any big.Float panic (NaN from Inf-Inf, 0/0, exponent overflow) into
// a decline.
func (env *rsBigEnv) evalTop(e ast.Expr) (out rsBigDual, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			out, ok = rsBigDual{}, false
		}
	}()
	return env.eval(e)
}

// eval is evalNode, with every node snapped to the real or the imaginary axis in real-axis mode.
func (env *rsBigEnv) eval(e ast.Expr) (rsBigDual, bool) {
	if env.shared != nil {
		if out, ok := env.shared.value(e); ok {
			return out, true
		}
	}
	out, ok := env.evalNode(e)
	if ok && env.roundJitterExp != 0 && env.isRounded(e) {
		out = env.jitterRounding(out)
	}
	if ok && env.realAxis {
		noise := env.axisNoise
		if noise == 0 {
			noise = cdRealAxisNoise
		}
		out = rsBigDual{rsBigSnapRealAxisWithin(out.v, noise), rsBigSnapRealAxisWithin(out.d, noise)}
	}
	if ok && env.shared != nil {
		env.shared.keep(e, out)
	}
	return out, ok
}

// evalNode mirrors rsEnv.rsEval over the same node set. ok=false is always a decline.
func (env *rsBigEnv) evalNode(e ast.Expr) (rsBigDual, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return rsBigDual{}, false
		}
		return rsBigDualConst(rsBigReal(rsBFloat().SetRat(n.Value))), true
	case *ast.ComplexLiteral:
		if n.Real == nil || n.Imag == nil {
			return rsBigDual{}, false
		}
		return rsBigDualConst(rsBigComplex{rsBFloat().Set(n.Real), rsBFloat().Set(n.Imag)}), true
	case *ast.Symbol:
		if v, ok := env.lookup(n.Name); ok {
			return v, true
		}
		switch strings.ToLower(n.Name) {
		// The constants at the working precision, not math.Pi and math.E: the derivative rules below use
		// the 256-bit pi (erf' = 2/sqrt(pi)*exp(-z^2), DLMF 7.2.1), so a float64 symbol (math.Pi is off by
		// 1.2e-16, its root by a relative 2e-17) left sqrt(pi)*erfi(v) and its own derivative apart, which the cancellation of a reduced
		// incomplete-Gamma answer near u = 0 multiplied to 3e-7 (F^(a+b*(c+d*x)^2)*(c+d*x)^12, RUBI 2.2).
		case "pi":
			return rsBigDualConst(rsBigReal(rsBFloat().Set(rsTransConsts().pi))), true
		case "e":
			return rsBigDualConst(rsBigReal(rsBFloat().Set(rsKExp(rsWF().SetInt64(1))))), true
		case "eulergamma":
			return rsBigDualConst(rsBigReal(bigEulerGamma(rsBigPrec))), true
		case "catalan":
			return rsBigDualConst(rsBigReal(bigCatalan())), true
		}
		return rsBigDual{}, false
	case *ast.UnaryExpr:
		a, ok := env.eval(n.Expr)
		if !ok {
			return rsBigDual{}, false
		}
		if n.Op == ast.UnaryMinus {
			return rsBigDual{rsBigNeg(a.v), rsBigNeg(a.d)}, true
		}
		return a, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return env.evalPow(n)
		}
		l, ok1 := env.eval(n.Left)
		r, ok2 := env.eval(n.Right)
		if !ok1 || !ok2 {
			return rsBigDual{}, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return rsBigDual{rsBigAdd(l.v, r.v), rsBigAdd(l.d, r.d)}, true
		case ast.BinarySub:
			return rsBigDual{rsBigSub(l.v, r.v), rsBigSub(l.d, r.d)}, true
		case ast.BinaryMul:
			return rsBigDual{rsBigMul(l.v, r.v), rsBigAdd(rsBigMul(l.d, r.v), rsBigMul(l.v, r.d))}, true
		case ast.BinaryDiv:
			v, ok := rsBigDiv(l.v, r.v)
			if !ok {
				return rsBigDual{}, false
			}
			num := rsBigSub(rsBigMul(l.d, r.v), rsBigMul(l.v, r.d))
			d, ok := rsBigDiv(num, rsBigMul(r.v, r.v))
			if !ok {
				return rsBigDual{}, false
			}
			return rsBigDual{v, d}, true
		}
		return rsBigDual{}, false
	case *ast.CallExpr:
		out, ok := env.evalCallNode(n)
		if !ok && env.liftCalls {
			return env.liftCall(n) // answer_numeric_eval.go
		}
		return out, ok
	}
	return rsBigDual{}, false
}

// evalCallNode evaluates a call with the kernels of this evaluator; ok=false is a decline.
func (env *rsBigEnv) evalCallNode(n *ast.CallExpr) (rsBigDual, bool) {
	if ast.IsRootNumber(n) {
		re, im, err := rootNumberValue(n, rsBigPrec)
		if err != nil {
			return rsBigDual{}, false
		}
		return rsBigDualConst(rsBigComplex{rsBFloat().Set(re), rsBFloat().Set(im)}), true
	}
	if env.valueKernels {
		if out, handled, ok := env.evalValueKernel(n); handled {
			return out, ok // special_function_value_kernels_big.go
		}
	}
	if deg, k, ok := omegaCallIndices(n); ok {
		w, ok := rsBigOmega(deg, k)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDualConst(w), true
	}
	if env.extended && n.Callee != nil && len(n.Args) == 2 &&
		(isUpperGammaSpelling(n.Callee.Name) || strings.EqualFold(n.Callee.Name, "gammainc")) {
		return env.evalGammaUpper(n)
	}
	if env.extended {
		if out, handled, ok := env.evalBallKernelCall(n); handled {
			return out, ok // special_function_ball_kernels_big.go
		}
	}
	if isE, ok := ellipticBigCall(n); ok && env.extended {
		return env.evalEllipticFE(n, isE) // special_function_elliptic_big.go
	}
	if env.extended && ellipticBigPiCall(n) {
		return env.evalEllipticPi(n) // special_function_elliptic_big.go
	}
	if env.extended && n.Callee != nil && len(n.Args) == 4 {
		if name := strings.ToLower(n.Callee.Name); name == "hypergeometric2f1" || name == "hyp2f1" {
			return env.evalHyp2F1(n)
		}
	}
	if env.extended && n.Callee != nil && len(n.Args) == 6 && strings.EqualFold(n.Callee.Name, "AppellF1") {
		return env.evalAppellF1(n)
	}
	if n.Callee == nil || len(n.Args) != 1 {
		return rsBigDual{}, false
	}
	if strings.EqualFold(n.Callee.Name, rsRootSumPlaceholder) {
		return env.evalBlock(n.Args[0])
	}
	a, ok := env.eval(n.Args[0])
	if !ok {
		return rsBigDual{}, false
	}
	return env.evalCall(strings.ToLower(n.Callee.Name), a)
}

// evalPow handles `l ^ p/q` for a constant rational exponent, which is every power a real answer
// contains (integer powers, square roots, the 1/3, 1/4, 1/6 radicals). A non-constant or
// irrational exponent is a decline: the float64 path evaluates it, this one does not.
func (env *rsBigEnv) evalPow(n *ast.BinaryExpr) (rsBigDual, bool) {
	l, ok := env.eval(n.Left)
	if !ok {
		return rsBigDual{}, false
	}
	q, okq := evalNumericRationalConstant(n.Right)
	if !okq || q == nil || !q.Num().IsInt64() || !q.Denom().IsInt64() {
		if env.extended {
			return env.evalPowGeneral(l, n.Right)
		}
		return rsBigDual{}, false
	}
	pn, qd := q.Num().Int64(), q.Denom().Int64()
	if pn > rsBigMaxExpNumerator || pn < -rsBigMaxExpNumerator || qd > rsBigMaxExpDenominator {
		return rsBigDual{}, false
	}
	p, den := int(pn), int(qd)
	if den == 1 {
		val, ok := rsBigPowInt(l.v, p)
		if !ok {
			return rsBigDual{}, false
		}
		if l.d.isZero() || p == 0 {
			return rsBigDual{val, rsBigZero()}, true
		}
		// p * l^(p-1) * l', with no division by l when p >= 1.
		pm1, ok := rsBigPowInt(l.v, p-1)
		if !ok {
			return rsBigDual{}, false
		}
		pf := rsBFloat().SetInt64(int64(p))
		return rsBigDual{val, rsBigScale(rsBigMul(pm1, l.d), pf)}, true
	}
	root, ok := rsBigRoot(l.v, den)
	if !ok {
		return rsBigDual{}, false
	}
	val, ok := rsBigPowInt(root, p)
	if !ok {
		return rsBigDual{}, false
	}
	if l.d.isZero() {
		return rsBigDual{val, rsBigZero()}, true
	}
	// d/dx l^(p/q) = (p/q) * l^(p/q) * l'/l.
	t, ok := rsBigDiv(rsBigMul(val, l.d), l.v)
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{val, rsBigScale(t, rsBFloat().SetRat(q))}, true
}

// evalPowGeneral is u^w = exp(w*log u) on the principal branch, for an exponent that is not a
// constant rational (a variable exponent such as x^x, or an irrational constant). It is reached only
// when env.extended is set. The values of log and exp are the exact kernels (Ferratica-
// mdz9k; an exp argument beyond rsBigTransMax is lifted, and the caller's lift-sensitivity guard
// covers that, Ferratica-23vv).
func (env *rsBigEnv) evalPowGeneral(l rsBigDual, rightExpr ast.Expr) (rsBigDual, bool) {
	r, ok := env.eval(rightExpr)
	if !ok || l.v.isZero() {
		return rsBigDual{}, false
	}
	lg, ok := env.bigLog(l.v)
	if !ok {
		return rsBigDual{}, false
	}
	ld, ok := rsBigDiv(l.d, l.v)
	if !ok {
		return rsBigDual{}, false
	}
	prodV := rsBigMul(r.v, lg)
	prodD := rsBigAdd(rsBigMul(r.d, lg), rsBigMul(r.v, ld))
	ev, ok := env.bigExp(prodV)
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{ev, rsBigMul(ev, prodD)}, true
}

func (env *rsBigEnv) evalCall(name string, a rsBigDual) (rsBigDual, bool) {
	one := rsBigOne()
	switch name {
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
		return env.evalHyperbolicCall(name, a)
	case "cbrt", "acos", "arccos", "si", "ci", "shi", "chi", "ei", "li", "erf", "erfc", "erfi":
		if !env.extended {
			return rsBigDual{}, false
		}
		return env.evalExtendedCall(name, a)
	case "cl_2", "cl2", "clausen2", "clausen":
		if !env.extended {
			return rsBigDual{}, false
		}
		return env.evalClausen2(a) // special_function_polylog_big.go
	case "li2", "li_2", "dilog", "dilogarithm", "acot", "arccot", "asec", "arcsec", "acsc", "arccsc",
		"fresnels", "fresnelc", "lambertw", "lambert_w", "productlog":
		if !env.extended {
			return rsBigDual{}, false
		}
		out, _, ok := env.evalVetoKernelCall(name, a) // special_function_veto_kernels_big.go
		return out, ok
	case "sqrt":
		s := rsBigSqrt(a.v)
		if a.d.isZero() {
			return rsBigDual{s, rsBigZero()}, true
		}
		d, ok := rsBigDiv(a.d, rsBigScale(s, rsBFloat().SetInt64(2)))
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{s, d}, true
	case "log", "ln":
		lv, ok := env.bigLog(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		d, ok := rsBigDiv(a.d, a.v)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{lv, d}, true
	case "exp":
		ex, ok := env.bigExp(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{ex, rsBigMul(ex, a.d)}, true
	case "sin":
		sv, cv, ok := env.bigSinCos(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{sv, rsBigMul(cv, a.d)}, true
	case "cos":
		sv, cv, ok := env.bigSinCos(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{cv, rsBigNeg(rsBigMul(sv, a.d))}, true
	case "tan":
		// tan = sin/cos on the exact pair (a lifted pair when the argument is out of range). A
		// zero cos is a pole: a decline, never a mismatch.
		sv, cv, ok := env.bigSinCos(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		tv, ok := rsBigDiv(sv, cv)
		if !ok {
			return rsBigDual{}, false
		}
		d, ok := rsBigDiv(a.d, rsBigMul(cv, cv))
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{tv, d}, true
	case "sec", "csc", "cot":
		// Meromorphic, no cut (see the "sec" case of rsEval). The VALUES of sin and cos are the
		// exact kernels; 1/cos, 1/sin, cos/sin and each derivative factor (sin/cos^2, -cos/sin^2,
		// -1/sin^2) are exact 256-bit algebra on that pair. A zero denominator is a decline, as
		// for tan.
		sv, cv, ok := env.bigSinCos(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		var v, fac rsBigComplex
		switch name {
		case "sec":
			if v, ok = rsBigDiv(one, cv); !ok {
				return rsBigDual{}, false
			}
			// D(sec u) = sin u / cos^2 u * u'
			if fac, ok = rsBigDiv(sv, rsBigMul(cv, cv)); !ok {
				return rsBigDual{}, false
			}
		case "csc":
			if v, ok = rsBigDiv(one, sv); !ok {
				return rsBigDual{}, false
			}
			// D(csc u) = -cos u / sin^2 u * u'
			if fac, ok = rsBigDiv(cv, rsBigMul(sv, sv)); !ok {
				return rsBigDual{}, false
			}
			fac = rsBigNeg(fac)
		default: // cot
			if v, ok = rsBigDiv(cv, sv); !ok {
				return rsBigDual{}, false
			}
			// D(cot u) = -u' / sin^2 u
			if fac, ok = rsBigDiv(one, rsBigMul(sv, sv)); !ok {
				return rsBigDual{}, false
			}
			fac = rsBigNeg(fac)
		}
		return rsBigDual{v, rsBigMul(fac, a.d)}, true
	// atan, atanh, asin, asinh and acosh (and acos, in evalExtendedCall) take a value exactly on a cut by
	// counter-clockwise continuity, with a derivative of the same branch (bigInverse,
	// rootsum_highprec_inverse_cuts.go, Ferratica-1n986).
	case "atan", "arctan", "atanh", "arctanh", "asin", "arcsin", "asinh", "arcsinh", "acosh", "arccosh":
		v, f, ok := env.bigInverse(rsBigInverseName(name), a.v)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{v, rsBigMul(f, a.d)}, true
	case "acoth", "arccoth":
		reciprocal, ok := rsBigDiv(one, a.v)
		if !ok {
			return rsBigDual{}, false
		}
		v, _, ok := env.bigInverse("atanh", reciprocal)
		if !ok {
			return rsBigDual{}, false
		}
		d, ok := rsBigDiv(a.d, rsBigSub(one, rsBigMul(a.v, a.v)))
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{v, d}, true
	case "asech", "arcsech", "arsech", "acsch", "arccsch", "arcsch":
		// arcsech z = arccosh(1/z), arccsch z = arcsinh(1/z) (NIST Handbook 4.37.7, 4.37.8).
		w, ok := rsBigDiv(one, a.v)
		if !ok {
			return rsBigDual{}, false
		}
		dw, ok := rsBigDiv(a.d, rsBigMul(a.v, a.v))
		if !ok {
			return rsBigDual{}, false
		}
		reciprocal := rsBigDual{w, rsBigSub(rsBigZero(), dw)}
		if name == "asech" || name == "arcsech" || name == "arsech" {
			return env.evalCall("acosh", reciprocal)
		}
		return env.evalCall("asinh", reciprocal)
	}
	return rsBigDual{}, false
}

// evalHyperbolicCall evaluates sinh, cosh and the quotients tanh = sinh/cosh, coth = cosh/sinh,
// sech = 1/cosh and csch = 1/sinh (NIST Handbook 4.28.1-4.28.7), the node set of the "sinh" case
// of rsEval. The VALUES of sinh and cosh are the exact kernel (rsBigExactSinhCosh); each quotient
// and each derivative factor (4.34.1-4.34.6: 1/cosh^2, -1/sinh^2, -sinh/cosh^2, -cosh/sinh^2) is
// exact 256-bit algebra on that pair, as for sec, csc and cot. A zero denominator is a pole: a
// decline.
//
// An argument beyond rsBigTransMax is LIFTED only in the extended environment. The plain one
// declines there, so every hyperbolic value a plain verdict rests on is exact and adds nothing to
// the lift sensitivity (Ferratica-hcfu5). Before hcfu5 the plain environment declined every
// hyperbolic call, so each float64 disagreement on a sinh/cosh integrand or answer was ambiguous
// and verifyRenderedAnswerNumeric could decline a wrong hyperbolic answer but never refute it.
func (env *rsBigEnv) evalHyperbolicCall(name string, a rsBigDual) (rsBigDual, bool) {
	if !env.extended && !rsBigTransInRange(a.v) {
		return rsBigDual{}, false
	}
	sv, cv, ok := env.bigSinhCosh(a.v)
	if !ok {
		return rsBigDual{}, false
	}
	one := rsBigOne()
	var v, fac rsBigComplex
	switch name {
	case "sinh":
		v, fac = sv, cv
	case "cosh":
		v, fac = cv, sv
	case "tanh":
		if v, ok = rsBigDiv(sv, cv); !ok {
			return rsBigDual{}, false
		}
		// D(tanh u) = u' / cosh^2 u
		if fac, ok = rsBigDiv(one, rsBigMul(cv, cv)); !ok {
			return rsBigDual{}, false
		}
	case "coth":
		if v, ok = rsBigDiv(cv, sv); !ok {
			return rsBigDual{}, false
		}
		// D(coth u) = -u' / sinh^2 u
		if fac, ok = rsBigDiv(one, rsBigMul(sv, sv)); !ok {
			return rsBigDual{}, false
		}
		fac = rsBigNeg(fac)
	case "sech":
		if v, ok = rsBigDiv(one, cv); !ok {
			return rsBigDual{}, false
		}
		// D(sech u) = -sinh u / cosh^2 u * u'
		if fac, ok = rsBigDiv(sv, rsBigMul(cv, cv)); !ok {
			return rsBigDual{}, false
		}
		fac = rsBigNeg(fac)
	case "csch":
		if v, ok = rsBigDiv(one, sv); !ok {
			return rsBigDual{}, false
		}
		// D(csch u) = -cosh u / sinh^2 u * u'
		if fac, ok = rsBigDiv(cv, rsBigMul(sv, sv)); !ok {
			return rsBigDual{}, false
		}
		fac = rsBigNeg(fac)
	default:
		return rsBigDual{}, false
	}
	return rsBigDual{v, rsBigMul(fac, a.d)}, true
}

// evalBlock sums c(z)*log(v(x,z)) over the precomputed roots of block idx. Each root is a CONSTANT
// with respect to x (INVARIANT 1 of rsEnv.evalBlock), so z enters with a zero derivative.
func (env *rsBigEnv) evalBlock(idxExpr ast.Expr) (rsBigDual, bool) {
	lit, ok := idxExpr.(*ast.NumberLiteral)
	if !ok || lit.Value == nil || !lit.Value.IsInt() || !lit.Value.Num().IsInt64() {
		return rsBigDual{}, false
	}
	idx := int(lit.Value.Num().Int64())
	if idx < 0 || idx >= len(env.blocks) || idx >= len(env.roots) || len(env.roots[idx]) == 0 {
		return rsBigDual{}, false
	}
	blk := env.blocks[idx]
	saved, had := env.syms[blk.zVar]
	defer func() {
		if had {
			env.syms[blk.zVar] = saved
		} else {
			delete(env.syms, blk.zVar)
		}
	}()
	total := rsBigDual{rsBigZero(), rsBigZero()}
	for _, z := range env.roots[idx] {
		env.syms[blk.zVar] = rsBigDualConst(z)
		c, ok1 := env.eval(blk.coeff)
		v, ok2 := env.eval(blk.arg)
		if !ok1 || !ok2 {
			return rsBigDual{}, false
		}
		lv, ok := env.bigLog(v.v)
		if !ok {
			return rsBigDual{}, false
		}
		q, ok := rsBigDiv(v.d, v.v)
		if !ok {
			return rsBigDual{}, false
		}
		term := rsBigDual{
			rsBigMul(c.v, lv),
			rsBigAdd(rsBigMul(c.d, lv), rsBigMul(c.v, q)),
		}
		total = rsBigDual{rsBigAdd(total.v, term.v), rsBigAdd(total.d, term.d)}
	}
	return total, true
}

// evalExtendedCall evaluates the functions only the extended environment admits (see
// rsBigEnv.extended): cbrt as the principal cube root, arccos as the lifted principal value with
// the exact derivative factor -1/sqrt(1-v^2), and Si/Ci, Shi/Chi, erf/erfc/erfi, Ei and li as lifted
// primitive values with exact derivative factors (trigonometric, hyperbolic, exponential, and 1/Log z for
// li). The hyperbolic functions are evalHyperbolicCall, in both
// environments. A zero denominator is a decline, never a mismatch.
func (env *rsBigEnv) evalExtendedCall(name string, a rsBigDual) (rsBigDual, bool) {
	switch name {
	case "si", "ci":
		// NIST 6.2.9 and 6.2.11: Si'=sin(z)/z, Ci'=cos(z)/z.
		// https://dlmf.nist.gov/6.2#E9 and https://dlmf.nist.gov/6.2#E11
		// The primitive's value is lifted (and participates in the
		// caller's lift-sensitivity check); its derivative is computed
		// algebraically using the 256-bit trigonometric kernels.
		if a.v.isZero() {
			if name == "si" {
				return rsBigDual{rsBigZero(), a.d}, true
			}
			return rsBigDual{}, false
		}
		value, ok := env.lift(a.v, func(z complex128) complex128 {
			var v complex128
			var valid bool
			if name == "si" {
				v, valid = cmplxSi(z)
			} else {
				v, valid = cmplxCi(z)
			}
			if !valid {
				return complex(math.NaN(), math.NaN())
			}
			return v
		})
		if !ok {
			return rsBigDual{}, false
		}
		s, c, ok := env.bigSinCos(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		if name == "ci" {
			s = c
		}
		derivative, ok := rsBigDiv(rsBigMul(s, a.d), a.v)
		return rsBigDual{value, derivative}, ok
	case "shi", "chi":
		// NIST 6.2.15 and 6.2.16: Shi'=sinh(z)/z, Chi'=cosh(z)/z (Ferratica-3i86i). As for
		// Si/Ci, the primitive's value is lifted and its derivative is computed algebraically, here
		// with the 256-bit hyperbolic kernels.
		if a.v.isZero() {
			if name == "shi" {
				return rsBigDual{rsBigZero(), a.d}, true
			}
			return rsBigDual{}, false
		}
		value, ok := env.lift(a.v, func(z complex128) complex128 {
			var v complex128
			var valid bool
			if name == "shi" {
				v, valid = cmplxShi(z)
			} else {
				v, valid = cmplxChi(z)
			}
			if !valid {
				return complex(math.NaN(), math.NaN())
			}
			return v
		})
		if !ok {
			return rsBigDual{}, false
		}
		sh, ch, ok := env.bigSinhCosh(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		if name == "chi" {
			sh = ch
		}
		derivative, ok := rsBigDiv(rsBigMul(sh, a.d), a.v)
		return rsBigDual{value, derivative}, ok
	case "erf", "erfc", "erfi":
		// DLMF 7.2.1-7.2.2: erf' = (2/sqrt(pi))*exp(-z^2) = -erfc'; erfi(z) = -i*erf(i*z), so
		// erfi' = (2/sqrt(pi))*exp(z^2) (Ferratica-rz05c). As for Si/Ci, the value is lifted (and
		// enters the caller's lift-sensitivity check) and the derivative uses the 256-bit exponential, so
		// that a large constant multiple of erf(u) whose derivative cancels, K*erf(v) with erf(v) ~ 1, is
		// differentiated exactly.
		value, ok := env.lift(a.v, func(z complex128) complex128 {
			var v complex128
			var valid bool
			switch name {
			case "erf":
				v, valid = cmplxErf(z)
			case "erfc":
				v, valid = cmplxErfc(z)
			default:
				v, valid = cmplxErfi(z)
			}
			if !valid {
				return complex(math.NaN(), math.NaN())
			}
			return v
		})
		if !ok {
			return rsBigDual{}, false
		}
		square := rsBigMul(a.v, a.v)
		if name != "erfi" {
			square = rsBigNeg(square)
		}
		ex, ok := env.bigExp(square)
		if !ok {
			return rsBigDual{}, false
		}
		twoOverSqrtPi := rsBFloat().Quo(rsBFloat().SetInt64(2), rsBFloat().Sqrt(bigPi(rsBigPrec)))
		if name == "erfc" {
			twoOverSqrtPi.Neg(twoOverSqrtPi)
		}
		return rsBigDual{value, rsBigScale(rsBigMul(ex, a.d), twoOverSqrtPi)}, true
	case "ei":
		// NIST 6.2.5: Ei'=exp(z)/z. As for Shi/Chi, the value is lifted and the derivative is computed with
		// the 256-bit exponential kernel, so a constant multiple of Ei(u) adds no sensitivity.
		value, ok := env.lift(a.v, func(z complex128) complex128 {
			v, valid := cmplxEi(z)
			if !valid {
				return complex(math.NaN(), math.NaN())
			}
			return v
		})
		if !ok {
			return rsBigDual{}, false
		}
		ex, ok := env.bigExp(a.v)
		if !ok {
			return rsBigDual{}, false
		}
		derivative, ok := rsBigDiv(rsBigMul(ex, a.d), a.v)
		return rsBigDual{value, derivative}, ok
	case "li":
		// NIST 6.2.8: li(x) = Ei(ln x), so li'(z) = 1/ln z (Ferratica-vw8l4 follow-up). The value
		// is cdLogIntegralOf's: Ei, continued with the principal log as in cmplxEi, at the principal
		// Log z, so the cut is (-inf, 1]. As for Ei it is lifted, here at the exact 256-bit Log z; the
		// derivative a.d/Log z is exact, so a constant multiple of li(u) adds no sensitivity. li has a
		// logarithmic singularity at z = 1 and is undefined at z = 0: both are declines.
		if a.v.isZero() {
			return rsBigDual{}, false
		}
		lg, ok := env.bigLog(a.v)
		if !ok || lg.isZero() {
			return rsBigDual{}, false
		}
		value, ok := env.lift(lg, func(l complex128) complex128 {
			v, valid := cmplxEi(l)
			if !valid {
				return complex(math.NaN(), math.NaN())
			}
			return v
		})
		if !ok {
			return rsBigDual{}, false
		}
		derivative, ok := rsBigDiv(a.d, lg)
		return rsBigDual{value, derivative}, ok
	case "cbrt":
		root, ok := rsBigRoot(a.v, 3)
		if !ok {
			return rsBigDual{}, false
		}
		if a.d.isZero() {
			return rsBigDual{root, rsBigZero()}, true
		}
		t, ok := rsBigDiv(rsBigMul(root, a.d), a.v)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{root, rsBigScale(t, rsBFloat().SetRat(big.NewRat(1, 3)))}, true
	case "acos", "arccos":
		v, f, ok := env.bigInverse("acos", a.v)
		if !ok {
			return rsBigDual{}, false
		}
		return rsBigDual{v, rsBigMul(f, a.d)}, true
	}
	return rsBigDual{}, false
}

// evalGammaUpper is GAMMA(s, z) for a constant real order s in the extended environment: the value is lifted
// (cmplxGammaUpperAnyOrder, like Si/Ci/Ei above) and the derivative -z^(s-1)*exp(-z)*z' is computed with the
// 256-bit kernels (NIST Handbook 8.8.13), so a locally constant unit times Gamma adds no sensitivity.
func (env *rsBigEnv) evalGammaUpper(n *ast.CallExpr) (rsBigDual, bool) {
	order, ok := env.eval(n.Args[0])
	if !ok || !order.d.isZero() {
		return rsBigDual{}, false
	}
	oc, ok := order.v.c128()
	if !ok || imag(oc) != 0 {
		return rsBigDual{}, false
	}
	z, ok := env.eval(n.Args[1])
	if !ok || z.v.isZero() {
		return rsBigDual{}, false
	}
	value, ok := env.lift(z.v, func(w complex128) complex128 {
		v, valid := cmplxGammaUpperAnyOrder(real(oc), w)
		if !valid {
			return complex(math.NaN(), math.NaN())
		}
		return v
	})
	if !ok {
		return rsBigDual{}, false
	}
	lg, ok := env.bigLog(z.v)
	if !ok {
		return rsBigDual{}, false
	}
	pow, ok := env.bigExp(rsBigMul(rsBigSub(order.v, rsBigOne()), lg))
	if !ok {
		return rsBigDual{}, false
	}
	ex, ok := env.bigExp(rsBigNeg(z.v))
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{value, rsBigNeg(rsBigMul(rsBigMul(pow, ex), z.d))}, true
}
