package polynomial

// Numerical verification of RENDERED root-sum answers, for RUBI comparison only.
//
// WHY THIS EXISTS. A root-sum answer is printed as
//
//	Σ_{z: P(z) = 0} c(z)*log(v(x,z))
//
// which parser.Parse cannot read (the '{' after the Σ_ prefix is an illegal token), so
// VerifyByDifferentiation reports "skipped: unsupported verification syntax" and the RUBI
// comparison declines a result that may well be correct. The representation layer for these
// answers already exists in rootsum_numeric_eval.go (block extraction, root finding, coefficient
// interpolation) and it does re-evaluate each block at every sample point, so it tracks x
// correctly. It evaluates only at REAL x, though, with every parameter positive. It used to drop the
// PHASE as well: evalOneRootSumBlock accumulated c*log|v|, and for a conjugate pair of residues the
// phase is precisely what assembles into an arctangent. It now pairs conjugate terms and keeps
// 2*Re(c*Log(v)) (rootSumRealBranchValue), but a real-line check still cannot see a branch defect
// off the real axis, nor a parameter sign it never samples. This file adds the missing piece:
// differentiation of the rendered form in the COMPLEX plane, at both signs of every parameter.
//
// WHAT THIS IS, AND IS NOT. This is NUMERICAL verification: forward-mode complex automatic
// differentiation of the rendered answer, compared against the integrand at sampled points. It is
// NOT an exact certificate and must never be described or recorded as a proof. RubiResultEquivalent
// already decides several representation families numerically (rubiExpPolyTrigEquivalent,
// rubiTrigCarrierEquivalent, chebyshevResultNumericOutcome), and this follows the same contract:
// only a positive result is evidence of equality, and everything else declines.
//
// TRI-STATE CONTRACT.
//
//	Match    - derivative agreement established at every valid sample, over enough samples, no
//	           sample whose disagreement could not be explained, and every parameter exercised at
//	           both signs (rsSignCoverage)
//	Mismatch - a disagreement that SURVIVES a 256-bit re-evaluation of the same sample and that the
//	           lifted transcendental values cannot explain (rsBigLiftSensitivity)
//	Decline  - unsupported syntax, unavailable roots, unusable samples, near-singular points,
//	           repeated or poorly separated roots, non-finite values, too few valid samples, a
//	           parameter never exercised at one of its two signs, or a disagreement that could not
//	           be adjudicated
//
// Decline and Mismatch both mean "not equal here"; neither is ever allowed to become equality.
//
// WHAT MISMATCH CLAIMS. Mismatch says D(answer) differs from the integrand at a point of C, every
// radical, logarithm and power taken on its principal branch (Corless-Jeffrey 1996). It is a
// statement about the principal-branch FUNCTION on the plane, not about the real line, and one
// confirmed sample is enough. An answer that is correct for every real x but wrong on a remote
// component of C is therefore a Mismatch: sqrt(x^2+1)*sqrt(x^2+4) merged into
// sqrt(x^4+5*x^2+4) is a correct real antiderivative (its radicands are positive on R) yet differs
// by a sign at x = 1.1 + 3i, and RUBI's real-line criterion would accept it where this verifier
// refuses. That is deliberate (the same function must denote the same branch everywhere it is
// defined, which is what the transport of Ferratica-mx1l restores by writing the answer
// in the integrand's own radicals). RubiResultEquivalent counts only a Match as evidence
// (rubiVerifiesIfCheap), so a Mismatch that is not a wrong REAL answer costs a PASS and can never
// create one.
//
// BRANCH-AWARE, DETERMINISTIC, WELL-CONDITIONED (Ferratica-bv3j). Three defects made the
// first version of this verifier unsafe, and each is closed by one design decision.
//
//  1. BRANCH-BLIND. It sampled only real x >= maxParam + 0.9, where every merged pair
//     sqrt(A)*sqrt(B) = sqrt(A*B) happens to hold. The answer
//     Sigma_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)  for 1/(x*sqrt(-1+x)*sqrt(1+x))
//     differentiates to the integrand there and to MINUS the integrand for Re x < -1 (the unwinding
//     number K of Corless-Jeffrey 1996 is nonzero on that component), yet was reported Match, and
//     RubiResultEquivalent accepted it. Samples are now rsVerifySamples: off the real axis (the
//     strip Im = +-0.1 over both signs of Re x, four far points, and a sweep of rays every 15
//     degrees at three radii), so the components of C that low- and moderate-degree radical
//     towers occupy are visited from both half-planes. That is a finite sample, not a proof that
//     every component is visited: see rsVerifySamples for what is and is not guaranteed. A sample
//     within rsCutTol (relative) of a principal cut of any sqrt, log, non-integer power, asin,
//     atanh, atan, asinh, acosh, arcsech or arccsch argument is discarded: there the two evaluators could disagree about the
//     sheet, and a sheet disagreement is not an antiderivative disagreement. The one exception is a
//     parameter-only constant whose imaginary part is exactly zero (sqrt(b) with b < 0), which
//     both evaluators place on the closed top of the cut (noteCutArg).
//  2. NONDETERMINISTIC AND DEGENERATE BINDINGS. Parameters came from map iteration (the order, hence
//     the value of each parameter, changed from run to run), ps[i%3] forced the fourth parameter
//     equal to the first, five parameter sets were iterated even with no parameters (counting one
//     point five times towards rsMinValidSamples), and symbol lookup lower-cased names, so the
//     parameters A and a of x^(7/2)*(A+B*x^2)/(a+b*x^2) shared one value and the defining
//     polynomial degenerated ((b*A-a*B)^4 = 0) -- the old Match was a verdict on a degenerate
//     slice. Parameters are now sorted and bound case-exactly, each to a DISTINCT real value
//     (rsVerifyBindings), and no parameters means one binding.
//  3. FLOAT64 CONDITIONING. Roots interpolated in float64 were wrong for wide-dynamic-range P
//     (rootsum_robust_roots.go), and float64 cancels in large templates. Roots are recovered once
//     per (block, binding) at 256 bits and validated against the printed P, and a float64
//     disagreement counts only if the same sample, re-evaluated at 256 bits
//     (rootsum_highprec_eval.go), still disagrees.
//
// WHAT A SAMPLE CAN BE (rsSampleState). Unusable: an evaluation fails, |integrand| is outside
// [rsMinLogArg, 1/rsMinLogArg], the cut guard fires, a float64 AGREEMENT is noise-dominated (the
// cancellation guard, measured against |integrand| and applied to agreements only), or the roots
// could not be recovered. Match: float64 relative error <= rsMatchTol, or float64 disagrees and the
// 256-bit re-evaluation agrees (the float64 discrepancy was conditioning). Mismatch: float64
// disagrees and the 256-bit re-evaluation is > rsMismatchTol and not explained by the lifted
// transcendental values. Ambiguous: float64 disagrees and the 256-bit re-evaluation can neither
// agree nor refute (it failed, landed between the two tolerances, or the disagreement is within
// what the lifted values could produce). Every float64 DISAGREEMENT reaches the 256-bit arbiter;
// none is discarded as cancellation. An ambiguous sample is not allowed to be ignored: it is
// evidence of a disagreement we could not adjudicate, so a verdict with an ambiguous sample is at
// best Decline.
//
// RUBI AND THE TRANSPORT. rsRenderedAgreement is the reusable core: the same parse, the same
// per-binding root recovery, the same per-sample classification, for caller-chosen bindings and
// samples. The root-sum radical transport (Ferratica-mx1l) uses it to decide which sign
// of each transported radical is the integrand's own branch.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

type renderedVerdict int

const (
	renderedDecline renderedVerdict = iota
	renderedMatch
	renderedMismatch
)

func (v renderedVerdict) String() string {
	switch v {
	case renderedMatch:
		return "Match"
	case renderedMismatch:
		return "Mismatch"
	default:
		return "Decline"
	}
}

// Tolerances. matchTol accepts a sample; a sample is only allowed to DEMONSTRATE disagreement when
// it is far outside it, so that ordinary conditioning noise declines rather than falsely rejecting.
const (
	rsMatchTol        = 1e-6
	rsMismatchTol     = 1e-2
	rsMinValidSamples = 6
	// rsMaxRootDegree bounds the defining polynomial of a block (cost, not correctness): the roots are
	// recovered at 256 bits and validated against the printed polynomial at every binding. It was 12;
	// the root sum of 1/(a + b*cos(x)^8) over tan(x/2) has degree 16 and declined unseen
	// (Ferratica-mdz9k), while at 16 it Matches at ~80 samples per binding and a 11/10-scaled
	// copy is a confirmed Mismatch. It was then 16; x^(1/3)/(1-x^6) is rational in u = x^(1/3) with
	// denominator 1 - u^18, so its root sum runs over the 18th roots of unity and declined unseen
	// (RUBI 1.1.3 line 1378). At 18 it Matches and a 11/10-scaled copy is a confirmed Mismatch.
	rsMaxRootDegree    = 18
	rsMinRootSeparatio = 1e-6
	rsMinLogArg        = 1e-8
	// A root sum's derivative is a sum of O(1) terms that can cancel down to the size of the
	// integrand. When the largest term exceeds rsMaxCancellation times |integrand| the surviving
	// digits of an AGREEMENT are noise, and a relative comparison there says nothing about
	// correctness -- so such a sample is unusable, NOT a match. 1e7 leaves roughly seven significant
	// digits against machine epsilon, which is what the 1e-6 match tolerance needs. (It is measured
	// against |integrand|, the denominator of the comparison, and not against |D(answer)|: a wrong
	// answer whose derivative nearly vanishes is not cancellation noise, and a disagreement is
	// settled by the 256-bit arbiter whatever the cancellation.)
	rsMaxCancellation = 1e7
	// rsCutTol: a sample is unusable when the argument of a sqrt, log, non-integer power, asin,
	// atanh, atan, asinh, acosh, arcsech or arccsch (in either the answer or the integrand) lies within
	// this RELATIVE distance of that function's principal cut. On the cut the principal value is decided by the sign of a
	// zero, which float64 and 256-bit arithmetic need not share.
	rsCutTol = 1e-8
)

// rsDual is a forward-mode complex dual number: value and derivative with respect to the
// integration variable.
type rsDual struct{ v, d complex128 }

func rsConst(c complex128) rsDual { return rsDual{c, 0} }

func rsFinite(a rsDual) bool {
	for _, c := range []complex128{a.v, a.d} {
		if math.IsNaN(real(c)) || math.IsNaN(imag(c)) ||
			math.IsInf(real(c), 0) || math.IsInf(imag(c), 0) {
			return false
		}
	}
	return true
}

// rsEnv carries the symbol bindings and the extracted root-sum blocks.
type rsEnv struct {
	// syms are looked up by the EXACT symbol name first, then by its lower-cased name, so a caller
	// binds parameters in their own case (A and a are different parameters) while a lower-cased
	// binding still serves a symbol that was never bound exactly. rsRenderedAgreement guarantees
	// that every symbol it evaluates is bound exactly, so the fallback never conflates two names.
	syms   map[string]rsDual
	blocks []numericRootSumBlock
	// roots[i] is the FULL root multiset of block i's defining polynomial at the current binding,
	// recovered once per (block, binding) by rsRecoverRoots. Nil for the integrand's environment.
	roots [][]complex128
	// variable is the integration variable. The derivative formula below treats each root z as a
	// CONSTANT, which is only legitimate when the defining polynomial does not involve it.
	variable string
	// maxTermMag is the largest single contribution seen while summing over roots, used to
	// detect destructive cancellation in the total.
	maxTermMag float64
	// minCut is the smallest relative distance to a principal cut seen by any branch-sensitive
	// function this sample (1 = none seen). See rsCutDistance.
	minCut float64
	// constMemo caches pureConstant by AST node.
	constMemo map[ast.Expr]bool
}

func newRsEnv(blocks []numericRootSumBlock, roots [][]complex128, variable string) *rsEnv {
	return &rsEnv{syms: map[string]rsDual{}, blocks: blocks, roots: roots, variable: variable, minCut: 1}
}

func (env *rsEnv) lookup(name string) (rsDual, bool) {
	if v, ok := env.syms[name]; ok {
		return v, true
	}
	if v, ok := env.syms[strings.ToLower(name)]; ok {
		return v, true
	}
	return rsDual{}, false
}

// rsCutKind names the principal cut of a branch-sensitive function.
type rsCutKind int

const (
	rsCutNegReal   rsCutKind = iota // sqrt, log, non-integer power: the negative real axis
	rsCutOutsideRe                  // asin, atanh: the real rays |Re v| > 1
	rsCutImagAxis                   // atan: the imaginary rays |Im v| > 1
)

// rsCutDistance is the RELATIVE distance from v to the principal cut of the given kind: 1 when v is
// off the cut's half-plane or segment, and |Im v|/|v| (the sine of the angle to the cut) when it is
// on that side. 0 at a branch point, so a sample that evaluates a function AT its branch point is
// rejected too.
func rsCutDistance(kind rsCutKind, v complex128) float64 {
	a := cmplx.Abs(v)
	if a == 0 {
		// Zero is the branch point of sqrt, log and powers. It is nowhere near the cuts of arctan,
		// arcsin and atanh, whose branch points are +-i and +-1: the arctan(0) that the exact core
		// leaves in the primitive of arctan(x*sqrt(1+x^2)) (RUBI Charlwood) made every sample unusable.
		if kind == rsCutNegReal {
			return 0
		}
		return 1
	}
	switch kind {
	case rsCutNegReal:
		if real(v) < 0 {
			return math.Abs(imag(v)) / a
		}
	case rsCutOutsideRe:
		if math.Abs(real(v)) > 1 {
			return math.Abs(imag(v)) / a
		}
	case rsCutImagAxis:
		if math.Abs(imag(v)) > 1 {
			return math.Abs(real(v)) / a
		}
	}
	return 1
}

func (env *rsEnv) noteCut(kind rsCutKind, v complex128) {
	if d := rsCutDistance(kind, v); d < env.minCut {
		env.minCut = d
	}
}

// rsCanon is v with a zero imaginary part made +0. The principal branch is closed on the top of
// its cut (Corless-Jeffrey 1996, p.28: -pi < arg z <= pi), so the real number -2 has argument +pi
// and sqrt(-2) = +i*sqrt(2); but float64 negation of a real gives (-2, -0), whose argument math/cmplx
// takes as -pi (Atan2(-0, -2)) and whose square root it returns as -i*sqrt(2). A sign of zero is not
// part of the number, so every branch-sensitive function is applied to the canonical form, which
// is also the sheet the 256-bit evaluator takes (rsBigComplex.c128, rsBigSqrt).
func rsCanon(v complex128) complex128 {
	if imag(v) == 0 {
		return complex(real(v), math.Copysign(0, 1))
	}
	return v
}

// noteCutArg is noteCut for the argument expression arg whose value is v. A PURE CONSTANT argument
// (one that mentions neither the variable, a block variable nor a root-sum placeholder: a literal,
// a parameter, or arithmetic and square roots of those) whose imaginary part is EXACTLY zero lies
// on a negative-real cut in a way that is not noise: the parameter bindings are exact reals, the
// arithmetic on them keeps an imaginary part of exactly 0, and both evaluators take the closed-on-
// top sheet (rsCanon, rsBigComplex.c128). Discarding such a sample would discard every sample of
// a binding in which sqrt(b) has b < 0, so a parametric answer would never be tested at the sign
// that separates sqrt(a*x) from sqrt(a)*sqrt(x). A constant whose imaginary part is merely SMALL
// (a power that came back through polar form, a root of P) keeps the guard, and so does any
// argument that depends on the variable or on a root (Newton noise in a root, or in x, decides
// the sheet there), and any cut that is not the negative real axis.
func (env *rsEnv) noteCutArg(kind rsCutKind, v complex128, arg ast.Expr) {
	if kind == rsCutNegReal && imag(v) == 0 && env.pureConstant(arg) {
		return
	}
	env.noteCut(kind, v)
}

// pureConstant reports whether e mentions neither the variable, nor any block variable, nor a
// root-sum placeholder. Unknown node kinds are not constant (the guard stays).
func (env *rsEnv) pureConstant(e ast.Expr) bool {
	if e == nil {
		return false
	}
	if v, ok := env.constMemo[e]; ok {
		return v
	}
	var res bool
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		res = true
	case *ast.Symbol:
		res = !strings.EqualFold(n.Name, env.variable)
		for _, b := range env.blocks {
			if strings.EqualFold(n.Name, b.zVar) {
				res = false
			}
		}
	case *ast.UnaryExpr:
		res = env.pureConstant(n.Expr)
	case *ast.BinaryExpr:
		res = env.pureConstant(n.Left) && env.pureConstant(n.Right)
	case *ast.CallExpr:
		res = n.Callee != nil && !strings.EqualFold(n.Callee.Name, rsRootSumPlaceholder)
		for _, a := range n.Args {
			res = res && env.pureConstant(a)
		}
	}
	if env.constMemo == nil {
		env.constMemo = map[ast.Expr]bool{}
	}
	env.constMemo[e] = res
	return res
}

// rsEval is forward-mode AD over the same node set evalComplexAST supports, plus the root-sum
// placeholder. ok=false is always a decline, never a mismatch.
func (env *rsEnv) rsEval(e ast.Expr) (rsDual, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := new(big.Float).SetRat(n.Value).Float64()
		return rsConst(complex(f, 0)), true
	case *ast.ComplexLiteral:
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return rsConst(complex(re, im)), true
	case *ast.Symbol:
		if v, ok := env.lookup(n.Name); ok {
			return v, true
		}
		switch strings.ToLower(n.Name) {
		case "pi":
			return rsConst(complex(math.Pi, 0)), true
		case "e":
			return rsConst(complex(math.E, 0)), true
		}
		return rsDual{}, false
	case *ast.UnaryExpr:
		a, ok := env.rsEval(n.Expr)
		if !ok {
			return rsDual{}, false
		}
		if n.Op == ast.UnaryMinus {
			return rsDual{-a.v, -a.d}, true
		}
		return a, true
	case *ast.BinaryExpr:
		l, ok1 := env.rsEval(n.Left)
		r, ok2 := env.rsEval(n.Right)
		if !ok1 || !ok2 {
			return rsDual{}, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return rsDual{l.v + r.v, l.d + r.d}, true
		case ast.BinarySub:
			return rsDual{l.v - r.v, l.d - r.d}, true
		case ast.BinaryMul:
			return rsDual{l.v * r.v, l.d*r.v + l.v*r.d}, true
		case ast.BinaryDiv:
			if cmplx.Abs(r.v) < rsMinLogArg && !rsTinyConstant(r) {
				return rsDual{}, false
			}
			return rsDual{l.v / r.v, (l.d*r.v - l.v*r.d) / (r.v * r.v)}, true
		case ast.BinaryPow:
			// A power branches unless its exponent is a constant integer.
			if r.d != 0 || imag(r.v) != 0 || real(r.v) != math.Trunc(real(r.v)) {
				env.noteCutArg(rsCutNegReal, l.v, n.Left)
			}
			return rsPow(l, r)
		}
		return rsDual{}, false
	case *ast.CallExpr:
		if deg, k, ok := omegaCallIndices(n); ok {
			return rsConst(omegaValue(deg, k)), true
		}
		if n.Callee == nil || len(n.Args) != 1 {
			return rsDual{}, false
		}
		if strings.EqualFold(n.Callee.Name, rsRootSumPlaceholder) {
			return env.evalBlock(n.Args[0])
		}
		a, ok := env.rsEval(n.Args[0])
		if !ok {
			return rsDual{}, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			env.noteCutArg(rsCutNegReal, a.v, n.Args[0])
			s := cmplx.Sqrt(rsCanon(a.v))
			if cmplx.Abs(s) < rsMinLogArg && !rsTinyConstant(a) {
				return rsDual{}, false
			}
			return rsDual{s, a.d / (2 * s)}, true
		case "log", "ln":
			env.noteCutArg(rsCutNegReal, a.v, n.Args[0])
			if cmplx.Abs(a.v) < rsMinLogArg && !rsTinyConstant(a) {
				return rsDual{}, false
			}
			return rsDual{cmplx.Log(rsCanon(a.v)), a.d / a.v}, true
		case "exp":
			ex := cmplx.Exp(a.v)
			return rsDual{ex, ex * a.d}, true
		case "sin":
			return rsDual{cmplx.Sin(a.v), cmplx.Cos(a.v) * a.d}, true
		case "cos":
			return rsDual{cmplx.Cos(a.v), -cmplx.Sin(a.v) * a.d}, true
		case "tan":
			c := cmplx.Cos(a.v)
			if cmplx.Abs(c) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplx.Tan(a.v), a.d / (c * c)}, true
		case "sec":
			// sec, csc and cot are MEROMORPHIC on C (poles at the zeros of cos / sin and no
			// branch point anywhere), so there is no cut to note: the principal-branch
			// discipline above concerns sqrt, log, powers and the inverse functions only. The
			// derivatives are algebraic in sin and cos exactly as in cdEval
			// (complex_ad_verifier.go): D(sec u) = sin u / cos^2 u * u', D(csc u) =
			// -cos u / sin^2 u * u', D(cot u) = -u' / sin^2 u. A pole is a decline (rsMinLogArg,
			// as for tan), never a mismatch. They are needed by the rendered answers of
			// integrands written with sec, whose radicands and tangent-half-angle reductions
			// would otherwise decline every sample (Ferratica-d523).
			c := cmplx.Cos(a.v)
			if cmplx.Abs(c) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{1 / c, cmplx.Sin(a.v) / (c * c) * a.d}, true
		case "csc":
			sn := cmplx.Sin(a.v)
			if cmplx.Abs(sn) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{1 / sn, -cmplx.Cos(a.v) / (sn * sn) * a.d}, true
		case "cot":
			sn := cmplx.Sin(a.v)
			if cmplx.Abs(sn) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplx.Cos(a.v) / sn, -a.d / (sn * sn)}, true
		case "atan", "arctan":
			env.noteCut(rsCutImagAxis, a.v)
			den := 1 + a.v*a.v
			if cmplx.Abs(den) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplxAtan(a.v), a.d / den}, true
		case "atanh", "arctanh":
			env.noteCut(rsCutOutsideRe, a.v)
			den := 1 - a.v*a.v
			if cmplx.Abs(den) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplxAtanh(a.v), a.d / den}, true
		case "asech", "arcsech":
			// arcsech z = arccosh(1/z) (NIST Handbook 4.37.7), with the radicals of the principal branch.
			if cmplx.Abs(a.v) < rsMinLogArg {
				return rsDual{}, false
			}
			w := cmplxReciprocalExact(a.v)
			// The cut of arccosh read at w = 1/z: z in (-inf, 0] and [1, inf). A sample on it is noted
			// and discarded like the cuts of the other inverse functions (Ferratica-1n986).
			env.noteCut(rsCutNegReal, w-1)
			r := cmplx.Sqrt(w-1) * cmplx.Sqrt(w+1)
			if cmplx.Abs(r) < rsMinLogArg {
				return rsDual{}, false
			}
			// Off the cut the value is math/cmplx's, with its derivative from the value, as cdEval does
			// (cmplxInverseFunction, Ferratica-bmhw9).
			v, d := cmplxInverseFunction("asech", a.v)
			return rsDual{v, d * a.d}, true
		case "acsch", "arccsch":
			// arccsch z = arcsinh(1/z) (NIST Handbook 4.37.8).
			if cmplx.Abs(a.v) < rsMinLogArg {
				return rsDual{}, false
			}
			w := cmplxReciprocalExact(a.v)
			// The cut of arcsinh read at w = 1/z: the segment [-i, i] of z.
			env.noteCut(rsCutImagAxis, w)
			r := cmplx.Sqrt(1 + w*w)
			if cmplx.Abs(r) < rsMinLogArg {
				return rsDual{}, false
			}
			v, d := cmplxInverseFunction("acsch", a.v)
			return rsDual{v, d * a.d}, true
		case "acoth", "arccoth":
			// arccoth z = arctanh(1/z) (NIST Handbook 4.37.9): the cut is [-1, 1].
			env.noteCut(rsCutOutsideRe, 1/a.v)
			den := 1 - a.v*a.v
			if cmplx.Abs(den) < rsMinLogArg || cmplx.Abs(a.v) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplxAtanh(1 / a.v), a.d / den}, true
		case "asin", "arcsin":
			env.noteCut(rsCutOutsideRe, a.v)
			den := cmplx.Sqrt(1 - a.v*a.v)
			if cmplx.Abs(den) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplx.Asin(a.v), a.d / den}, true
		case "sinh", "cosh", "tanh", "coth", "sech", "csch":
			// Hyperbolic functions are meromorphic on C (no branch point, so no cut to note), from the
			// definitions NIST Handbook 4.28.1-4.28.7; every root-sum answer of a sinh/cosh integrand
			// declined each sample without them (Ferratica-egnyy). A pole is a decline.
			sh, ch := cmplx.Sinh(a.v), cmplx.Cosh(a.v)
			switch strings.ToLower(n.Callee.Name) {
			case "sinh":
				return rsDual{sh, ch * a.d}, true
			case "cosh":
				return rsDual{ch, sh * a.d}, true
			case "tanh":
				if cmplx.Abs(ch) < rsMinLogArg {
					return rsDual{}, false
				}
				return rsDual{sh / ch, a.d / (ch * ch)}, true
			case "coth":
				if cmplx.Abs(sh) < rsMinLogArg {
					return rsDual{}, false
				}
				return rsDual{ch / sh, -a.d / (sh * sh)}, true
			case "sech":
				if cmplx.Abs(ch) < rsMinLogArg {
					return rsDual{}, false
				}
				return rsDual{1 / ch, -sh / (ch * ch) * a.d}, true
			default:
				if cmplx.Abs(sh) < rsMinLogArg {
					return rsDual{}, false
				}
				return rsDual{1 / sh, -ch / (sh * sh) * a.d}, true
			}
		case "acos", "arccos":
			// Principal arccos = pi/2 - arcsin, the same cut (NIST Handbook 4.23.1-4.23.2, 4.24.8): its
			// root-sum answers (a+b*arccos(c*x))/x^2 declined every sample without it
			// (Ferratica-egnyy).
			env.noteCut(rsCutOutsideRe, a.v)
			den := cmplx.Sqrt(1 - a.v*a.v)
			if cmplx.Abs(den) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplx.Acos(a.v), -a.d / den}, true
		case "asinh", "arcsinh":
			// Principal asinh z = log(z + sqrt(1+z^2)), cut on the imaginary axis beyond +-i like arctan.
			env.noteCut(rsCutImagAxis, a.v)
			den := cmplx.Sqrt(1 + a.v*a.v)
			if cmplx.Abs(den) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplx.Asinh(a.v), a.d / den}, true
		case "acosh", "arccosh":
			// Principal acosh z = log(z + sqrt(z+1)*sqrt(z-1)), cut on (-inf, 1]: the negative real axis
			// of z-1. Its derivative is 1/(sqrt(z-1)*sqrt(z+1)) with both roots principal.
			env.noteCut(rsCutNegReal, a.v-1)
			den := cmplx.Sqrt(a.v-1) * cmplx.Sqrt(a.v+1)
			if cmplx.Abs(den) < rsMinLogArg {
				return rsDual{}, false
			}
			return rsDual{cmplx.Acosh(a.v), a.d / den}, true
		case "acot", "arccot", "asec", "arcsec", "acsc", "arccsc":
			// arccot z = arctan(1/z), arcsec z = arccos(1/z), arccsc z = arcsin(1/z) (NIST Handbook
			// 4.23.7-4.23.9): the cut of the base function, read at 1/z.
			if cmplx.Abs(a.v) < rsMinLogArg {
				return rsDual{}, false
			}
			w := 1 / a.v
			dw := -a.d / (a.v * a.v)
			switch strings.ToLower(n.Callee.Name) {
			case "acot", "arccot":
				env.noteCut(rsCutImagAxis, w)
				den := 1 + w*w
				if cmplx.Abs(den) < rsMinLogArg {
					return rsDual{}, false
				}
				return rsDual{cmplxAtan(w), dw / den}, true
			case "asec", "arcsec":
				env.noteCut(rsCutOutsideRe, w)
				den := cmplx.Sqrt(1 - w*w)
				if cmplx.Abs(den) < rsMinLogArg {
					return rsDual{}, false
				}
				return rsDual{cmplx.Acos(w), -dw / den}, true
			default:
				env.noteCut(rsCutOutsideRe, w)
				den := cmplx.Sqrt(1 - w*w)
				if cmplx.Abs(den) < rsMinLogArg {
					return rsDual{}, false
				}
				return rsDual{cmplx.Asin(w), dw / den}, true
			}
		}
		return rsDual{}, false
	}
	return rsDual{}, false
}

// rsTinyConstant reports a nonzero argument with derivative exactly 0: an x-free constant. The
// rsMinLogArg guard exists because D(u)/u and D(u)/(2 sqrt(u)) blow up near a zero of u(x), and for a
// constant those terms are identically 0, while the exact core does emit tiny exact constants, such as
// sqrt(-1507.../5887...) of size 1e-14 in the log part of 1/((3-2*x)^(21/2)*(1+x+2*x^2)^10). A constant
// that vanishes only by cancellation is evaluated as its rounding noise, and any disagreement that
// causes must survive the 256-bit re-evaluation before it is a Mismatch (cf. cdTinyConstantsKey).
func rsTinyConstant(a rsDual) bool { return a.d == 0 && a.v != 0 }

func rsPow(l, r rsDual) (rsDual, bool) {
	l.v = rsCanon(l.v)
	// Constant exponent is the common case and is numerically better behaved.
	if r.d == 0 {
		if cmplx.Abs(l.v) < rsMinLogArg && !rsTinyConstant(l) {
			// 0^k is fine for k >= 1 only when the derivative term stays finite; decline instead
			// of manufacturing an infinity.
			if real(r.v) >= 1 && imag(r.v) == 0 {
				return rsDual{cmplx.Pow(l.v, r.v), 0}, true
			}
			return rsDual{}, false
		}
		if n, ok := rsSmallIntExponent(r.v); ok {
			return rsDual{rsIntPow(l.v, n), r.v * rsIntPow(l.v, n-1) * l.d}, true
		}
		p := cmplx.Pow(l.v, r.v)
		return rsDual{p, r.v * cmplx.Pow(l.v, r.v-1) * l.d}, true
	}
	if cmplx.Abs(l.v) < rsMinLogArg {
		return rsDual{}, false
	}
	p := cmplx.Pow(l.v, r.v)
	return rsDual{p, p * (r.d*cmplx.Log(l.v) + r.v*l.d/l.v)}, true
}

// rsMaxExactIntExponent bounds the integer exponents rsPow takes by repeated multiplication.
// Beyond it the multiplication chain has no accuracy advantage over the polar form
// (Ferratica-gzj2e).
const rsMaxExactIntExponent = 64

// rsSmallIntExponent reports whether the constant exponent v is a real integer of magnitude at most
// rsMaxExactIntExponent, and returns it.
func rsSmallIntExponent(v complex128) (int, bool) {
	re := real(v)
	if imag(v) != 0 || re != math.Trunc(re) || math.Abs(re) > rsMaxExactIntExponent {
		return 0, false
	}
	return int(re), true
}

// rsIntPow is v^n for an integer n by binary powering (v != 0 when n < 0; rsPow has excluded a
// near-zero base). An integer power does not branch, and cmplx.Pow computes it through the polar
// form exp(n*log v), which returns a real power of a NEGATIVE REAL with an imaginary part of
// rounding size: (-1.1)^2 = 1.21 + 2.96e-16i. That noise is harmless to the value, but it turns a
// pure constant such as c/e^2 (c < 0, e < 0) from an exact negative real, which noteCutArg places
// on the closed top of the cut, into a number "merely near" the cut, and the cut guard then
// discards every sample of the binding. A pushed-forward answer carries such constants whenever a
// substitution x = (u - d)/e was folded into a parameter radical (parameter affine descent), so no
// binding with e < 0 was ever usable and rsSignCoverage declined a correct answer. Multiplication
// keeps a zero imaginary part exactly zero.
func rsIntPow(v complex128, n int) complex128 {
	if n < 0 {
		return 1 / rsIntPow(v, -n)
	}
	result := complex(1, 0)
	for base := v; n > 0; n >>= 1 {
		if n&1 == 1 {
			result *= base
		}
		base *= base
	}
	return result
}

const rsRootSumPlaceholder = "rsblk"

// evalBlock expands one root-sum block: it sums c(z)*log(v(x,z)) over the block's roots, which
// were recovered once for the current parameter binding (rsRecoverRoots). Each root is a CONSTANT
// with respect to x, so it enters with a zero derivative part.
func (env *rsEnv) evalBlock(idxExpr ast.Expr) (rsDual, bool) {
	lit, ok := idxExpr.(*ast.NumberLiteral)
	if !ok {
		return rsDual{}, false
	}
	f, _ := new(big.Float).SetRat(lit.Value).Float64()
	idx := int(f)
	if idx < 0 || idx >= len(env.blocks) || idx >= len(env.roots) {
		return rsDual{}, false
	}
	blk := env.blocks[idx]

	// INVARIANT 1. d/dx of Sigma_{P(z)=0} c(z)log(v(x,z)) is computed here holding z fixed. That is
	// valid only when the roots lie in the constant field, i.e. when P does not involve the
	// integration variable. If it does, the roots are functions of x, dz/dx is not zero, and this
	// formula is simply the wrong derivative -- so decline rather than assume. (rsRecoverRoots
	// enforces the same, and is what produced env.roots; this is the evaluator's own guard.)
	if env.variable != "" && exprMentionsSymbol(blk.rootPoly, env.variable) {
		return rsDual{}, false
	}
	// INVARIANT 2. The sum must run over the FULL root multiset. rsRecoverRoots returns exactly
	// deg(P) validated, separated roots or nothing; an empty set is never summed.
	roots := env.roots[idx]
	if len(roots) == 0 {
		return rsDual{}, false
	}

	saved, had := env.syms[blk.zVar]
	defer func() {
		if had {
			env.syms[blk.zVar] = saved
		} else {
			delete(env.syms, blk.zVar)
		}
	}()

	// INVARIANT 4 (satisfied by construction, not by assumption). c(z) may legitimately involve the
	// integration variable; the product rule below carries c's own derivative, so no restriction on
	// c is required. z itself enters with a zero derivative part, which is exactly INVARIANT 1.
	total := rsConst(0)
	for _, z := range roots {
		env.syms[blk.zVar] = rsConst(z)
		c, ok1 := env.rsEval(blk.coeff)
		v, ok2 := env.rsEval(blk.arg)
		if !ok1 || !ok2 {
			return rsDual{}, false
		}
		if cmplx.Abs(v.v) < rsMinLogArg {
			return rsDual{}, false
		}
		env.noteCutArg(rsCutNegReal, v.v, blk.arg)
		lg := rsDual{cmplx.Log(rsCanon(v.v)), v.d / v.v}
		term := rsDual{c.v * lg.v, c.d*lg.v + c.v*lg.d}
		if m := cmplx.Abs(term.d); m > env.maxTermMag {
			env.maxTermMag = m
		}
		total = rsDual{total.v + term.v, total.d + term.d}
	}
	return total, rsFinite(total)
}

// exprMentionsSymbol reports whether e references the named symbol.
func exprMentionsSymbol(e ast.Expr, name string) bool {
	syms := map[string]bool{}
	collectFreeSymbols(e, syms)
	for s := range syms {
		if strings.EqualFold(s, name) {
			return true
		}
	}
	return false
}

// rsBuildEnvExpr rewrites the rendered answer's root-sum blocks into placeholder calls the
// ordinary parser accepts, reusing the existing production extractor.
func rsBuildEnvExpr(result string) (ast.Expr, []numericRootSumBlock, error) {
	tmpl, blocks, err := extractNumericRootSums(result)
	if err != nil {
		return nil, nil, err
	}
	if len(blocks) == 0 {
		return nil, nil, fmt.Errorf("no root-sum blocks present")
	}
	args := make([]interface{}, len(blocks))
	for i := range blocks {
		args[i] = fmt.Sprintf("%s(%d)", rsRootSumPlaceholder, i)
	}
	src := fmt.Sprintf(tmpl, args...)
	expr, errs := parser.Parse(src)
	if len(errs) > 0 || expr == nil {
		return nil, nil, fmt.Errorf("rewritten root-sum answer did not parse: %v", errs)
	}
	return expr, blocks, nil
}

// --- samples ----------------------------------------------------------------------------------------

// rsVerifySamples are the points x at which verifyRenderedRootSumNumeric compares D(answer) with the
// integrand: radicalTransportSamples (a strip of Im = +-0.1 over both signs of Re x, and four far
// points) plus a SWEEP OF RAYS, every 15 degrees (offset 7.5, so no ray is the real or imaginary
// axis or a diagonal) at three radii, each radius staggered by 1.3 degrees.
//
// WHY THE SWEEP. The strip lies within about 16 degrees of the real axis and the four far points
// sit at 70, 82, -101 and -112 degrees, which is enough for the low-degree merges of the corpus
// but not in general: the unwinding number K of sqrt(A)*sqrt(B) vs sqrt(A*B) is nonzero on sectors
// whose boundaries are the rays where arg A, arg B or arg(A*B) crosses pi, and for a merged
// radicand of total degree n those sectors are only 180/(n/2) degrees wide. For
// sqrt(x^8 - 1) vs sqrt(x^4 - 1)*sqrt(x^4 + 1) the disagreement sectors are (22.5, 67.5) degrees and
// their rotations by 90, and none of the strip or far points lies in them, so the old sample set
// returned Match for an answer that differs from the integrand by a sign there.
//
// WHAT IS GUARANTEED. A disagreement is found when a sample lies in it (rsClassifySample is exact
// about the sample, to 256 bits). Every sector at least 15 degrees wide at the sampled radii holds
// a ray of the sweep, which covers radicand tuples up to total degree 12; narrower sectors, or ones
// that exist only at other radii, can still be missed. A finite sample set is not a decision
// procedure for "K = 0 on all of C" (Corless-Jeffrey 1996, §7 calls automatic geometric reasoning
// about K an open grand challenge), so a Match is evidence, never a proof, as everywhere in this
// file.
var rsVerifySamples = rsBuildVerifySamples()

func rsBuildVerifySamples() []complex128 {
	out := append([]complex128(nil), radicalTransportSamples...)
	const rays = 24
	for ri, radius := range []float64{0.65, 1.9, 4.6} {
		for k := 0; k < rays; k++ {
			theta := (7.5 + 15*float64(k) + 1.3*float64(ri)) * math.Pi / 180
			out = append(out, complex(radius*math.Cos(theta), radius*math.Sin(theta)))
		}
	}
	return out
}

// --- parameter bindings ------------------------------------------------------------------------

// rsVerifyParamSets are the five parameter bindings the verdict is taken over, one row per binding,
// one column per parameter INDEX (in sorted order). Within a row every value is distinct, so no two
// parameters are ever forced equal (the old ps[i%3] cycled three values, which made a=d, b=e, c=f),
// and none is +-1. The rows cover both signs for every index: a parametric family can be well
// behaved for a > 0 and degenerate for a < 0, and testing only positive bindings would not notice.
// All values are real: a parameter is a real number, exactly as in the integration problem.
var rsVerifyParamSets = [5][]float64{
	{0.3, 0.7, 1.3, 0.9, 1.7, 0.45, 2.1, 1.15},
	{-0.55, -1.4, -0.8, -1.9, -0.35, -2.3, -1.1, -0.65},
	{1.9, -0.45, 2.6, -1.25, 0.85, -2.2, 1.45, -0.75},
	{-2.1, 1.15, -0.35, 1.75, -0.95, 0.6, -1.6, 2.4},
	{2.5, 3.1, 0.55, 1.35, 2.05, 0.95, 3.6, 1.65},
}

// rsVerifyParamValueAt is the value of parameter index i in binding row set. Beyond the tabulated
// columns it is a deterministic generator of strictly increasing magnitude, so values stay distinct
// within a row, with the sign pattern of the row (+, -, alternating from +, alternating from -, +).
func rsVerifyParamValueAt(set, i int) float64 {
	row := rsVerifyParamSets[set]
	if i < len(row) {
		return row[i]
	}
	k := i - len(row)
	mag := 1.3 + 0.61*float64(k+1) + 0.07*float64(set)
	switch set {
	case 1:
		return -mag
	case 2:
		if k%2 == 1 {
			return -mag
		}
	case 3:
		if k%2 == 0 {
			return -mag
		}
	}
	return mag
}

// rsVerifyBindings returns the parameter bindings for params (already sorted): one empty binding
// when there are no parameters (so a parameter-free answer is not counted five times), otherwise
// five bindings with a distinct real value per parameter.
func rsVerifyBindings(params []string) []map[string]complex128 {
	if len(params) == 0 {
		return []map[string]complex128{nil}
	}
	out := make([]map[string]complex128, len(rsVerifyParamSets))
	for s := range rsVerifyParamSets {
		m := make(map[string]complex128, len(params))
		for i, p := range params {
			m[p] = complex(rsVerifyParamValueAt(s, i), 0)
		}
		out[s] = m
	}
	return out
}

// rsVerifyParams are the free symbols of the integrand other than the integration variable and the
// constants pi, e and i, SORTED and with their exact case. (A parameter named E or Pi is a
// constant, as everywhere else in this package.)
func rsVerifyParams(integrand ast.Expr, variable string) []string {
	syms := map[string]bool{}
	collectFreeSymbols(integrand, syms)
	params := make([]string, 0, len(syms))
	for name := range syms {
		if name == variable {
			continue
		}
		switch strings.ToLower(name) {
		case "pi", "e", "i":
			continue
		}
		params = append(params, name)
	}
	sort.Strings(params)
	return params
}

// --- per-sample classification ------------------------------------------------------------------

// rsSampleState is the outcome of comparing D(answer) with the integrand at one (binding, x).
type rsSampleState int

const (
	// rsSampleUnusable: no evidence either way (an evaluation failed, the sample is near a pole or
	// a principal cut, the sum cancelled to noise, or the roots could not be recovered).
	rsSampleUnusable rsSampleState = iota
	// rsSampleMatch: D(answer) equals the integrand to rsMatchTol.
	rsSampleMatch
	// rsSampleMismatch: D(answer) differs from the integrand by more than rsMismatchTol at 256 bits.
	rsSampleMismatch
	// rsSampleAmbiguous: float64 disagrees and 256 bits could neither agree nor refute.
	rsSampleAmbiguous
)

// rsClassifySample compares D(answer) with the integrand at one parameter binding and one x.
// roots are the block roots recovered for this binding. rel is the relative error that decided the
// state (256-bit when the sample was re-evaluated, float64 otherwise; 0 for an unusable sample).
//
// THE ORDER OF THE TESTS IS THE POINT.
//
//  1. Evaluation failure, a near-singular integrand, a non-finite result: unusable.
//  2. Cut guard: unusable (a sheet disagreement is not an antiderivative disagreement).
//  3. float64 AGREEMENT (rel <= rsMatchTol) is Match, unless the sum is noise-dominated: the
//     largest term that built the derivative exceeds rsMaxCancellation times the integrand, so
//     float64 cannot resolve a relative 1e-6 at this sample and the agreement is no evidence.
//  4. Every float64 DISAGREEMENT goes to the 256-bit arbiter, with no exception. In particular the
//     cancellation test of step 3 is measured against |integrand|, the quantity the comparison is
//     relative to, and applies only to agreements. (It used to be measured against |D(answer)| and
//     to run before the arbiter, so a WRONG answer whose derivative nearly vanished on a
//     component -- D(answer) ~ 1e-17 against an integrand of 1 -- looked like cancellation noise,
//     was discarded instead of refuted, and the remaining samples on the correct component
//     returned Match.) Float64 noise cannot confirm a disagreement, but the arbiter can.
//  5. The arbiter's verdict is Match (rb <= rsMatchTol), Mismatch (rb > rsMismatchTol and not
//     explained by the lifted transcendental values, rsBigLiftSensitivity) or Ambiguous.
func rsClassifySample(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128) (state rsSampleState, rel float64) {
	r64 := make([][]complex128, len(roots))
	for i := range roots {
		r64[i] = roots[i].r64
	}
	iEnv := newRsEnv(nil, nil, variable)
	aEnv := newRsEnv(blocks, r64, variable)
	for k, v := range binding {
		iEnv.syms[k] = rsConst(v)
		aEnv.syms[k] = rsConst(v)
	}
	iEnv.syms[variable] = rsDual{x, 1}
	aEnv.syms[variable] = rsDual{x, 1}

	want, ok := iEnv.rsEval(iExpr)
	if !ok || !rsFinite(want) {
		return rsSampleUnusable, 0
	}
	got, ok := aEnv.rsEval(aExpr)
	if !ok || !rsFinite(got) {
		return rsSampleUnusable, 0
	}
	den := cmplx.Abs(want.v)
	if den < rsMinLogArg || den > 1/rsMinLogArg {
		return rsSampleUnusable, 0 // uninformative or near-singular sample
	}
	// Cut guard: a sample near a principal cut of any branch-sensitive function, in either
	// evaluation, is a statement about a sign of zero, not about the antiderivative.
	if aEnv.minCut < rsCutTol || iEnv.minCut < rsCutTol {
		return rsSampleUnusable, 0
	}
	r := cmplx.Abs(got.d-want.v) / den
	if math.IsNaN(r) || math.IsInf(r, 0) {
		return rsSampleUnusable, 0
	}
	if r <= rsMatchTol {
		// Cancellation guard, for AGREEMENTS only: float64 rounding in the sum of root terms is of
		// size ~1e-16 * maxTermMag, so against |integrand| it is below rsMatchTol only while
		// maxTermMag/|integrand| is below rsMaxCancellation (1e7 leaves seven digits against the
		// 1e-6 tolerance). Beyond that an agreement to 1e-6 is a coincidence of noise.
		if aEnv.maxTermMag > 0 && aEnv.maxTermMag/den > rsMaxCancellation {
			return rsSampleUnusable, 0
		}
		return rsSampleMatch, r
	}

	// float64 disagrees. That is evidence of nothing until the same sample survives a 256-bit
	// re-evaluation: the disagreement may be float64 conditioning of the root sum.
	rb, ok := rsBigRel(aExpr, iExpr, blocks, roots, binding, variable, x)
	switch {
	case !ok:
		return rsSampleAmbiguous, r
	case rb <= rsMatchTol:
		return rsSampleMatch, rb
	case rb > rsMismatchTol:
		// 256 bits confirm the disagreement, but 256-bit arithmetic still LIFTS the values of the
		// transcendental functions from complex128 (rootsum_highprec_eval.go). If a perturbation
		// of those values at the level of their possible error moves D(answer) as much as the
		// disagreement, the disagreement is the lifting error times a huge coefficient, not a
		// disagreement of the antiderivative: ambiguous.
		if sens, okS := rsBigLiftSensitivity(aExpr, iExpr, blocks, roots, binding, variable, x); !okS ||
			rb <= sens*rsLiftErrBound/rsLiftJitter {
			return rsSampleAmbiguous, rb
		}
		return rsSampleMismatch, rb
	}
	return rsSampleAmbiguous, rb
}

// rsBigDiff evaluates D(answer) - integrand and |integrand| at one sample in 256-bit arithmetic,
// with every lifted transcendental value scaled by 1 + jitter*w_k (jitter = 0: the plain value;
// pattern selects the weight sequence). ok=false when either evaluation fails (an unsupported
// node, a zero denominator, a value that does not fit float64), which the caller reads as
// ambiguous, never as a mismatch.
func rsBigDiff(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128, jitter float64, pattern int) (diff rsBigComplex, den *big.Float, ok bool) {
	return rsBigDiffExt(aExpr, iExpr, blocks, roots, binding, variable, x, jitter, pattern, false)
}

// rsBigDiffExt is rsBigDiff with the evaluator's extended function set switched on or off
// (rsBigEnv.extended). Every pre-existing caller goes through rsBigDiff, i.e. extended=false.
func rsBigDiffExt(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128, jitter float64, pattern int, extended bool) (diff rsBigComplex, den *big.Float, ok bool) {
	return rsBigDiffExtKernels(aExpr, iExpr, blocks, roots, binding, variable, x, jitter, pattern, extended, false)
}

// rsBigDiffExtKernels is rsBigDiffExt with the exact Hypergeometric2F1 kernel (special_function_hyp2f1_big.go)
// optionally admitted. The complex-AD certificate turns it on only to RESOLVE a float64 residual it
// cannot decide (verifyComplexADAtHighPrecision replaces a verdict only by a 256-bit pass), so it can
// confirm an answer the float64 sweep leaves inconclusive through cancellation, and never refutes one.
func rsBigDiffExtKernels(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128, jitter float64, pattern int, extended, hyp2f1 bool) (diff rsBigComplex, den *big.Float, ok bool) {
	return rsBigDiffExtKernelsMemo(aExpr, iExpr, blocks, roots, binding, variable, x, jitter, pattern, extended, hyp2f1, nil)
}

// rsBigDiffExtKernelsMemo is rsBigDiffExtKernels with the Appell F1 kernel values shared through memo (nil
// for none) between the integrand and the answer, and between the calls that pass the same memo.
func rsBigDiffExtKernelsMemo(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128, jitter float64, pattern int, extended, hyp2f1 bool,
	memo bigAppellMemo) (diff rsBigComplex, den *big.Float, ok bool) {
	return rsBigDiffExtKernelsMemoMode(aExpr, iExpr, blocks, roots, binding, variable, x, jitter, pattern, extended, hyp2f1, memo, false)
}

// rsBigDiffExtKernelsMemoMode is rsBigDiffExtKernelsMemo with the evaluator's real-axis mode (rsBigEnv.realAxis)
// switched on or off; realAxis is for a real x with the bindings of the real-axis gate, as cdRealAxisKey is.
func rsBigDiffExtKernelsMemoMode(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128, jitter float64, pattern int, extended, hyp2f1 bool,
	memo bigAppellMemo, realAxis bool) (diff rsBigComplex, den *big.Float, ok bool) {
	return rsBigDiffWith(aExpr, iExpr, blocks, roots, binding, variable, x, func(env *rsBigEnv) {
		env.jitter, env.jitterPattern = jitter, pattern
		env.extended = extended
		env.hyp2f1 = hyp2f1
		env.appellMemo = memo
		env.realAxis = realAxis
	})
}

// rsBigDiffRounding is rsBigDiffExt with the extended function set in a rounding pass of size 2^jitterExp
// (rsRoundErrBoundExp), without the lift jitter.
func rsBigDiffRounding(aExpr, iExpr ast.Expr, binding map[string]complex128, variable string, x complex128, jitterExp int) (diff rsBigComplex, den *big.Float, ok bool) {
	return rsBigDiffWith(aExpr, iExpr, nil, nil, binding, variable, x, func(env *rsBigEnv) {
		env.extended = true
		env.roundJitterExp = jitterExp
	})
}

// rsBigDiffWith evaluates D(answer) - integrand and |integrand| at x, each side in its own environment
// prepared by configure.
func rsBigDiffWith(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128, configure func(env *rsBigEnv)) (diff rsBigComplex, den *big.Float, ok bool) {
	xb, ok := rsBigFromComplex(x)
	if !ok {
		return rsBigComplex{}, nil, false
	}
	iEnv, ok := newRsBigEnv(binding)
	if !ok {
		return rsBigComplex{}, nil, false
	}
	aEnv, _ := newRsBigEnv(binding)
	aEnv.blocks = blocks
	aEnv.roots = make([][]rsBigComplex, len(roots))
	for i := range roots {
		aEnv.roots[i] = roots[i].r256
	}
	configure(iEnv)
	configure(aEnv)
	iEnv.syms[variable] = rsBigDual{xb, rsBigOne()}
	aEnv.syms[variable] = rsBigDual{xb, rsBigOne()}

	want, ok := iEnv.evalTop(iExpr)
	if !ok {
		return rsBigComplex{}, nil, false
	}
	got, ok := aEnv.evalTop(aExpr)
	if !ok {
		return rsBigComplex{}, nil, false
	}
	den = rsBigAbs(want.v)
	if den.Sign() == 0 {
		return rsBigComplex{}, nil, false
	}
	return rsBigSub(got.d, want.v), den, true
}

// rsBigRel returns |D(answer) - integrand| / |integrand| at one sample in 256-bit arithmetic.
// ok=false when either evaluation fails, which the caller reads as ambiguous, never as a mismatch.
func rsBigRel(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128) (float64, bool) {
	diff, den, ok := rsBigDiff(aExpr, iExpr, blocks, roots, binding, variable, x, 0, 0)
	if !ok {
		return 0, false
	}
	rel, _ := rsBFloat().Quo(rsBigAbs(diff), den).Float64()
	if math.IsNaN(rel) {
		return 0, false
	}
	return rel, true
}

// rsBigLiftSensitivity is how far the 256-bit relative disagreement at one sample moves when every
// lifted transcendental value is perturbed by a relative rsLiftJitter (the larger response of two
// weight patterns): |diff(jitter) - diff(0)| / |integrand|. It is 0 for an answer whose
// derivative does not depend on a lifted value (a root sum with constant coefficients, whose
// logarithms enter only through v'/v), and large exactly when the sample's value is decided by the
// rounding of a lifted value (sin^2 + cos^2 - 1 times a huge coefficient). ok=false when a
// perturbed evaluation fails.
func rsBigLiftSensitivity(aExpr, iExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots,
	binding map[string]complex128, variable string, x complex128) (float64, bool) {
	base, den, ok := rsBigDiff(aExpr, iExpr, blocks, roots, binding, variable, x, 0, 0)
	if !ok {
		return 0, false
	}
	worst := 0.0
	for pattern := 0; pattern < 2; pattern++ {
		pert, _, ok := rsBigDiff(aExpr, iExpr, blocks, roots, binding, variable, x, rsLiftJitter, pattern)
		if !ok {
			return 0, false
		}
		move, _ := rsBFloat().Quo(rsBigAbs(rsBigSub(pert, base)), den).Float64()
		if math.IsNaN(move) {
			return 0, false
		}
		worst = math.Max(worst, move)
	}
	return worst, true
}

// --- reusable agreement core ----------------------------------------------------------------------

// rsBindingAgreement is the outcome of comparing D(answer) with the integrand over one binding.
type rsBindingAgreement struct {
	// agree counts the samples where D(answer) equals the integrand (to rsMatchTol).
	agree int
	// usable counts the samples that decided something: agree plus confirmed mismatches.
	usable int
	// ambiguous counts float64 disagreements that 256-bit re-evaluation could neither confirm nor
	// dismiss.
	ambiguous int
	// mismatch reports a disagreement confirmed at 256 bits (rel > rsMismatchTol).
	mismatch bool
}

// rsRenderedAgreement is the reusable core of verifyRenderedRootSumNumeric: it parses the rendered
// root-sum answer and the integrand, and for every parameter binding recovers the roots of each
// block ONCE (256-bit, validated against the printed polynomial) and classifies D(answer) against
// the integrand at every sample (rsClassifySample).
//
// Contract.
//   - bindings: parameter name -> value, names in their exact case. nil or empty means no
//     parameters; a nil entry is a binding with none. Every symbol of the answer and the integrand
//     other than the variable, the block variables and the constants pi and e must be bound by
//     some binding, else err.
//   - samples: values of the variable (complex). Callers pass distinct samples and distinct
//     bindings; counts are per (binding, sample) pair and are not deduplicated.
//   - The result has one entry per binding. A binding whose roots cannot be recovered, or all of
//     whose samples are unusable, has agree = usable = 0 (it is skipped, not refuted).
//   - Evaluation STOPS at the first confirmed mismatch: that entry has mismatch = true (its other
//     counts are lower bounds) and every later binding is left zero. A mismatch is decisive for
//     every caller, and stopping there is what keeps a wrong answer cheap.
//   - err != nil means the question cannot be posed (not a root-sum answer, unparseable, a block
//     variable that collides with the variable, a parameter or a symbol of the integrand, or an
//     unbound symbol). It is a decline.
//   - A defining polynomial that involves the variable is evaluated per sample, with its roots
//     recovered at the sample, and only where they are proved stationary there
//     (rootsum_stationary_roots.go); every other sample of such an answer is unusable.
//
// Nothing here upgrades anything: agree > 0 is numerical evidence, and the verdict policy lives in
// the caller.
func rsRenderedAgreement(integrand, answer, variable string, bindings []map[string]complex128,
	samples []complex128) ([]rsBindingAgreement, error) {
	if !answerHasRootSum(answer) {
		return nil, fmt.Errorf("not a root-sum answer")
	}
	answerExpr, blocks, err := rsBuildEnvExpr(answer)
	if err != nil {
		return nil, err
	}
	integrandExpr, errs := parser.Parse(integrand)
	if len(errs) > 0 || integrandExpr == nil {
		return nil, fmt.Errorf("integrand did not parse: %v", errs)
	}
	return rsAgreementOn(integrandExpr, answerExpr, blocks, variable, bindings, samples)
}

// rsAgreementOn is rsRenderedAgreement on parsed input.
func rsAgreementOn(integrandExpr, answerExpr ast.Expr, blocks []numericRootSumBlock, variable string,
	bindings []map[string]complex128, samples []complex128) (out []rsBindingAgreement, err error) {
	// A panic anywhere in evaluation (a malformed AST node, a big.Float NaN) is a decline: this
	// verifier is evidence for acceptance only, and "could not evaluate" must never escape as a
	// crash of the caller (the RUBI comparison runs it before its own recover is installed).
	defer func() {
		if r := recover(); r != nil {
			out, err = nil, fmt.Errorf("root-sum evaluation panicked: %v", r)
		}
	}()
	integrandExpr, answerExpr, blocks = rsPrincipalCubeRootsOf(integrandExpr, answerExpr, blocks)
	// A defining polynomial that mentions the variable is admitted only through a LOCALLY CONSTANT
	// coefficient, which is decided per sample: the roots are recovered at the sample and must be
	// stationary there (rootsum_stationary_roots.go, Ferratica-ewku2). A polynomial whose roots
	// move with the variable makes every sample unusable, so the verdict is the Decline it always was.
	moving := rsBlocksMentionVariable(blocks, variable)
	symbolBlocks := blocks
	if moving {
		symbolBlocks = rsFrozenPolynomialsForSymbolCheck(blocks, variable)
	}
	if err := rsCheckSymbols(integrandExpr, answerExpr, symbolBlocks, variable, bindings); err != nil {
		return nil, err
	}
	out = make([]rsBindingAgreement, len(bindings))
	for bi, binding := range bindings {
		var bindingRoots []rsBlockRoots
		if moving {
			// The blocks that do not mention the variable keep their once-per-binding roots.
			bindingRoots = make([]rsBlockRoots, len(blocks))
			staticOK := true
			for i, b := range blocks {
				if exprMentionsSymbol(b.rootPoly, variable) {
					continue
				}
				r64, r256, ok := rsRecoverRoots(b, binding, variable)
				if !ok {
					staticOK = false
					break
				}
				bindingRoots[i] = rsBlockRoots{r64: r64, r256: r256}
			}
			if !staticOK {
				continue
			}
		} else {
			var ok bool
			if bindingRoots, ok = rsRecoverBindingRoots(blocks, binding, variable); !ok {
				continue
			}
		}
		for _, x := range samples {
			blocks, roots := blocks, bindingRoots
			if moving {
				var ok bool
				if blocks, roots, ok = rsFreezeBlocksAt(blocks, bindingRoots, binding, variable, x); !ok {
					continue // unusable sample: roots not recoverable or not stationary at x
				}
			}
			state, _ := rsClassifySample(answerExpr, integrandExpr, blocks, roots, binding, variable, x)
			switch state {
			case rsSampleMatch:
				out[bi].agree++
				out[bi].usable++
			case rsSampleMismatch:
				out[bi].usable++
				out[bi].mismatch = true
				return out, nil
			case rsSampleAmbiguous:
				out[bi].ambiguous++
			}
		}
	}
	return out, nil
}

// rsPrincipalCubeRootsOf gives cbrt the reading the rest of the acceptance gate gives it
// (preExactIndependentRefutationLimits in preexact_acceptance.go, cdEval, and the extended 256-bit
// evaluator), on the integrand, the answer and every part of every block:
//
//   - every cbrt(u), constant or not, is the PRINCIPAL root, written as the power u^(1/3). Until
//     Ferratica-2je1n a negative real constant was read as its REAL cube root here, which
//     certified Cardano answers that are wrong as printed; the emitters now print -cbrt(-c) for it.
//
// WHY A REWRITE AND NOT A NEW FUNCTION. rsEval and the 256-bit evaluator had no cbrt at all, so a
// root-sum answer that prints a cubic generator y^3 = M(x) as cbrt(M) -- which is how the algebraic
// core prints every one of them -- failed its first evaluation and the verdict was Decline for the
// whole family: the independent refuter could never refute such an answer and RubiResultEquivalent
// could never confirm one (Ferratica-0w004; eleven correct answers of
// (a+b*x)^(p/3)/(x^k*(c+d*x)) were Decline as printed and Match once the cube root was spelled as a
// power). A constant rational power is something both evaluators already do EXACTLY, with the
// negative-real cut guard (rsEval's BinaryPow case, rsBigEnv.evalPow), so the power spelling adds
// no new numerics and no lifted value. The blocks are copied: the caller's ASTs and source texts
// are untouched.
func rsPrincipalCubeRootsOf(integrandExpr, answerExpr ast.Expr, blocks []numericRootSumBlock) (ast.Expr, ast.Expr, []numericRootSumBlock) {
	rewrite := func(e ast.Expr) ast.Expr {
		if e == nil || !astHasCall(e, "cbrt") {
			return e
		}
		return rsCubeRootsAsPowers(e)
	}
	out := make([]numericRootSumBlock, len(blocks))
	for i, b := range blocks {
		b.rootPoly, b.coeff, b.arg = rewrite(b.rootPoly), rewrite(b.coeff), rewrite(b.arg)
		out[i] = b
	}
	return rewrite(integrandExpr), rewrite(answerExpr), out
}

// rsCubeRootsAsPowers rewrites cbrt(u) to u^(1/3) throughout e (a new tree where anything changes).
func rsCubeRootsAsPowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		changed := false
		for i, a := range n.Args {
			args[i] = rsCubeRootsAsPowers(a)
			changed = changed || args[i] != a
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "cbrt") && len(args) == 1 {
			return &ast.BinaryExpr{Op: ast.BinaryPow, Left: args[0], Right: ast.NewNumberLiteral(big.NewRat(1, 3))}
		}
		if !changed {
			return e
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		l, r := rsCubeRootsAsPowers(n.Left), rsCubeRootsAsPowers(n.Right)
		if l == n.Left && r == n.Right {
			return e
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		x := rsCubeRootsAsPowers(n.Expr)
		if x == n.Expr {
			return e
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: x}
	}
	return e
}

// rsCheckSymbols enforces the hygiene the evaluators rely on, once, before any work:
//   - a block variable must not collide (case-insensitively) with the variable, with any bound
//     parameter, or with a symbol of the integrand;
//   - a defining polynomial must not involve the variable (INVARIANT 1);
//   - every symbol must be bound EXACTLY (the variable, a parameter of every binding, the block's
//     own variable inside that block) or be a constant pi/e. A symbol that is bound only up to case
//     (the answer says A, the binding says a) is refused rather than silently conflated: the old
//     verifier's lower-casing made A and a one parameter and verified a degenerate slice.
func rsCheckSymbols(integrandExpr, answerExpr ast.Expr, blocks []numericRootSumBlock, variable string,
	bindings []map[string]complex128) error {
	bound := map[string]bool{variable: true}
	for _, b := range bindings {
		for k := range b {
			bound[k] = true
		}
	}
	isConst := func(name string) bool {
		switch strings.ToLower(name) {
		case "pi", "e":
			return true
		}
		return false
	}
	check := func(e ast.Expr, local string) error {
		syms := map[string]bool{}
		collectFreeSymbols(e, syms)
		names := make([]string, 0, len(syms))
		for s := range syms {
			names = append(names, s)
		}
		sort.Strings(names)
		for _, s := range names {
			if (local != "" && s == local) || bound[s] || isConst(s) {
				continue
			}
			return fmt.Errorf("symbol %q is not bound exactly", s)
		}
		return nil
	}
	if err := check(integrandExpr, ""); err != nil {
		return err
	}
	if err := check(answerExpr, ""); err != nil {
		return err
	}
	for _, b := range blocks {
		if b.zVar == "" || strings.EqualFold(b.zVar, variable) {
			return fmt.Errorf("block variable %q collides with the integration variable", b.zVar)
		}
		for k := range bound {
			if strings.EqualFold(b.zVar, k) {
				return fmt.Errorf("block variable %q collides with the symbol %q", b.zVar, k)
			}
		}
		if exprMentionsSymbol(integrandExpr, b.zVar) {
			return fmt.Errorf("block variable %q occurs in the integrand", b.zVar)
		}
		if exprMentionsSymbol(b.rootPoly, variable) {
			return fmt.Errorf("defining polynomial involves %q (INVARIANT 1)", variable)
		}
		for _, e := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
			if err := check(e, b.zVar); err != nil {
				return err
			}
		}
	}
	return nil
}

// rsVerdictOf turns the per-binding agreement into the tri-state verdict: any confirmed mismatch
// is Mismatch; otherwise an unexplained disagreement or fewer than rsMinValidSamples agreeing
// (binding, x) samples is Decline; otherwise Match.
func rsVerdictOf(res []rsBindingAgreement) renderedVerdict {
	agree, ambiguous := 0, 0
	for _, r := range res {
		if r.mismatch {
			return renderedMismatch
		}
		agree += r.agree
		ambiguous += r.ambiguous
	}
	if ambiguous > 0 || agree < rsMinValidSamples {
		return renderedDecline
	}
	return renderedMatch
}

// verifyRenderedRootSumNumeric decides, numerically, whether the rendered root-sum answer
// differentiates to the integrand. See the tri-state contract at the top of this file. A result
// that is not a root-sum answer is a Decline here: callers that mean "any answer" use
// verifyRenderedAnswerNumeric.
func verifyRenderedRootSumNumeric(integrand, result, variable string) renderedVerdict {
	if !answerHasRootSum(result) {
		return renderedDecline
	}
	return verifyRenderedAnswerNumeric(integrand, result, variable)
}

// verifyRenderedAnswerNumeric is verifyRenderedRootSumNumeric for ANY rendered answer, with exactly
// the same tri-state contract: the same parameter bindings (rsVerifyBindings, every parameter at
// both signs), the same complex sample sweep (rsVerifySamples), the same verdict policy
// (rsVerdictOf) and the same sign-coverage requirement (rsSignCoverage). A root-sum answer goes
// through the root-sum extraction; any other answer is an ordinary parser expression and is
// compared with no blocks, so the evaluators never look up a root.
//
// WHY IT EXISTS (Ferratica-pdx05). The RUBI comparison decided a trig/radical row with a
// parameter (A, B, C, a, c, d, ...) "not equal" without evaluating anything, and the only numeric
// fallback was the positive-real-sample derivative check the integration routes use to ACCEPT a
// candidate. Positive-only real samples cannot support a verdict about a parametric radical: a
// parameter radical has no sign, sqrt(a)*sqrt(u) and sqrt(a*u) agree for a > 0 and differ for
// a < 0, on part of the u-plane (the unwinding factor exp(2*pi*i*w*K) of Corless-Jeffrey 1996,
// pp.30-31, is -1 there). The both-sign complex sweep is the evidence that does support one, and
// it is as cheap (milliseconds) as the rest of this file. Only a Match is evidence of equality;
// Mismatch and Decline both mean "not equal" to the RUBI comparison.
func verifyRenderedAnswerNumeric(integrand, result, variable string) (verdict renderedVerdict) {
	// A panic while parsing or evaluating is a decline: this verifier is evidence for acceptance
	// only, and "could not evaluate" must never escape as a crash of the caller.
	defer func() {
		if recover() != nil {
			verdict = renderedDecline
		}
	}()
	var (
		answerExpr ast.Expr
		blocks     []numericRootSumBlock
	)
	if answerHasRootSum(result) {
		var err error
		answerExpr, blocks, err = rsBuildEnvExpr(result)
		if err != nil {
			return renderedDecline
		}
	} else {
		var perrs []parser.ParseError
		answerExpr, perrs = parser.Parse(result)
		if len(perrs) > 0 || answerExpr == nil {
			return renderedDecline
		}
	}
	integrandExpr, errs := parser.Parse(integrand)
	if len(errs) > 0 || integrandExpr == nil {
		return renderedDecline
	}
	params := rsVerifyParams(integrandExpr, variable)
	bindings := rsVerifyBindings(params)
	res, err := rsAgreementOn(integrandExpr, answerExpr, blocks, variable, bindings, rsVerifySamples)
	if err != nil {
		return renderedDecline
	}
	v := rsVerdictOf(res)
	if v == renderedMatch && !rsSignCoverage(params, bindings, res) {
		// A binding whose roots cannot be recovered, or all of whose samples are unusable, is
		// skipped, not refuted (rsRenderedAgreement). That is harmless while the rest of the bindings
		// still exercise every parameter, but an answer that was only ever tested with some
		// parameter of ONE sign has not been tested for the other, and a parametric identity such as
		// sqrt(a*x) = sqrt(a)*sqrt(x) is true for a > 0 and false for a < 0. Evidence at one sign
		// does not support a Match: decline.
		return renderedDecline
	}
	return v
}

// rsSignCoverage reports whether, for every parameter, some binding with at least one agreeing
// sample gives it a positive value and some such binding gives it a negative value. A parameter-
// free problem (no params) is covered trivially.
func rsSignCoverage(params []string, bindings []map[string]complex128, res []rsBindingAgreement) bool {
	for _, p := range params {
		pos, neg := false, false
		for i, b := range bindings {
			if i >= len(res) || res[i].agree == 0 {
				continue
			}
			switch v := real(b[p]); {
			case v > 0:
				pos = true
			case v < 0:
				neg = true
			}
		}
		if !pos || !neg {
			return false
		}
	}
	return true
}

// rootSumDisplayFormSkipReason is the exact decline formattedVerificationSkipReason returns for
// rendered root-sum/splitting-field answers. Named so the RUBI comparison can recognise that one
// family precisely, instead of matching the message text.
const rootSumDisplayFormSkipReason = "algebraic root-sum/splitting-field display form"
