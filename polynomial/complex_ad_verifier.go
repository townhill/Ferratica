package polynomial

// Forward-mode complex automatic differentiation over the answer AST.
//
// PRODUCTION, not test-only. This began as a test helper, but the integrator itself needs it: the
// trig-carrier route can only take its mixed-parity split when it can VERIFY the assembled sum, and
// for an integrand whose radicand is negative everywhere on R there is no real point at which to
// check. Gating the split on real samples silently sent such integrands down a single-chart path
// that is invalid for mixed parity, which is how a wrong answer shipped for
// (-2cos^3(x)(-1+sin x) + cos(2x)sin x)/(sin^2(x)*sqrt(-5+sin^2 x)) -- see
// Ferratica-qte3.
//
// WHY NOT FINITE DIFFERENCES. A rendered antiderivative containing fractional powers and
// logarithms is evaluated on principal branches, so it has jump discontinuities on the cuts. A
// central difference straddling one of those jumps reports an enormous derivative that has nothing
// to do with correctness -- and, as measured, WHICH sample points do that moves with both the
// parameter values and the step size. That makes finite differencing useless as a decision
// procedure here.
//
// This evaluator instead carries (value, derivative) through the tree, so the derivative is the
// analytic one on whichever branch the value evaluation selected. It never perturbs x, so it never
// crosses a cut.
//
// BRANCH DISCIPLINE. For a constant exponent r the local rule
//
//	D(u^r) = r*u^(r-1)*D(u)
//
// is used, valid wherever u != 0 and the principal branch is locally analytic. Identities such as
// (u*v)^r = u^r*v^r and (u/v)^r = u^r/v^r are NOT applied anywhere, because they are false for
// principal complex powers off the positive real axis -- applying them is what silently changes
// which branch an expression denotes.
//
// UNDEFINED POINTS. A sample is excluded only where the expression or its derivative is genuinely
// undefined: a zero denominator, log(0), or u = 0 under a non-natural power. Every exclusion is
// reported by the caller with its reason, so exclusions cannot quietly hide disagreement.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// cdual is a complex dual number: value v and derivative d with respect to the single
// differentiation variable.
type cdual struct{ v, d complex128 }

type cdUndefined struct{ reason string }

func (e cdUndefined) Error() string { return e.reason }

// valueUndefined reports whether the reason says the expression has no VALUE at the point: a division by
// zero, the logarithm of zero, a pole of a function ("<f> at a pole"), zero to a negative power, or a
// logarithmic branch point where the function is infinite (arctan and arccot at +-i, arctanh at +-1, li at
// 1). Every other reason says less and is not read as one (Ferratica-r5fpp):
//   - a singularity of the DERIVATIVE only: sqrt at zero, a branch point where the function is finite
//     (arcsin(1) = pi/2), zero under a positive fractional power. sqrt(a - a)*x is the constant 0, but the
//     dual part of sqrt at a constant 0 is 0/0;
//   - a reason that covers finite and infinite values alike: "arccoth at a branch point" (arccoth(0) =
//     i*pi/2 is finite), "reciprocal inverse trig at zero" (arccot(0) = pi/2), "li at zero" (li(0) = 0);
//   - a limitation of the evaluator: "unsupported ...", "... outside the evaluator's range", "... is not a
//     constant", an unbound symbol.
//
// The thresholds behind these reasons are cdEval's (an absolute 1e-13, and an exact 0 for a constant divisor
// under cdTinyConstantsKey), so "no value" means "no value to the evaluator's resolution": a float64
// underflow can look like one, and the refuter confirms an all-undefined binding before it reports it
// (preExactUndefinedConfirmed).
func (e cdUndefined) valueUndefined() bool {
	switch e.reason {
	case "division by zero", "log at zero", "zero base under a negative power",
		"arctan at a branch point", "arccot at a branch point", "arctanh at a branch point", "li at one":
		return true
	}
	return strings.HasSuffix(e.reason, " at a pole")
}

func cdAdd(a, b cdual) cdual { return cdual{a.v + b.v, a.d + b.d} }
func cdSub(a, b cdual) cdual { return cdual{a.v - b.v, a.d - b.d} }
func cdMul(a, b cdual) cdual { return cdual{a.v * b.v, a.v*b.d + a.d*b.v} }

func cdDiv(a, b cdual) (cdual, error) {
	if cmplx.Abs(b.v) < 1e-13 {
		return cdual{}, cdUndefined{"division by zero"}
	}
	return cdual{a.v / b.v, (a.d*b.v - a.v*b.d) / (b.v * b.v)}, nil
}

// cdPowConst applies D(u^r) = r*u^(r-1)*D(u) on the principal branch.
func cdPowConst(u cdual, r complex128) (cdual, error) {
	if cmplx.Abs(u.v) < 1e-13 {
		// u = 0 is fine for a natural-number power and undefined otherwise (the derivative
		// factor u^(r-1) blows up).
		if imag(r) == 0 && real(r) == math.Trunc(real(r)) && real(r) >= 1 {
			return cdual{0, 0}, nil
		}
		if real(r) < 0 {
			// |0^r| is infinite: the value itself is undefined, not only the derivative (valueUndefined).
			return cdual{}, cdUndefined{"zero base under a negative power"}
		}
		return cdual{}, cdUndefined{"zero base under a non-natural power"}
	}
	val := cmplxPowExactPhase(u.v, r)
	der := r * cmplxPowExactPhase(u.v, r-1) * u.d
	return cdual{val, der}, nil
}

// cdExactZeroLiteral reports an expression built from number literals alone (no symbol, no function
// call) whose exact rational value is 0, such as the 0 in sqrt(0) or 0^(1/2), or 2 - 2.
//
// sqrt and a power with a positive real exponent refuse a zero argument because the derivative factor
// D(u)/(2 sqrt(u)) is 0/0 or infinite at a zero of u(x), and because a float zero may be the rounding of a
// nonzero value (see valueUndefined). Neither applies to this argument: it is the number 0 exactly, by
// rational arithmetic and not to a tolerance, and it contains no symbol, so sqrt(0) = 0 is a constant
// whose derivative in every variable is 0. RUBI 4.7.5 writes sin(a + sqrt(0)*log(c*x^n))/x, the
// degenerate member of the sin(a + b*log(c*x^n)) family; every sample of it was "sqrt at zero".
func cdExactZeroLiteral(e ast.Expr) bool {
	v, ok := evalNumericRationalConstant(e)
	return ok && v.Sign() == 0
}

// cdInverseDual is the value and derivative of one of the twelve inverse trigonometric and hyperbolic
// functions of cmplxInverseFunction at the dual number u, chain rule included. The derivative is the
// algebraic one with its sign taken from the returned value, so on a cut the pair is one branch
// (Ferratica-bmhw9). The caller has already excluded the branch points and poles.
func cdInverseDual(name string, u cdual) cdual {
	value, derivative := cmplxInverseFunction(name, u.v)
	return cdual{value, derivative * u.d}
}

// cdTinyConstantsKey is a reserved environment key (it contains a NUL, so no symbol can clash with it).
// When it is present (preExactEvalEnv and verifyByComplexADAt set it) a CONSTANT argument (derivative
// exactly 0) of sqrt, log, a power or a denominator that is tiny but nonzero is evaluated instead of
// reported as "at zero". The 1e-13 absolute guard exists to stop D(u)/(2 sqrt(u)) and D(u)/u from blowing up at a
// zero of u(x); for a constant argument the derivative term is identically 0, and an exact constant
// such as sqrt(-1/118747255799808), which the exact core emits inside a 52,333-character answer
// (Ferratica-6iej7), has |u| = 8.4e-15. That one false "at zero" made the refuter blind to the
// whole answer at every sample. A constant that is zero only by cancellation is evaluated as its
// rounding noise; the 256-bit confirmation that every refutation needs resolves that case.
const cdTinyConstantsKey = "\x00tiny-constants"

func cdTinyConstantArgument(env map[string]complex128, u cdual) bool {
	if _, relaxed := env[cdTinyConstantsKey]; !relaxed {
		return false
	}
	return u.d == 0 && u.v != 0
}

// cdRealAxisKey is a reserved environment key (a NUL, as for cdTinyConstantsKey). When it is present
// (verifyByComplexADAtRealAxis sets it) the evaluation is of a REAL point x with real parameters, read
// with the project's semantics (Ferratica-k0co7): functions take their principal complex values
// and the value on a branch cut is the counter-clockwise one. For sqrt and log that is the value from
// ABOVE (Corless-Jeffrey p.28: -pi < arg <= pi, closed on the top of the cut), so sqrt of a negative
// real is +i*sqrt|R| and log of a negative real has imaginary part +pi; for the inverse trigonometric and
// hyperbolic functions it is the side the cut is reached from circling its branch point
// counter-clockwise (inverse_function_cuts.go, Ferratica-bmhw9). cdEval then snaps every node whose
// imaginary part is rounding noise beside its value to +0 (cdSnapRealAxis); see verifyByComplexADAt for
// why that is needed. (An imaginary part that is EXACTLY zero is read as +0 in every mode, and the
// inverse functions take the same counter-clockwise value in every mode: see cdEval.)
const cdRealAxisKey = "\x00real-axis"

// cdRealAxisNoise is the largest imaginary part, relative to |z|, that cdSnapRealAxis reads as rounding
// noise of a value that is really real, and the largest REAL part, relative to |z|, that it reads as
// rounding noise of a value that is really imaginary. Noise arises from principal powers of negative reals
// (cmplx.Pow(-0.7, 2) carries 1e-16 relative in its imaginary part, cmplx.Pow(-4, 0.5) 6e-17 in its real
// part) and is orders of magnitude below any genuine part of an evaluated node.
//
// WHY A GENUINE PART CANNOT BE THAT SMALL. In real-axis mode the variable and every parameter are real, so a
// node is a real number, a real multiple of i, or a value whose two parts are of the size of the value itself:
// a radicand or a power of a negative real puts its sign into the argument (a quarter or half turn), and a
// logarithm adds a multiple of pi to a real logarithm of order 1. A part 13 orders of magnitude below |z| in a
// genuinely complex node would need a cancellation to 13 digits of two terms of order |z| that nothing in the
// evaluator produces except by rounding. The imaginary and the real snap are the same statement about the two
// axes.
const cdRealAxisNoise = 1e-13

// cdSnapRealAxis makes a value that is real up to rounding exactly real, with imaginary part +0 so that the
// principal square root and logarithm read a negative one from above, and a value that is imaginary up to
// rounding exactly imaginary, with real part +0, so that the functions with a cut on the imaginary axis
// (arctan, arcsinh) take the counter-clockwise value on it (inverse_function_cuts.go) whichever way the
// number was computed: arctan(x^(1/2)) and arctan(sqrt(x)) are one constant at x = -4.
func cdSnapRealAxis(z complex128) complex128 {
	re, im := real(z), imag(z)
	magnitude := cmplx.Abs(z)
	if im == 0 || math.Abs(im) <= cdRealAxisNoise*magnitude {
		im = 0
	}
	if re != 0 && math.Abs(re) <= cdRealAxisNoise*magnitude {
		re = 0
	}
	return complex(re, im)
}

// cdEval evaluates e and its derivative at the environment's point.
//
// SIGN OF A ZERO IMAGINARY PART, ALL MODES (Ferratica-6vntl). The principal branch is closed on
// the top of its cut (Corless-Jeffrey 1996, p.28: -pi < arg z <= pi), so the negative real number -1 has
// argument +pi, sqrt(-1) = +i and log(-1) = +i*pi. math/cmplx, however, reads the SIGN of a zero
// imaginary part: Sqrt(-1-0i) = -i, Log(-1-0i) = -i*pi, and Pow likewise. A sign of zero is not part of
// the number, yet float64 negation of the real constant 1 yields (-1, -0), so before this normalisation
// sqrt(-1) evaluated on the CONJUGATE branch of sqrt(0-1). The same arises from a product of a
// negative and a positive real ((-1)*1 has both cross terms -0, so imaginary part -0) and from a
// negated derivative.
//
// Every node is therefore returned with an exactly-zero imaginary part, in both its value and its
// derivative, as +0 (rsCanon, the same reading the rendered verifier takes, whose 256-bit
// counterpart is rsBigComplex.c128). The argument of a branch-sensitive function reaches it through a
// cdEval result, so sqrt, log and powers see an exact real on their cut from ABOVE. Rounding NOISE
// beside a real value is a different matter and is left alone, except in real-axis mode where every node
// is also snapped (cdRealAxisKey, cdSnapRealAxis).
//
// ON-CUT VALUES OF THE INVERSE FUNCTIONS (Ferratica-bmhw9). NIST Handbook 4.23(ii) and 4.37(ii)
// call the inverse trigonometric and hyperbolic functions "two-valued on the cuts" and give no on-cut
// value, so the project decided (2026-11-07) on counter-clockwise continuity, the rule of Kahan's "Branch
// Cuts for Complex Elementary Functions" (1987) and of Mathematica (ArcSin[2] = pi/2 - 1.317i): sqrt and
// log, closed on top, are the same rule, and every inverse function takes the limit from the side reached
// by circling the segment's finite branch point counter-clockwise (the table is in inverse_function_cuts.go,
// which also records where math/cmplx does and does not honour a signed zero). Value and derivative are
// one branch: each derivative keeps its algebraic form (so it keeps its accuracy at any |u|) and takes its
// sign from the returned value (cdInverseDual). The six functions with
// a finite cut (arccot, arcsec, arccsc, arccoth, arcsech, arccsch) are read through the exact reciprocal
// (cmplxReciprocalExact), as Mathematica defines them, so the sign of u never decides the side.
func cdEval(e ast.Expr, variable string, env map[string]complex128) (cdual, error) {
	out, err := cdEvalNode(e, variable, env)
	if err != nil {
		return out, err
	}
	out = cdual{rsCanon(out.v), rsCanon(out.d)}
	if _, realAxis := env[cdRealAxisKey]; realAxis {
		out = cdual{cdSnapRealAxis(out.v), cdSnapRealAxis(out.d)}
	}
	return out, nil
}

func cdEvalNode(e ast.Expr, variable string, env map[string]complex128) (cdual, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := new(big.Float).SetRat(n.Value).Float64()
		return cdual{complex(f, 0), 0}, nil
	case *ast.ComplexLiteral:
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return cdual{complex(re, im), 0}, nil
	case *ast.Symbol:
		// Names are bound case-EXACTLY first (A and a are different parameters, as in the rendered
		// verifier's rsEnv), then by the lower-cased name every older caller binds
		// (Ferratica-mdz9k: RUBI rows with A, B, C and a, b, c were otherwise unverifiable).
		name := strings.ToLower(n.Name)
		lookup := func() (complex128, bool) {
			if v, ok := env[n.Name]; ok {
				return v, true
			}
			v, ok := env[name]
			return v, ok
		}
		if name == strings.ToLower(variable) {
			if v, ok := lookup(); ok {
				return cdual{v, 1}, nil
			}
			return cdual{}, cdUndefined{"unbound differentiation variable"}
		}
		if v, ok := lookup(); ok {
			return cdual{v, 0}, nil
		}
		switch name {
		case "pi":
			return cdual{complex(math.Pi, 0), 0}, nil
		case "e":
			return cdual{complex(math.E, 0), 0}, nil
		case "eulergamma":
			return cdual{complex(eulerGammaConstant, 0), 0}, nil
		case "catalan":
			return cdual{complex(catalanConstant, 0), 0}, nil
		}
		return cdual{}, cdUndefined{"unbound symbol " + n.Name}
	case *ast.UnaryExpr:
		u, err := cdEval(n.Expr, variable, env)
		if err != nil {
			return cdual{}, err
		}
		if n.Op == ast.UnaryMinus {
			return cdual{-u.v, -u.d}, nil
		}
		return u, nil
	case *ast.BinaryExpr:
		if (n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv) && cdAppellProductTail(n) {
			if dual, matched, err := cdAppellPrimitiveProduct(n, variable, env); matched {
				return dual, err
			}
		}
		l, err := cdEval(n.Left, variable, env)
		if err != nil {
			return cdual{}, err
		}
		r, err := cdEval(n.Right, variable, env)
		if err != nil {
			return cdual{}, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return cdAdd(l, r), nil
		case ast.BinarySub:
			return cdSub(l, r), nil
		case ast.BinaryMul:
			return cdMul(l, r), nil
		case ast.BinaryDiv:
			if cdTinyConstantArgument(env, r) {
				return cdual{l.v / r.v, l.d / r.v}, nil
			}
			return cdDiv(l, r)
		case ast.BinaryPow:
			if cmplx.Abs(r.d) < 1e-15 {
				if real(r.v) > 0 && cdExactZeroLiteral(n.Left) {
					return cdual{0, 0}, nil
				}
				if cdTinyConstantArgument(env, l) {
					return cdual{cmplxPowExactPhase(l.v, r.v), 0}, nil
				}
				return cdPowConst(l, r.v)
			}
			// Genuine variable exponent: u^w = exp(w*log u), valid where u != 0.
			if cmplx.Abs(l.v) < 1e-13 {
				return cdual{}, cdUndefined{"zero base under a variable exponent"}
			}
			logu := cdual{cmplx.Log(l.v), l.d / l.v}
			prod := cdMul(r, logu)
			return cdual{cmplx.Exp(prod.v), cmplx.Exp(prod.v) * prod.d}, nil
		}
		return cdual{}, cdUndefined{"unsupported binary operator"}
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			re, im, err := rootNumberFloat(n)
			if err != nil {
				return cdual{}, cdUndefined{err.Error()}
			}
			return cdual{complex(re, im), 0}, nil
		}
		// Hypergeometric2F1 / hyp2f1(a, b, c, z), DLMF 15.2.1. Handled before the one-argument
		// rejection below because it is genuinely a 4-argument call. a, b, c must be constants
		// (D == 0) in the differentiation variable: real ones go to cmplxHyp2F1 (float64 parameters),
		// genuinely complex ones to cmplxHyp2F1ComplexParams on the same principal branch.
		if n.Callee != nil && len(n.Args) == 4 {
			switch strings.ToLower(n.Callee.Name) {
			case "hypergeometric2f1", "hyp2f1":
				ea, err := cdEval(n.Args[0], variable, env)
				if err != nil {
					return cdual{}, err
				}
				eb, err := cdEval(n.Args[1], variable, env)
				if err != nil {
					return cdual{}, err
				}
				ec, err := cdEval(n.Args[2], variable, env)
				if err != nil {
					return cdual{}, err
				}
				if ea.d != 0 || eb.d != 0 || ec.d != 0 {
					return cdual{}, cdUndefined{"hypergeometric2f1 parameter is not a constant"}
				}
				// 2F1(a, b; a+1; z) with a complex a and a real b is F1(a; b, 0; a+1; z, 0): with beta' = 0 the
				// double series of NIST Handbook 16.13.1 is the Gauss series 15.2.1. The complex-alpha F1
				// evaluator (cmplxAppellF1GradC, gamma = alpha+1) covers it (trig of a logarithm images,
				// integrate_trig_log_chart.go). By symmetry in a, b the same holds with a and b exchanged.
				// Other complex parameters take the general continuation below (cmplxHyp2F1ComplexParams).
				{
					ca, cb := ea.v, eb.v
					if math.Abs(imag(ca)) <= 1e-15 && math.Abs(imag(cb)) > 1e-15 {
						ca, cb = cb, ca
					}
					if math.Abs(imag(ca)) > 1e-15 && math.Abs(imag(cb)) <= 1e-15 && cmplx.Abs(ec.v-ca-1) < 1e-12 {
						ez, err := cdEval(n.Args[3], variable, env)
						if err != nil {
							return cdual{}, err
						}
						f, fx, _, ok := cmplxAppellF1GradC(ca, complex(real(cb), 0), 0, ez.v, 0)
						if !ok {
							return cdual{}, cdUndefined{"hypergeometric2f1 outside the evaluator's range"}
						}
						return cdual{f, fx * ez.d}, nil
					}
				}
				ez, err := cdEval(n.Args[3], variable, env)
				if err != nil {
					return cdual{}, err
				}
				if math.Abs(imag(ea.v)) > 1e-15 || math.Abs(imag(eb.v)) > 1e-15 || math.Abs(imag(ec.v)) > 1e-15 {
					// Complex parameters (exp(n*arctan(a*x)) as (1-i*a*x)^(i*n/2)*(1+i*a*x)^(-i*n/2), RUBI batch
					// 25): the same principal branch, continued along the ray from 0 by the hypergeometric
					// equation (special_function_hyp2f1_big.go, DLMF 15.2.1, 15.10.1).
					w, dw, ok := cmplxHyp2F1ComplexParams(ea.v, eb.v, ec.v, ez.v)
					if !ok {
						return cdual{}, cdUndefined{"hypergeometric2f1 outside the evaluator's range"}
					}
					return cdual{w, dw * ez.d}, nil
				}
				w, dw, ok := cmplxHyp2F1(real(ea.v), real(eb.v), real(ec.v), ez.v)
				if !ok {
					return cdual{}, cdUndefined{"hypergeometric2f1 outside the evaluator's range"}
				}
				return cdual{w, dw * ez.d}, nil
			}
		}
		// AppellF1(al, be, bp, ga, X, Y), NIST Handbook 16.13.1 (Ferratica-swnq). Same
		// discipline as the 2F1 case above: al, be, bp, ga are constants in the differentiation
		// variable, complex ones evaluated by cmplxAppellF1Gamma1C. The evaluator (cmplxAppellF1Gamma1) covers only ga = al+1, the family integration
		// produces; anything else is excluded rather than guessed. The derivative is the chain rule
		// F_X X' + F_Y Y' with F_X, F_Y from the termwise-differentiated series (cmplxAppellF1Grad).
		if n.Callee != nil && len(n.Args) == 6 && strings.ToLower(n.Callee.Name) == "appellf1" {
			var par [4]float64
			var parC [4]complex128
			complexAlpha := false
			for i, name := range [4]string{"alpha", "beta", "beta'", "gamma"} {
				e, err := cdEval(n.Args[i], variable, env)
				if err != nil {
					return cdual{}, err
				}
				if e.d != 0 {
					return cdual{}, cdUndefined{"appellf1 parameter " + name + " is not a constant"}
				}
				parC[i] = e.v
				if math.Abs(imag(e.v)) > 1e-15 {
					// Complex parameters go to cmplxAppellF1Gamma1C: alpha and gamma = alpha+1 for
					// tan(a+b*log(x))^p (Ferratica-3pgle), beta and beta' for exp(n*arctan(a*x)) as a
					// binomial product (RUBI batch 25).
					complexAlpha = true
				}
				par[i] = real(e.v)
			}
			if cmplx.Abs(parC[3]-parC[0]-1) >= 1e-12 {
				return cdual{}, cdUndefined{"appellf1 outside the evaluator's range (gamma != alpha+1)"}
			}
			if complexAlpha {
				ex, err := cdEval(n.Args[4], variable, env)
				if err != nil {
					return cdual{}, err
				}
				ey, err := cdEval(n.Args[5], variable, env)
				if err != nil {
					return cdual{}, err
				}
				f, fx, fy, ok := cmplxAppellF1GradC(parC[0], parC[1], parC[2], ex.v, ey.v)
				if !ok {
					return cdual{}, cdUndefined{"appellf1 outside the evaluator's range"}
				}
				return cdual{f, fx*ex.d + fy*ey.d}, nil
			}
			ex, err := cdEval(n.Args[4], variable, env)
			if err != nil {
				return cdual{}, err
			}
			ey, err := cdEval(n.Args[5], variable, env)
			if err != nil {
				return cdual{}, err
			}
			f, fx, fy, ok := cmplxAppellF1Grad(par[0], par[1], par[2], ex.v, ey.v)
			if !ok {
				return cdual{}, cdUndefined{"appellf1 outside the evaluator's range"}
			}
			return cdual{f, fx*ex.d + fy*ey.d}, nil
		}
		if out, handled, err := cdEvalSpecialCall(n, variable, env); handled {
			return out, err
		}
		// GammaInc(s, z): the upper incomplete gamma function Gamma(s, z) (NIST Handbook 8.2.2) for a real
		// constant order s and complex z, the spelling the repo's GammaInc extension already uses.
		// D_z Gamma(s, z) = -z^(s-1) e^(-z) (8.8.13), so the dual part is that times z' (Ferratica-mdz9k).
		if n.Callee != nil && len(n.Args) == 2 && strings.ToLower(n.Callee.Name) == "gammainc" {
			es, err := cdEval(n.Args[0], variable, env)
			if err != nil {
				return cdual{}, err
			}
			if es.d != 0 || math.Abs(imag(es.v)) > 1e-15 {
				return cdual{}, cdUndefined{"gammainc order is not a real constant"}
			}
			ez, err := cdEval(n.Args[1], variable, env)
			if err != nil {
				return cdual{}, err
			}
			sv := real(es.v)
			val, ok := cmplxGammaUpperAnyOrder(sv, ez.v)
			if !ok {
				return cdual{}, cdUndefined{"gammainc outside the evaluator's range"}
			}
			return cdual{val, -cmplx.Pow(ez.v, complex(sv-1, 0)) * cmplx.Exp(-ez.v) * ez.d}, nil
		}
		if deg, k, ok := omegaCallIndices(n); ok {
			return cdual{omegaValue(deg, k), 0}, nil
		}
		if n.Callee == nil || len(n.Args) != 1 {
			return cdual{}, cdUndefined{"unsupported call shape"}
		}
		u, err := cdEval(n.Args[0], variable, env)
		if err != nil {
			return cdual{}, err
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			if cdExactZeroLiteral(n.Args[0]) {
				return cdual{0, 0}, nil
			}
			if cmplx.Abs(u.v) < 1e-13 && !cdTinyConstantArgument(env, u) {
				return cdual{}, cdUndefined{"sqrt at zero"}
			}
			s := cmplx.Sqrt(u.v)
			return cdual{s, u.d / (2 * s)}, nil
		case "log", "ln":
			if cmplx.Abs(u.v) < 1e-13 && !cdTinyConstantArgument(env, u) {
				return cdual{}, cdUndefined{"log at zero"}
			}
			return cdual{cmplx.Log(u.v), u.d / u.v}, nil
		case "exp":
			ev := cmplx.Exp(u.v)
			return cdual{ev, ev * u.d}, nil
		case "sin":
			return cdual{cmplx.Sin(u.v), cmplx.Cos(u.v) * u.d}, nil
		case "cos":
			return cdual{cmplx.Cos(u.v), -cmplx.Sin(u.v) * u.d}, nil
		case "tan":
			c := cmplx.Cos(u.v)
			if cmplx.Abs(c) < 1e-13 {
				return cdual{}, cdUndefined{"tan at a pole"}
			}
			return cdual{cmplx.Tan(u.v), u.d / (c * c)}, nil
		case "atan", "arctan":
			den := 1 + u.v*u.v
			if cmplx.Abs(den) < 1e-13 {
				return cdual{}, cdUndefined{"arctan at a branch point"}
			}
			return cdInverseDual("atan", u), nil
		case "atanh", "arctanh":
			den := 1 - u.v*u.v
			if cmplx.Abs(den) < 1e-13 {
				return cdual{}, cdUndefined{"arctanh at a branch point"}
			}
			return cdInverseDual("atanh", u), nil
		case "acoth", "arccoth":
			// arccoth z = arctanh(1/z) (NIST Handbook 4.37.9), and D arccoth = 1/(1-z^2).
			den := 1 - u.v*u.v
			if cmplx.Abs(den) < 1e-13 || cmplx.Abs(u.v) < 1e-13 {
				return cdual{}, cdUndefined{"arccoth at a branch point"}
			}
			return cdInverseDual("acoth", u), nil
		case "sinh":
			return cdual{cmplx.Sinh(u.v), cmplx.Cosh(u.v) * u.d}, nil
		case "cosh":
			return cdual{cmplx.Cosh(u.v), cmplx.Sinh(u.v) * u.d}, nil
		case "sec":
			// sec = 1/cos, D(sec) = sin/cos^2 * u'. The trig-carrier corpus is written in terms
			// of sec, so without this every sample on those integrands was EXCLUDED -- which
			// reads as worst=0 with checked=0, i.e. indistinguishable from a pass unless the
			// caller also asserts checked > 0 (Ferratica-jq2l).
			c := cmplx.Cos(u.v)
			if cmplx.Abs(c) < 1e-13 {
				return cdual{}, cdUndefined{"sec at a pole"}
			}
			return cdual{1 / c, cmplx.Sin(u.v) / (c * c) * u.d}, nil
		case "csc":
			sn := cmplx.Sin(u.v)
			if cmplx.Abs(sn) < 1e-13 {
				return cdual{}, cdUndefined{"csc at a pole"}
			}
			return cdual{1 / sn, -cmplx.Cos(u.v) / (sn * sn) * u.d}, nil
		case "cot":
			sn := cmplx.Sin(u.v)
			if cmplx.Abs(sn) < 1e-13 {
				return cdual{}, cdUndefined{"cot at a pole"}
			}
			return cdual{cmplx.Cos(u.v) / sn, -u.d / (sn * sn)}, nil
		case "coth", "sech", "csch":
			// Reciprocal hyperbolic functions, meromorphic (NIST Handbook 4.28.5-4.28.7; Ferratica-egnyy).
			sh, ch := cmplx.Sinh(u.v), cmplx.Cosh(u.v)
			switch strings.ToLower(n.Callee.Name) {
			case "coth":
				if cmplx.Abs(sh) < 1e-13 {
					return cdual{}, cdUndefined{"coth at a pole"}
				}
				return cdual{ch / sh, -u.d / (sh * sh)}, nil
			case "sech":
				if cmplx.Abs(ch) < 1e-13 {
					return cdual{}, cdUndefined{"sech at a pole"}
				}
				return cdual{1 / ch, -sh / (ch * ch) * u.d}, nil
			default:
				if cmplx.Abs(sh) < 1e-13 {
					return cdual{}, cdUndefined{"csch at a pole"}
				}
				return cdual{1 / sh, -ch / (sh * sh) * u.d}, nil
			}
		case "cbrt":
			// Routed through cdPowConst so the principal-branch discipline documented at the top
			// of this file applies to u^(1/3) exactly as it does to any other constant exponent.
			return cdPowConst(u, complex(1.0/3.0, 0))
		case "tanh":
			ch := cmplx.Cosh(u.v)
			if cmplx.Abs(ch) < 1e-13 {
				return cdual{}, cdUndefined{"tanh at a pole"}
			}
			return cdual{cmplx.Tanh(u.v), u.d / (ch * ch)}, nil
		case "asin", "arcsin":
			r := cmplx.Sqrt(1 - u.v*u.v)
			if cmplx.Abs(r) < 1e-13 {
				return cdual{}, cdUndefined{"arcsin at a branch point"}
			}
			return cdInverseDual("asin", u), nil
		case "asinh", "arcsinh":
			// Principal branch asinh z = log(z + sqrt(1+z^2)), D asinh(z) = 1/cosh(asinh z), which is
			// 1/sqrt(1+z^2) with the principal sqrt off the cuts. Half-angle chart answers
			// (sqrt(1+t^2) integrands) carry it.
			r := cmplx.Sqrt(1 + u.v*u.v)
			if cmplx.Abs(r) < 1e-13 {
				return cdual{}, cdUndefined{"arcsinh at a branch point"}
			}
			return cdInverseDual("asinh", u), nil
		case "acosh", "arccosh":
			// Principal branch acosh z = log(z + sqrt(z+1)*sqrt(z-1)), cut on (-inf, 1], D acosh(z) =
			// 1/sinh(acosh z), which is 1/(sqrt(z-1)*sqrt(z+1)) with both square roots principal off the
			// cut: the product is not sqrt(z^2-1) in the left half plane (Corless-Jeffrey 1996, Thm 1 p.30).
			r := cmplx.Sqrt(u.v-1) * cmplx.Sqrt(u.v+1)
			if cmplx.Abs(r) < 1e-13 {
				return cdual{}, cdUndefined{"arccosh at a branch point"}
			}
			return cdInverseDual("acosh", u), nil
		case "acos", "arccos":
			r := cmplx.Sqrt(1 - u.v*u.v)
			if cmplx.Abs(r) < 1e-13 {
				return cdual{}, cdUndefined{"arccos at a branch point"}
			}
			return cdInverseDual("acos", u), nil
		case "acot", "arccot", "asec", "arcsec", "acsc", "arccsc":
			// arccot z = arctan(1/z), arcsec z = arccos(1/z), arccsc z = arcsin(1/z) on the principal
			// branches (NIST Handbook 4.23.7-4.23.9), the convention of RUBI's answers
			// (Ferratica-egnyy).
			if cmplx.Abs(u.v) < 1e-13 {
				return cdual{}, cdUndefined{"reciprocal inverse trig at zero"}
			}
			w := cmplxReciprocalExact(u.v)
			switch strings.ToLower(n.Callee.Name) {
			case "acot", "arccot":
				den := 1 + w*w
				if cmplx.Abs(den) < 1e-13 {
					return cdual{}, cdUndefined{"arccot at a branch point"}
				}
				return cdInverseDual("acot", u), nil
			case "asec", "arcsec":
				r := cmplx.Sqrt(1 - w*w)
				if cmplx.Abs(r) < 1e-13 {
					return cdual{}, cdUndefined{"arcsec at a branch point"}
				}
				return cdInverseDual("asec", u), nil
			default:
				r := cmplx.Sqrt(1 - w*w)
				if cmplx.Abs(r) < 1e-13 {
					return cdual{}, cdUndefined{"arccsc at a branch point"}
				}
				return cdInverseDual("acsc", u), nil
			}
		case "erf":
			val, ok := cmplxErf(u.v)
			if !ok {
				return cdual{}, cdUndefined{"erf outside the evaluator's range"}
			}
			return cdual{val, erfDerivative(u.v) * u.d}, nil
		case "erfc":
			val, ok := cmplxErfc(u.v)
			if !ok {
				return cdual{}, cdUndefined{"erfc outside the evaluator's range"}
			}
			return cdual{val, -erfDerivative(u.v) * u.d}, nil
		case "erfi":
			val, ok := cmplxErfi(u.v)
			if !ok {
				return cdual{}, cdUndefined{"erfi outside the evaluator's range"}
			}
			return cdual{val, erfiDerivative(u.v) * u.d}, nil
		case "fresnels":
			val, ok := cmplxFresnelS(u.v)
			if !ok {
				return cdual{}, cdUndefined{"fresnels outside the evaluator's range"}
			}
			return cdual{val, cmplx.Sin(complex(math.Pi/2, 0)*u.v*u.v) * u.d}, nil
		case "fresnelc":
			val, ok := cmplxFresnelC(u.v)
			if !ok {
				return cdual{}, cdUndefined{"fresnelc outside the evaluator's range"}
			}
			return cdual{val, cmplx.Cos(complex(math.Pi/2, 0)*u.v*u.v) * u.d}, nil
		case "ei":
			// Exponential integral, NIST Handbook 6.2.5 / 6.6.1: D Ei(z) = exp(z)/z (Ferratica-egnyy).
			val, ok := cmplxEi(u.v)
			if !ok {
				return cdual{}, cdUndefined{"ei outside the evaluator's range"}
			}
			return cdual{val, cmplx.Exp(u.v) / u.v * u.d}, nil
		case "si":
			// Sine integral, NIST Handbook 6.2.9 / 6.6.5: D Si(z) = sin(z)/z (Ferratica-mdz9k).
			val, ok := cmplxSi(u.v)
			if !ok {
				return cdual{}, cdUndefined{"si outside the evaluator's range"}
			}
			return cdual{val, cmplxSinc(u.v) * u.d}, nil
		case "ci":
			// Cosine integral on the principal branch, NIST Handbook 6.2.11 / 6.6.6:
			// D Ci(z) = cos(z)/z (Ferratica-mdz9k).
			val, ok := cmplxCi(u.v)
			if !ok {
				return cdual{}, cdUndefined{"ci outside the evaluator's range"}
			}
			return cdual{val, cmplx.Cos(u.v) / u.v * u.d}, nil
		case "shi":
			// Hyperbolic sine integral, NIST Handbook 6.2.15: D Shi(z) = sinh(z)/z (Ferratica-3i86i).
			val, ok := cmplxShi(u.v)
			if !ok {
				return cdual{}, cdUndefined{"shi outside the evaluator's range"}
			}
			return cdual{val, cmplxSinhc(u.v) * u.d}, nil
		case "chi":
			// Hyperbolic cosine integral on the principal branch, NIST Handbook 6.2.16:
			// D Chi(z) = cosh(z)/z (Ferratica-3i86i).
			val, ok := cmplxChi(u.v)
			if !ok {
				return cdual{}, cdUndefined{"chi outside the evaluator's range"}
			}
			return cdual{val, cmplx.Cosh(u.v) / u.v * u.d}, nil
		}
		return cdual{}, cdUndefined{"unsupported function " + n.Callee.Name}
	}
	return cdual{}, cdUndefined{fmt.Sprintf("unsupported node %T", e)}
}

// cdVerdict is the outcome of verifying one rendered answer.
type cdVerdict struct {
	worst float64
	// best is the smallest relative error among the checked samples (0 when none was checked).
	best     float64
	checked  int
	excluded []string
	tiny     int // samples whose values were too small to compare (see verifyByComplexADAt)
	// answerUndefined counts samples at which the ANSWER could not be evaluated, and integrandDefined
	// those among them at which the integrand could (a degenerate parameter set of the answer, such as
	// an Appell F1 whose gamma is a nonpositive integer, as opposed to a set where the integrand itself
	// has no value). integrandUndefined counts the samples at which the integrand had no value (with or
	// without the answer): a parameter set that makes the integrand itself undefined everywhere, k = -3 in
	// x^(m+3)/((k+3)*(1+c^2*x^2)), is degenerate for the problem, not for the answer.
	answerUndefined, integrandDefined, integrandUndefined int
}

// verifyByComplexAD differentiates the rendered answer with forward-mode complex AD and compares
// with the integrand at each sample point, taken on the real axis.
//
// Prefer verifyByComplexADAt with a nonzero imaginary part when the expression contains a square
// root (or other fractional power) whose radicand is real and negative at the samples: see the
// comment on that function for why real samples can land exactly on a branch cut.
func verifyByComplexAD(answer, integrand, variable string, params map[string]complex128,
	xs []float64) (cdVerdict, error) {
	pts := make([]complex128, 0, len(xs))
	for _, x := range xs {
		pts = append(pts, complex(x, 0))
	}
	return verifyByComplexADAt(answer, integrand, variable, params, pts)
}

// verifyByComplexADAt is verifyByComplexAD with sample points given as full complex numbers.
//
// WHY IT EXISTS. A sample on the real axis can put an inner sqrt EXACTLY on its branch cut, where
// the principal value is discontinuous and which side you land on is decided by the sign of a
// rounding-level imaginary part. Measured on (4-5*sec(x)^2)^(3/2):
//
//	tan(x)^2            x=+0.7 -> 0.70944971586+0i          x=-0.7 -> 0.70944971586-1.7e-16i
//	(-5)*tan(x)^2-1     x=+0.7 -> -4.5472485793-0i          x=-0.7 -> -4.5472485793+8.7e-16i
//	sqrt(...)           x=+0.7 -> -2.1324278603i            x=-0.7 -> +2.1324278603i
//
// The 1e-16 arises because tan(x) < 0 routes tan(x)^2 through exp(2*log(u)) with u negative, while
// tan(x) > 0 stays exactly real; the radicand then carries a negative zero on one side and a tiny
// positive imaginary part on the other. The answer consequently appears to differentiate to -f on
// one half-line and +f on the other, which reads exactly like a sign error in the answer but is an
// artifact of where the samples sit (Ferratica-qte3).
//
// Giving x a small imaginary part moves every such radicand off the negative real axis, so the
// branch is chosen continuously and the comparison measures the answer rather than the sampling.
func verifyByComplexADAt(answer, integrand, variable string, params map[string]complex128,
	xs []complex128) (cdVerdict, error) {
	return verifyByComplexADAtMode(answer, integrand, variable, params, xs, false)
}

// verifyByComplexADAtRealAxis is verifyByComplexADAt for REAL sample points (the imaginary part of
// every x must be 0), evaluated with the project's semantics for a real variable and real parameters:
// principal values, a branch cut read from above (cdRealAxisKey). Where verifyByComplexADAt moves the
// sample off the axis, this one stays ON it, because a function that is wrong only on the real line (an
// integrand sqrt(1/x) against an answer 2*sqrt(x), which differentiates to -sqrt(1/x) for x < 0)
// is wrong where the user evaluates it (Ferratica-k0co7). Every radicand that is a real
// number is then EXACTLY real, so the side of its cut is not decided by a rounding-level imaginary
// part or a negative zero: cdSnapRealAxis reads those from above.
func verifyByComplexADAtRealAxis(answer, integrand, variable string, params map[string]complex128,
	xs []complex128) (cdVerdict, error) {
	for _, x := range xs {
		if imag(x) != 0 {
			return cdVerdict{}, fmt.Errorf("real-axis sample %v is not real", x)
		}
	}
	return verifyByComplexADAtMode(answer, integrand, variable, params, xs, true)
}

func verifyByComplexADAtMode(answer, integrand, variable string, params map[string]complex128,
	xs []complex128, realAxis bool) (cdVerdict, error) {
	aast, errs := parser.Parse(answer)
	if len(errs) > 0 || aast == nil {
		return cdVerdict{}, fmt.Errorf("answer did not parse: %v", errs)
	}
	iast, errs2 := parser.Parse(integrand)
	if len(errs2) > 0 || iast == nil {
		return cdVerdict{}, fmt.Errorf("integrand did not parse: %v", errs2)
	}
	out := cdVerdict{}
	for _, x := range xs {
		env := map[string]complex128{}
		for k, v := range params {
			env[k] = v
		}
		// The lower-cased alias is added only where it names no other parameter, so a case-distinct
		// pair (A, a) keeps two values (cdEval looks names up exactly first).
		for k, v := range params {
			lk := strings.ToLower(k)
			if _, taken := env[lk]; !taken {
				env[lk] = v
			}
		}
		env[strings.ToLower(variable)] = x
		env[cdTinyConstantsKey] = 0
		if realAxis {
			env[cdRealAxisKey] = 0
			env[strings.ToLower(variable)] = cdSnapRealAxis(x)
		}

		got, err := cdEval(aast, variable, env)
		if err != nil {
			out.answerUndefined++
			if _, ierr := cdEval(iast, variable, env); ierr == nil {
				out.integrandDefined++
			} else {
				out.integrandUndefined++
			}
			out.excluded = append(out.excluded, fmt.Sprintf("x=%v: answer undefined (%v)", x, err))
			continue
		}
		want, err := cdEval(iast, variable, env)
		if err != nil {
			out.integrandUndefined++
			out.excluded = append(out.excluded, fmt.Sprintf("x=%v: integrand undefined (%v)", x, err))
			continue
		}
		// An overflow has no value to compare: Inf-Inf is NaN, and a NaN error is below any bound, so
		// exp(10000*x)/9999 for exp(10000*x) would count as an exact match.
		if cmplx.IsNaN(got.d) || cmplx.IsInf(got.d) || cmplx.IsNaN(want.v) || cmplx.IsInf(want.v) {
			out.excluded = append(out.excluded, fmt.Sprintf("x=%v: value not finite", x))
			continue
		}
		den := cmplx.Abs(want.v)
		// A real value against a zero is measured against 1, and refutes: a component's integrand vanishes
		// off its region, and a merged-radical answer's derivative does not. Two TINY values are compared
		// relatively: x^100*Gamma(2, a*x) is near 1e-30 at these points, so measured against 1 anything
		// passes, an 11/10 copy of the answer included. Two values within the rounding of a sum of terms
		// of order 1 may be a zero (log(x^2)-2*log(x) is 0 or a rounding error of it) or tiny; such a sample
		// counts, and is marked, so that the caller looks where the integrand is not tiny. Tiny values that
		// disagree relatively and are not that close say nothing: neither a pass nor a refutation.
		if den < cdTinyIntegrandScale {
			scale := math.Max(den, cmplx.Abs(got.d))
			diff := cmplx.Abs(got.d - want.v)
			switch {
			case scale >= cdTinyIntegrandScale:
				den = 1
			case scale == 0 || diff < cdRoundingZero:
				den = 1
				out.tiny++
			case diff/scale >= 1e-6:
				out.excluded = append(out.excluded, fmt.Sprintf("x=%v: values below the resolution of a relative check", x))
				continue
			default:
				den = scale
			}
		}
		rel := cmplx.Abs(got.d-want.v) / den
		if out.checked == 0 || rel < out.best {
			out.best = rel
		}
		if rel > out.worst {
			out.worst = rel
		}
		out.checked++
	}
	return out, nil
}

// hypergeometricVerifyParamSets are the two parameter assignments used by
// verifyHypergeometricAnswerByComplexAD, applied in sorted-name order. They mix negative and
// positive values on purpose: a radical of a symbolic parameter has no sign, and an answer that is
// right for positive parameters can be wrong for negative ones (Ferratica-5bsf: the plain
// A^p prefactor was off by a cube root of unity exactly when A < 0).
var hypergeometricVerifyParamSets = [2][]float64{
	{2, -3, 1.5, 0.7, 1.3, -0.4, 0.9, -1.1},
	{-1.3, 0.8, -0.9, -2.1, 0.6, 1.7, -0.5, 1.2},
}

// hypergeometricVerifyParamSetsWide extends the two sets above to twelve parameters, for the answers of the
// logarithm families whose integrands carry ten (a, b, c, d, e, f, g, h, p, q).
var hypergeometricVerifyParamSetsWide = [2][]float64{
	{2, -3, 1.5, 0.7, 1.3, -0.4, 0.9, -1.1, 1.1, -0.8, 0.6, -1.4},
	{-1.3, 0.8, -0.9, -2.1, 0.6, 1.7, -0.5, 1.2, -0.7, 1.4, -1.2, 0.9},
}

// hypergeometricVerifyPoints are the sample values of the integration variable. They are OFF the
// real axis on purpose: real samples land on square-root and 2F1/F1 branch cuts (see
// verifyByComplexADAt), where which side is chosen is decided by rounding.
var hypergeometricVerifyPoints = []complex128{
	complex(0.3, 0.1), complex(-0.4, 0.1), complex(0.5, -0.2), complex(0.2, 0.35),
	complex(0.7, -0.1), complex(-0.6, -0.15), complex(0.45, 0.05), complex(-0.25, -0.3),
}

// hypergeometricFarPoints are the samples for an integrand too small to compare at
// hypergeometricVerifyPoints, such as x^100: |x| above 1 gives it a size.
var hypergeometricFarPoints = []complex128{
	complex(1.7, 0.6), complex(-1.9, 0.5), complex(2.3, -0.8), complex(-1.4, -1.1), complex(1.2, 1.3),
}

// hypergeometricMaxFreeParams bounds the parameters a pair may carry before the check is skipped: a cost
// guard on the evaluation, not mathematics (sixty-four parameters is far beyond any corpus row).
const hypergeometricMaxFreeParams = 64

// hypergeometricExtraParamValue is the value of the i-th sorted parameter in set k beyond the tables above:
// a fixed generic real in [0.35, 2.35] of alternating sign, from the golden-ratio sequence, so that a pair with
// any number of parameters is decided the same way on every run. The thirteen-parameter Ei candidate for
// log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/(x*log(i*(j*(h*x)^t)^u)) (RUBI 3.2.2) was skipped here and went on to the
// exact differentiation, which allocated 1.2 TB in the field builder over those parameters.
func hypergeometricExtraParamValue(set, i int) float64 {
	const phi = 0.6180339887498949
	v := math.Mod(phi*float64(i+1)+0.5*float64(set)+0.123, 1)
	value := 0.35 + 2.0*v
	if (i+set)%2 == 1 {
		value = -value
	}
	return value
}

// hypergeometricFreeParams returns the sorted free parameters of the pair (every symbol except the
// variable, pi, e and i) and their parameter assignments, one per hypergeometricVerifyParamSets row;
// parameter-free inputs get a single empty assignment. The tables give the first twelve values of each
// set and hypergeometricExtraParamValue the rest; ok is false only above hypergeometricMaxFreeParams.
func hypergeometricFreeParams(variable string, exprs ...ast.Expr) (names []string, sets []map[string]complex128, ok bool) {
	// Names are kept case-exactly: cdEval binds A and a separately (Ferratica-mdz9k), so a
	// case-distinct pair is two parameters with two distinct values, not a degenerate binding.
	seen := map[string]bool{}
	for _, e := range exprs {
		for _, name := range collectFreeParams(e, variable) {
			seen[name] = true
		}
	}
	for name := range seen {
		names = append(names, name)
	}
	sort.Strings(names)
	if len(names) > hypergeometricMaxFreeParams {
		return nil, nil, false
	}
	valueSets := hypergeometricVerifyParamSets[:]
	if len(names) > len(hypergeometricVerifyParamSets[0]) {
		// Beyond eight parameters: the same two sets, extended (the first eight values are unchanged).
		valueSets = hypergeometricVerifyParamSetsWide[:]
	}
	if len(names) == 0 {
		return nil, []map[string]complex128{{}}, true
	}
	for k, vals := range valueSets {
		set := map[string]complex128{}
		for i, name := range names {
			if i < len(vals) {
				set[name] = complex(vals[i], 0)
			} else {
				set[name] = complex(hypergeometricExtraParamValue(k, i), 0)
			}
		}
		sets = append(sets, set)
	}
	// A symbolic order of psi^(n) is an integer (polygamma_order_binding.go, Ferratica-at9jm.3).
	return names, bindPolyGammaOrdersToIntegers(variable, exprs, sets), true
}

// verifyHypergeometricAnswerByComplexAD certifies (or refutes) d/dx answer = integrand for answers
// built from Hypergeometric2F1 / AppellF1 by forward-mode complex AD (cdEval), the branch-aware
// check the symbolic verifier cannot do: a principal-branch prefactor such as A^p differs from the
// correct one by a locally constant unit that only a complex evaluation can see
// (Corless-Jeffrey 1996, Thm 1 p.30; Ferratica-5bsf, -swnq).
//
// Every parameter set (hypergeometricVerifyParamSets) is checked at hypergeometricVerifyPoints.
// The result is a certificate (Valid, not Skipped) only when every set has at least 5 evaluated
// points and worst relative error < 1e-8. A set with at least one evaluated point and worst error
// >= 1e-6 is a decisive refutation (Valid=false). Anything in between -- too many excluded points,
// or a borderline error -- is Skipped: insufficient evidence, never a pass.
func verifyHypergeometricAnswerByComplexAD(integrand, answer, variable string) *VerificationResult {
	skip := func(why string) *VerificationResult {
		return newSkipped("skipped: " + why)
	}
	// A root sum over a quadratic is two explicit logarithms; any other root sum is expanded NUMERICALLY per
	// parameter set below (its roots recovered and validated at 256 bits by rsRecoverRoots), so that an answer
	// mixing a root sum with a special function, Σ_{z: P(z) = 0} c*log(v) + AppellF1(...) for the pieces of
	// 1/(a*c+b*c*x^3+d*sqrt(a+b*x^3)) (RUBI 1.3.2, batch 09), can be checked at all: the rendered sweep has
	// no Appell F1 and this evaluator had no root sums.
	var rsTemplate string
	var rsBlocks []numericRootSumBlock
	if answerHasRootSum(answer) {
		if explicit, ok := expandQuadraticRootSums(answer); ok {
			answer = explicit
		} else {
			tmpl, blocks, err := extractNumericRootSums(answer)
			if err != nil || len(blocks) == 0 {
				return skip("root sum did not extract for complex-AD verification")
			}
			rsTemplate, rsBlocks = tmpl, blocks
		}
	}
	ia, errs := parser.Parse(integrand)
	if len(errs) > 0 || ia == nil {
		return skip("integrand did not parse for complex-AD verification")
	}
	var aa ast.Expr
	paramExprs := []ast.Expr{ia}
	if rsBlocks == nil {
		aa, errs = parser.Parse(answer)
		if len(errs) > 0 || aa == nil {
			return skip("answer did not parse for complex-AD verification")
		}
		// An answer that divides by an expression that is identically 0 has no value anywhere, yet it can pass every
		// sample below: rounding leaves 1e-77 in place of the 0, and (Pi(n+h) - Pi(n-h))/(2*h) with h of that size is
		// a difference quotient that converges to a derivative of Pi in n. The even-quartic reparametrization's
		// answer for sqrt(a+c*x^4)/((d+e*x^2)^2) was certified that way at 256 bits (casbench H 268).
		if why := answerDividesByIdenticalZero(aa); why != "" {
			return newRefuted(fmt.Errorf("the answer is undefined everywhere: %s", why), undefinedAnswerWitness+why)
		}
		paramExprs = append(paramExprs, aa)
	} else {
		// The parameters of the blocks, with the block variable bound away.
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		for _, b := range rsBlocks {
			for _, part := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
				if part != nil {
					paramExprs = append(paramExprs, substituteSymbolAST(cloneExprAST(part), b.zVar, one))
				}
			}
		}
		if rest := mustParseOrNil(strings.ReplaceAll(rsTemplate, "%s", "0")); rest != nil {
			paramExprs = append(paramExprs, rest)
		}
	}
	names, sets, ok := hypergeometricFreeParams(variable, paramExprs...)
	if !ok {
		return skip(fmt.Sprintf("more than %d free parameters", hypergeometricMaxFreeParams))
	}
	const requiredChecked = 5
	worstAll := 0.0
	minChecked := len(hypergeometricVerifyPoints)
	var notes []string
	certified := true
	refined := false
	var resampled []string
	for si, params := range sets {
		answer, aa := answer, aa
		if rsBlocks != nil {
			expanded, ok := expandRootSumsNumerically(rsTemplate, rsBlocks, params, variable)
			if !ok {
				return skip("the roots of a root-sum block could not be recovered at a parameter set")
			}
			answer = expanded
			if aa = mustParseOrNil(expanded); aa == nil {
				return skip("the numerically expanded root sum did not parse")
			}
		}
		verdict, err := verifyByComplexADAt(answer, integrand, variable, params, hypergeometricVerifyPoints)
		if err != nil {
			return skip(err.Error())
		}
		// A parameter set can sit exactly on a degenerate value of the ANSWER (m = -3 makes the F1
		// parameter gamma = m+2 a nonpositive integer, NIST 16.13.1 requires gamma not in {0,-1,-2,...}),
		// so that the answer is undefined at every sample point while the integrand is defined at some.
		// Only then is the set re-sampled, at a deterministic generic set (every parameter moved by 0.2
		// to 0.4, distinct per parameter and per retry), which must certify like any other set with the
		// same sample count and tolerance. A set on which the INTEGRAND is undefined at every sample is
		// degenerate for the problem itself (k = -3 in x^(m+3)/((k+3)*(1+c^2*x^2)), the second value of
		// every set landing on a pole of the parameters; RUBI batch 25) and is re-sampled the same way: it
		// carries no evidence either way, and the moved set must certify. A set on which only some samples
		// are excluded is handled exactly as before.
		for retry := 1; retry <= complexADDegenerateSetRetries && verdict.checked == 0 &&
			((verdict.answerUndefined == len(hypergeometricVerifyPoints) && verdict.integrandDefined > 0) ||
				verdict.integrandUndefined == len(hypergeometricVerifyPoints)); retry++ {
			moved := perturbedParamSet(params, retry)
			v2, err2 := verifyByComplexADAt(answer, integrand, variable, moved, hypergeometricVerifyPoints)
			if err2 != nil {
				break
			}
			if v2.checked > 0 {
				verdict = v2
				resampled = append(resampled, fmt.Sprintf("set %d re-sampled (no sample evaluated on %s: degenerate parameter set) at %s",
					si+1, formatParamSet(params), formatParamSet(moved)))
				params = moved
			}
		}
		// Algebraic-pole Si/Ci sums may cancel large complex terms
		// (Ferratica-p7n1z), and sqrt(u-K)^5 in (b*cosh(x)+c*sinh(x)+K)^(5/2)
		// reaches 2.88e-06 in float64 and 1.96e-15 at 256 bits (RUBI 6.7.1). Resolve a
		// small float64 residual by evaluating the SAME points and parameter
		// assignment with the existing 256-bit analytic differentiator. Tolerances
		// and the required sample count stay unchanged, and only a 256-bit pass
		// replaces the float64 verdict, so a genuine error is still refuted. A residual
		// of 1e-2 or more (the 11/10 control is about 0.1) skips the recheck, unless the residuals of the
		// set are SPREAD: a sample agreeing below complexADSpreadRecheckBest next to one that disagrees is
		// the signature of cancellation, not of a wrong answer, whose error has one size at every sample.
		// (g*cos)^(3/2)*(c-c*sin)^(7/2)/(a+a*sin)^(5/2) against its 2F1 chart answer has float64 residuals
		// from 2.2e-08 to 1.3e-02 on one parameter set, where e+f*x passes near the order-15/4 zero at
		// sin = 1, and at most 1.2e-63 at 256 bits (RUBI 4.1.2.2, batch 22; the 9/2 row: 1.0e-06 to 3.81).
		// The rule only chooses which sets are worth the 256-bit evaluation; acceptance is still the
		// 256-bit residual below 1e-8 at every sample.
		if verdict.checked >= requiredChecked && verdict.worst >= 1e-8 &&
			(verdict.worst < complexADHighPrecisionRecheckBelow || verdict.best < complexADSpreadRecheckBest) {
			if high := verifyComplexADAtHighPrecision(aa, ia, variable, params, hypergeometricVerifyPoints); high.checked >= requiredChecked && high.worst < 1e-8 {
				// A set that reached the recheck through its spread alone keeps its count of samples too
				// small to compare, so that the check at larger |x| below still runs for it (the 256-bit
				// verdict does not count them).
				spreadOnly, tiny := verdict.worst >= complexADHighPrecisionRecheckBelow, verdict.tiny
				verdict = high
				if spreadOnly {
					verdict.tiny = tiny
				}
				refined = true
			}
		}
		// Samples too small to compare leave the question to points where the integrand has a size.
		if verdict.tiny > 0 {
			far, farErr := verifyByComplexADAt(answer, integrand, variable, params, hypergeometricFarPoints)
			if farErr == nil && far.checked >= 1 && far.worst >= 1e-8 {
				if far.worst >= complexADHighPrecisionRecheckBelow {
					return newRefuted(
						fmt.Errorf("complex-AD derivative of the answer differs from the integrand at larger |x|: worst relative error %.3g on parameter set %d", far.worst, si+1),
						fmt.Sprintf("failed complex-AD verification at larger |x| on parameter set %d: worst relative error %.3g", si+1, far.worst))
				}
				if high := verifyComplexADAtHighPrecision(aa, ia, variable, params, hypergeometricFarPoints); high.checked < 1 || high.worst >= 1e-8 {
					return skip(fmt.Sprintf("complex-AD verification inconclusive at larger |x| (worst %.3g)", far.worst))
				}
			}
		}
		if verdict.worst > worstAll {
			worstAll = verdict.worst
		}
		if verdict.checked < minChecked {
			minChecked = verdict.checked
		}
		if verdict.checked >= 1 && verdict.worst >= 1e-6 {
			return newRefuted(
				fmt.Errorf("complex-AD derivative of the answer differs from the integrand: worst relative error %.3g on parameter set %d of %d (%d points checked)",
					verdict.worst, si+1, len(sets), verdict.checked),
				fmt.Sprintf("failed complex-AD verification on parameter set %d (params %v): worst relative error %.3g", si+1, names, verdict.worst))
		}
		if verdict.checked < requiredChecked || verdict.worst >= 1e-8 {
			certified = false
			notes = append(notes, fmt.Sprintf("set %d: %d points checked, worst %.3g, excluded %v",
				si+1, verdict.checked, verdict.worst, verdict.excluded))
		}
	}
	if !certified {
		return skip(fmt.Sprintf("complex-AD verification inconclusive (%s)", strings.Join(notes, "; ")))
	}
	precision := ""
	if refined {
		precision = "; inconclusive float64 samples resolved at 256-bit precision"
	}
	if len(resampled) > 0 {
		precision += "; " + strings.Join(resampled, "; ")
	}
	return newVerified(fmt.Sprintf("✓ verified by branch-aware complex AD: at least %d of %d sample points evaluated on each of %d parameter set(s) (params %v), worst relative error %.3g%s",
		minChecked, len(hypergeometricVerifyPoints), len(sets), names, worstAll, precision))
}

// complexADDegenerateSetRetries bounds the re-samplings of a parameter set on which the answer is
// undefined at every sample point.
const complexADDegenerateSetRetries = 2

// perturbedParamSet shifts every parameter by a fixed generic offset in [0.2, 0.4) plus 0.17 per
// extra retry (distinct per parameter, from the golden-ratio sequence, deterministic), so the moved set
// is not near the degenerate value it replaces.
func perturbedParamSet(params map[string]complex128, retry int) map[string]complex128 {
	names := make([]string, 0, len(params))
	for name := range params {
		names = append(names, name)
	}
	sort.Strings(names)
	out := make(map[string]complex128, len(params))
	for i, name := range names {
		shift := 0.2 + 0.2*math.Mod(0.6180339887498949*float64(i+1)*float64(retry)+0.31, 1) + 0.17*float64(retry-1)
		out[name] = params[name] + complex(shift, 0)
	}
	return out
}

// formatParamSet prints a parameter set in sorted order.
func formatParamSet(params map[string]complex128) string {
	names := make([]string, 0, len(params))
	for name := range params {
		names = append(names, name)
	}
	sort.Strings(names)
	parts := make([]string, len(names))
	for i, name := range names {
		parts[i] = fmt.Sprintf("%s=%.4g", name, real(params[name]))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

// expandQuadraticRootSums writes every Sigma over a quadratic A*z^2 + L*z + B as the two terms at
// z = (-L +- sqrt(L^2-4*A*B))/(2*A), both roots being taken, which is the same sum whichever root the
// square root names. ok=false when a block is of another degree.
func expandQuadraticRootSums(answer string) (string, bool) {
	return expandRootSums(answer, quadraticRootSumRoots)
}

// quadraticRootSumRoots lists both roots of a block whose polynomial has degree 2 in z. Its coefficients are read off the
// derivatives at z = 0, so they may be any expressions (sqrt(2), i, log(2)).
func quadraticRootSumRoots(block numericRootSumBlock) ([]ast.Expr, bool) {
	first, ok := sfbpParse(computeDerivative(block.rootPoly, block.zVar))
	if !ok {
		return nil, false
	}
	second, ok := sfbpParse(computeDerivative(first, block.zVar))
	if !ok || containsVariable(second, block.zVar) || sfbpIsZero(second) {
		return nil, false
	}
	return quadraticRootExprs(
		ast.NewDiv(second, ast.NewNumberLiteral(big.NewRat(2, 1))),
		substituteSymbolAST(cloneExprAST(first), block.zVar, sfbpZero()),
		substituteSymbolAST(cloneExprAST(block.rootPoly), block.zVar, sfbpZero())), true
}

// quadraticRootExprs is (-l +- sqrt(l^2-4*a*b))/(2*a), the roots of a*z^2 + l*z + b.
func quadraticRootExprs(a, l, b ast.Expr) []ast.Expr {
	disc := ast.NewCall("sqrt", ast.NewSub(ast.NewPower(cloneExprAST(l), ast.NewNumberLiteral(big.NewRat(2, 1))),
		ast.NewMul(ast.NewNumberLiteral(big.NewRat(4, 1)), ast.NewMul(cloneExprAST(a), b))))
	two := ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(a))
	root := func(sign int64) ast.Expr {
		return ast.NewDiv(ast.NewAdd(sfbpNegate(cloneExprAST(l)), ast.NewMul(ast.NewNumberLiteral(big.NewRat(sign, 1)), cloneExprAST(disc))), cloneExprAST(two))
	}
	return []ast.Expr{root(1), root(-1)}
}

// expandRootSums writes every Sigma of the answer as the sum of its terms at the roots rootsOf lists; ok = false when
// rootsOf declines a block.
func expandRootSums(answer string, rootsOf func(numericRootSumBlock) ([]ast.Expr, bool)) (string, bool) {
	out, blocks, err := extractNumericRootSums(answer)
	if err != nil || len(blocks) == 0 {
		return "", false
	}
	for _, block := range blocks {
		roots, ok := rootsOf(block)
		if !ok {
			return "", false
		}
		terms := make([]string, len(roots))
		for i, r := range roots {
			coeff := substituteSymbolAST(cloneExprAST(block.coeff), block.zVar, r)
			arg := substituteSymbolAST(cloneExprAST(block.arg), block.zVar, r)
			terms[i] = "(" + sfbpKey(coeff) + ")*log(" + sfbpKey(arg) + ")"
		}
		out = strings.Replace(out, "%s", "("+strings.Join(terms, " + ")+")", 1)
	}
	return out, true
}

// cdTinyIntegrandScale is the size below which verifyByComplexADAt treats an integrand value as tiny, and
// cdRoundingZero the difference below which two tiny values are a rounding zero.
const (
	cdTinyIntegrandScale = 1e-12
	cdRoundingZero       = 1e-15
)

// complexADHighPrecisionRecheckBelow bounds the float64 residuals worth rechecking at 256 bits.
const complexADHighPrecisionRecheckBelow = 1e-2

// complexADSpreadRecheckBest: a parameter set whose best sample agrees below this is rechecked at 256 bits
// whatever its worst residual (see verifyHypergeometricAnswerByComplexAD).
const complexADSpreadRecheckBest = 1e-5

func verifyComplexADAtHighPrecision(answer, integrand ast.Expr, variable string, params map[string]complex128, points []complex128) cdVerdict {
	return verifyComplexADAtHighPrecisionMode(answer, integrand, variable, params, points, false)
}

// verifyComplexADAtHighPrecisionRealAxis is verifyComplexADAtHighPrecision at REAL points with the parameter
// sets of the real-axis gate, read as verifyByComplexADAtRealAxis reads them: principal values, an argument that is real up to rounding
// taken on its cut from above (rsBigEnv.realAxis). A point that is not real is excluded.
func verifyComplexADAtHighPrecisionRealAxis(answer, integrand ast.Expr, variable string, params map[string]complex128, points []complex128) cdVerdict {
	return verifyComplexADAtHighPrecisionMode(answer, integrand, variable, params, points, true)
}

func verifyComplexADAtHighPrecisionMode(answer, integrand ast.Expr, variable string, params map[string]complex128, points []complex128, realAxis bool) cdVerdict {
	// cdEval and this evaluator use the same principal cube-root reading.
	answer = rsCubeRootsAsPowers(answer)
	integrand = rsCubeRootsAsPowers(integrand)
	out := cdVerdict{}
	for _, x := range points {
		residual, sensitivity, excluded := complexADHighPrecisionSample(answer, integrand, variable, params, x, realAxis)
		if excluded != "" {
			out.excluded = append(out.excluded, fmt.Sprintf("x=%v: %s", x, excluded))
			continue
		}
		relative := residual + sensitivity
		out.checked++
		if relative > out.worst {
			out.worst = relative
		}
	}
	return out
}

// complexADHighPrecisionSample is one sample of verifyComplexADAtHighPrecisionMode: the relative 256-bit
// residual |F'(x) - f(x)| / scale, and separately the bound on what the lifted values can contribute to
// it. A nonempty excluded says why the sample has no residual. The caller must already have applied
// rsCubeRootsAsPowers to both expressions.
//
// The two numbers are returned apart because they mean different things. Some primitive VALUES (Si/Ci,
// inverse trig, the hyperbolic functions) are lifted from complex128; their analytic derivative factors
// are exact here. A residual the sensitivity bound can explain says the sample is ill-conditioned (the
// answer cancels below the lift's 1e-14), not that the answer is wrong; a residual it cannot explain is a
// disagreement at 256 bits.
func complexADHighPrecisionSample(answer, integrand ast.Expr, variable string, params map[string]complex128, x complex128, realAxis bool) (residual, sensitivity float64, excluded string) {
	// One memo per sample: the plain pass and the two jittered ones ask for the same F1 values.
	memo := newBigKernelMemo()
	if realAxis && imag(x) != 0 {
		return 0, 0, "not a real point"
	}
	difference, denominator, ok := rsBigDiffExtMemo(answer, integrand, params, variable, x, 0, 0, memo, realAxis)
	if !ok {
		return 0, 0, "256-bit evaluation unavailable"
	}
	if denominator.Cmp(rsBFloat().SetFloat64(1e-12)) < 0 {
		denominator = rsBFloat().SetInt64(1)
	}
	relative, _ := rsBFloat().Quo(rsBigAbs(difference), denominator).Float64()
	if math.IsNaN(relative) || math.IsInf(relative, 0) {
		return 0, 0, "nonfinite 256-bit residual"
	}
	// Account for the same lift sensitivity as the rendered verifier, so amplified rounding in a
	// variable coefficient cannot certify.
	response := 0.0
	for _, pattern := range []int{1, 2} {
		perturbed, _, valid := rsBigDiffExtMemo(answer, integrand, params, variable, x, rsLiftJitter, pattern, memo, realAxis)
		if !valid {
			return 0, 0, "lifted-value sensitivity unavailable"
		}
		r, _ := rsBFloat().Quo(rsBigAbs(rsBigSub(perturbed, difference)), denominator).Float64()
		if r > response {
			response = r
		}
	}
	if math.IsNaN(response) || math.IsInf(response, 0) {
		return 0, 0, "lifted-value sensitivity unavailable"
	}
	return relative, response * (rsLiftErrBound / rsLiftJitter), ""
}

// ---------------------------------------------------------------------------------------------
// Sine and cosine integrals Si, Ci (Ferratica-mdz9k).
//
// Source: NIST Handbook of Mathematical Functions, Chapter 6 (in the repo as
// "CAS New Math Sources/Advanced special-function universe/NIST/NIST handbook of mathematical
// functions.md"): eq. 6.2.9 Si(z) = integral_0^z sin t / t dt, eq. 6.2.11 Ci(z) = gamma + ln z +
// integral_0^z (cos t - 1)/t dt (principal ln, so Ci has its cut on the negative real axis), and
// the power series
//
//	6.6.5  Si(z) = sum_{n>=0} (-1)^n z^(2n+1) / ((2n+1)! (2n+1))
//	6.6.6  Ci(z) = gamma + ln z + sum_{n>=1} (-1)^n z^(2n) / ((2n)! (2n))
//
// Both series converge for every z but their terms peak near e^|z|, so a 53-bit accumulator loses
// the sum to cancellation. They are summed in big.Float with ~1.5|z| extra bits (the same device
// as cmplxFresnelC), and |z| > cmplxSiCiMaxAbs is declared out of range rather than approximated.
// The bound was 30 until Ferratica-3pgle: Ci(5b/d (c+dx)) at the verifier's parameter sets
// reaches |z| ~ 40, and the series and the precision rule are exact for every |z| (the term count
// grows like |z|, see cmplxSiCiSeries); 400 keeps e^|Im z| inside float64 range.
// ---------------------------------------------------------------------------------------------

// cmplxSiCiMaxAbs is the largest |z| for which cmplxSi and cmplxCi evaluate.
const cmplxSiCiMaxAbs = 400.0

// cmplxGammaUpperMaxAbs is the largest |z| for which cmplxGammaUpper evaluates.
const cmplxGammaUpperMaxAbs = 30.0

// eulerGammaDigits is the Euler-Mascheroni constant gamma to 27 digits (OEIS A001620), beyond
// float64 precision, used only after the series sum has been rounded to complex128.
const eulerGammaDigits = 0.57721566490153286060651209

// cmplxSiCiSeries sums sum_{n>=lo} (-1)^n z^(2n+shift) / ((2n+shift)! (2n+shift)) with shift 1
// (Si, lo = 0) or 0 (Ci, lo = 1). The cap is max(200, 2|z| + 60) terms: the terms decrease past
// n ~ |z|/2 and the stopping test below ends the loop long before the cap (term 200 of the Ci series
// at |z| = 30 is 30^400/400! ~ 1e-278).
func cmplxSiCiSeries(z complex128, shift int64) complex128 {
	absZ := cmplx.Abs(z)
	prec := uint(80 + int(math.Ceil(1.5*absZ)))
	zc := cbigFromComplex(z, prec)
	z2 := cbigMul(zc, zc, prec)

	var term cbig
	if shift == 1 {
		term = zc // (-1)^0 z^1 / 1!
	} else {
		term = cbigFromComplex(1, prec) // (-1)^0 z^0 / 0!, then the n = 0 term is skipped below
	}
	sum := newCbig(prec)
	if shift == 1 {
		sum = cbigAdd(sum, term, prec) // divided by (2n+1) = 1
	}
	maxTerms := int64(200)
	if m := int64(2*absZ) + 60; m > maxTerms {
		maxTerms = m
	}
	for n := int64(1); n < maxTerms; n++ {
		// term_n / term_{n-1} = -z^2 / ((2n+shift-1)(2n+shift)) for the (-1)^n z^(2n+shift)/(2n+shift)! part.
		den := (2*n + shift - 1) * (2*n + shift)
		term = cbigMul(term, cbigScaleReal(z2, ratioBig(-1, den, prec), prec), prec)
		scaled := cbigScaleReal(term, ratioBig(1, 2*n+shift, prec), prec)
		sum = cbigAdd(sum, scaled, prec)
		// Past the peak of the terms (n > |z|/2) stop once a term cannot change the sum at float64
		// precision.
		if float64(n) > absZ/2+1 {
			at, _ := cbigAbs(scaled, prec).Float64()
			st, _ := cbigAbs(sum, prec).Float64()
			if at <= 1e-17*st || at < 1e-300 {
				break
			}
		}
	}
	return sum.toComplex128()
}

// cmplxSi evaluates the sine integral Si(z) (NIST 6.2.9, series 6.6.5). Entire; ok is false for
// |z| > cmplxSiCiMaxAbs.
func cmplxSi(z complex128) (complex128, bool) {
	if cmplx.Abs(z) > cmplxSiCiMaxAbs {
		return 0, false
	}
	if z == 0 {
		return 0, true
	}
	return cmplxSiCiSeries(z, 1), true
}

// cmplxCi evaluates the cosine integral Ci(z) on the principal branch (NIST 6.2.11, series 6.6.6).
// ok is false at z = 0 (logarithmic singularity) and for |z| > cmplxSiCiMaxAbs.
func cmplxCi(z complex128) (complex128, bool) {
	if cmplx.Abs(z) > cmplxSiCiMaxAbs || cmplx.Abs(z) < 1e-13 {
		return 0, false
	}
	return complex(eulerGammaDigits, 0) + cmplx.Log(z) + cmplxSiCiSeries(z, 0), true
}

// cmplxShi evaluates the hyperbolic sine integral Shi(z) (NIST 6.2.15). Integrating the sinh series
// termwise gives Shi(z) = sum_{n>=0} z^(2n+1)/((2n+1)! (2n+1)), which is -i times the Si series 6.6.5
// at iz, so it is summed by cmplxSiCiSeries(iz, 1). Entire; ok is false for |z| > cmplxSiCiMaxAbs.
func cmplxShi(z complex128) (complex128, bool) {
	if cmplx.Abs(z) > cmplxSiCiMaxAbs {
		return 0, false
	}
	if z == 0 {
		return 0, true
	}
	return -1i * cmplxSiCiSeries(1i*z, 1), true
}

// cmplxChi evaluates the hyperbolic cosine integral Chi(z) on the principal branch (NIST 6.2.16):
// Chi(z) = gamma + ln z + sum_{n>=1} z^(2n)/((2n)! (2n)), the sum being the Ci series 6.6.6 at iz
// (cmplxSiCiSeries(iz, 0)). The log is principal, so the cut is on the negative real axis, as for
// Ci. ok is false at z = 0 and for |z| > cmplxSiCiMaxAbs.
func cmplxChi(z complex128) (complex128, bool) {
	if cmplx.Abs(z) > cmplxSiCiMaxAbs || cmplx.Abs(z) < 1e-13 {
		return 0, false
	}
	return complex(eulerGammaDigits, 0) + cmplx.Log(z) + cmplxSiCiSeries(1i*z, 0), true
}

// cmplxSinhc is sinh(z)/z, equal to 1 at 0 (series 1 + z^2/6 + ... below 1e-12).
func cmplxSinhc(z complex128) complex128 {
	if cmplx.Abs(z) < 1e-12 {
		return 1
	}
	return cmplx.Sinh(z) / z
}

// cmplxEiMaxAbs bounds |z| for the float64 series of cmplxEi.
const cmplxEiMaxAbs = 40.0

// cmplxEi evaluates the exponential integral by the series of NIST Handbook 6.6.1,
// Ei(z) = gamma + log z + Sum_{n>=1} z^n/(n!*n), continued to complex z with the principal log (cut on
// the negative real axis). Only the derivative D Ei(z) = exp(z)/z (from 6.2.5) enters a complex-AD
// check of a linear Ei term; the value is required to be finite. ok is false at z = 0 and for
// |z| > cmplxEiMaxAbs (Ferratica-egnyy).
func cmplxEi(z complex128) (complex128, bool) {
	if cmplx.Abs(z) > cmplxEiMaxAbs && cmplx.Abs(z) < cmplxEiFarMaxAbs {
		if v, ok := cmplxEiFar(z); ok {
			return v, true
		}
	}
	if cmplx.Abs(z) > cmplxEiMaxAbs || cmplx.Abs(z) < 1e-13 {
		return 0, false
	}
	sum := complex(0, 0)
	term := complex(1, 0)
	for n := 1; n < 400; n++ {
		term *= z / complex(float64(n), 0)
		add := term / complex(float64(n), 0)
		sum += add
		if cmplx.Abs(add) < 1e-18*(1+cmplx.Abs(sum)) {
			break
		}
	}
	v := complex(eulerGammaDigits, 0) + cmplx.Log(z) + sum
	if cmplx.IsNaN(v) || cmplx.IsInf(v) {
		return 0, false
	}
	return v, true
}

// cmplxSinc is sin(z)/z, equal to 1 at 0 (series 1 - z^2/6 + ... below 1e-12).
func cmplxSinc(z complex128) complex128 {
	if cmplx.Abs(z) < 1e-12 {
		return 1
	}
	return cmplx.Sin(z) / z
}

// ---------------------------------------------------------------------------------------------
// Upper incomplete gamma function Gamma(s, z) (Ferratica-mdz9k).
//
// Source: NIST Handbook of Mathematical Functions, Chapter 8 (CAS New Math Sources/Advanced
// special-function universe/NIST/, section 8.2 onward). Principal values (z^s principal, 8.2(i)):
//
//	8.2.2  Gamma(a, z) = integral_z^inf t^(a-1) e^(-t) dt
//	8.2.3  gamma(a, z) + Gamma(a, z) = Gamma(a)                      (a not 0, -1, -2, ...)
//	8.7.3  Gamma(a, z) = Gamma(a) - sum_{k>=0} (-1)^k z^(a+k) / (k! (a+k))
//	8.8.13 d/dz Gamma(a, z) = -z^(a-1) e^(-z)
//	8.9.2  z^(-a) e^z Gamma(a, z) = (1/z)/(1+ ((1-a)/z)/(1+ (1/z)/(1+ ((2-a)/z)/(1+ (2/z)/(1+ ...)))))
//	       for |ph z| < pi
//
// The series 8.7.3 is summed in big.Float with ~1.5|z| extra bits (its terms peak near e^|z|, the same
// device as cmplxSi); Gamma(a) is math.Gamma. Subtracting leaves a relative error ~1e-16 e^(Re z) when
// Gamma(a, z) is exponentially smaller than Gamma(a), so for Re z > 6 the continued fraction 8.9.2 is
// used instead; it does not cancel. |z| > 30, z = 0, and a a nonpositive integer are out of range.
// ---------------------------------------------------------------------------------------------

// cmplxGammaCFThreshold is the Re z above which the continued fraction replaces the series.
const cmplxGammaCFThreshold = 6.0

// cmplxGammaSeriesLower returns gamma(s, z) = z^s * sum_{k>=0} (-z)^k / (k! (s+k)) (NIST 8.7.3 with
// 8.2.3), the lower incomplete gamma function on the principal branch.
func cmplxGammaSeriesLower(s float64, z complex128) complex128 {
	absZ := cmplx.Abs(z)
	prec := uint(80 + int(math.Ceil(1.5*absZ)))
	negZ := cbigFromComplex(-z, prec)
	sBig := new(big.Float).SetPrec(prec).SetFloat64(s)
	t := cbigFromComplex(1, prec) // (-z)^k / k!, k = 0
	denom := func(k int64) *big.Float {
		return new(big.Float).SetPrec(prec).Add(sBig, new(big.Float).SetPrec(prec).SetInt64(k))
	}
	scaleBy := func(c cbig, d *big.Float) cbig { // c / d
		q := new(big.Float).SetPrec(prec).Quo(big.NewFloat(1).SetPrec(prec), d)
		return cbigScaleReal(c, q, prec)
	}
	sum := scaleBy(t, denom(0))
	for k := int64(1); k < 400; k++ {
		t = cbigMul(t, negZ, prec)
		t = cbigScaleReal(t, ratioBig(1, k, prec), prec)
		term := scaleBy(t, denom(k))
		sum = cbigAdd(sum, term, prec)
		if float64(k) > absZ+1 {
			at, _ := cbigAbs(term, prec).Float64()
			st, _ := cbigAbs(sum, prec).Float64()
			if at <= 1e-18*st || at < 1e-300 {
				break
			}
		}
	}
	return cmplx.Pow(z, complex(s, 0)) * sum.toComplex128()
}

// cmplxGammaCF evaluates Gamma(s, z) by the continued fraction NIST 8.9.2, valid for |ph z| < pi and
// effective for Re z large; ok is false if it has not converged.
func cmplxGammaCF(s float64, z complex128) (complex128, bool) {
	w := 1 / z
	const depth = 300
	// partial numerators c_1 = w, c_{2k} = (k - s) w, c_{2k+1} = k w; f = c_1/(1+c_2/(1+c_3/(1+...)))
	c := func(n int) complex128 {
		k := n / 2
		if n == 1 {
			return w
		}
		if n%2 == 0 {
			return complex(float64(k)-s, 0) * w
		}
		return complex(float64(k), 0) * w
	}
	var tail complex128
	for n := depth; n >= 2; n-- {
		tail = c(n) / (1 + tail)
	}
	f := c(1) / (1 + tail)
	prev := complex128(0)
	{ // convergence check: the same fraction truncated at half depth
		for n := depth / 2; n >= 2; n-- {
			prev = c(n) / (1 + prev)
		}
		half := c(1) / (1 + prev)
		if cmplx.Abs(f-half) > 1e-13*cmplx.Abs(f) {
			return 0, false
		}
	}
	return cmplx.Pow(z, complex(s, 0)) * cmplx.Exp(-z) * f, true
}

// cmplxGammaUpper evaluates the upper incomplete gamma function Gamma(s, z) for real s and complex z
// on the principal branch; ok is false out of range (see the comment above).
func cmplxGammaUpper(s float64, z complex128) (complex128, bool) {
	if math.IsNaN(s) || math.IsInf(s, 0) || math.Abs(s) > 60 {
		return 0, false
	}
	if s <= 0 && math.Abs(s-math.Round(s)) < 1e-12 {
		return 0, false
	}
	if absZ := cmplx.Abs(z); absZ > cmplxGammaUpperMaxAbs || absZ < 1e-13 {
		return 0, false
	}
	if real(z) > cmplxGammaCFThreshold {
		return cmplxGammaCF(s, z)
	}
	return complex(math.Gamma(s), 0) - cmplxGammaSeriesLower(s, z), true
}

// cmplxEiFarMaxAbs bounds |z| for the two far-field evaluations of cmplxEiFar.
const cmplxEiFarMaxAbs = 600.0

// cmplxEiFar is Ei(z) for 40 < |z| < 600 where the float64 series of cmplxEi is still accurate or is replaced:
//   - Re z >= 0.9|z|: every term of NIST 6.6.1 is within a few degrees of positive, so the sum has no cancellation;
//   - otherwise: Ei(z) = -E_1(-z) + log z - log(-z) (the series 6.6.1 against NIST 6.6.2 with the principal log,
//     both continued off the cuts), by the continued fraction cmplxGammaCF(0, -z), which checks its own convergence
//     and fails (declines) near the negative real axis of -z.
//
// ok is false elsewhere, and the caller declines.
func cmplxEiFar(z complex128) (complex128, bool) {
	abs := cmplx.Abs(z)
	switch {
	case real(z) >= 0.9*abs:
		sum := complex(0, 0)
		term := complex(1, 0)
		for n := 1; n < 2000; n++ {
			term *= z / complex(float64(n), 0)
			add := term / complex(float64(n), 0)
			sum += add
			if cmplx.Abs(add) < 1e-18*cmplx.Abs(sum) {
				break
			}
		}
		v := complex(eulerGammaDigits, 0) + cmplx.Log(z) + sum
		return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
	default:
		e1, ok := cmplxGammaCF(0, -z)
		if !ok {
			return 0, false
		}
		return -e1 + cmplx.Log(z) - cmplx.Log(-z), true
	}
}

// expandRootSumsNumerically writes every Σ block of the template as the explicit sum over its roots at the
// given parameter binding, the roots recovered and validated at 256 bits (rsRecoverRoots) and written as
// complex literals. ok=false when a block's roots cannot be recovered. The result is evaluation input,
// never display.
func expandRootSumsNumerically(template string, blocks []numericRootSumBlock, binding map[string]complex128, variable string) (string, bool) {
	out := template
	for _, block := range blocks {
		roots, _, ok := rsRecoverRoots(block, binding, variable)
		if !ok || len(roots) == 0 {
			return "", false
		}
		var terms []string
		for _, z := range roots {
			// Plain decimal digits, not exponent notation: "6.4e-203" once read as 6.4*e - 203 with
			// Euler's e. A component below 1e-15 of |z| is rounding noise of a real or imaginary root.
			re, im := real(z), imag(z)
			if math.Abs(im) <= 1e-15*cmplx.Abs(z) {
				im = 0
			}
			if math.Abs(re) <= 1e-15*cmplx.Abs(z) {
				re = 0
			}
			lit := mustParseOrNil("((" + strconv.FormatFloat(re, 'f', -1, 64) + ") + (" + strconv.FormatFloat(im, 'f', -1, 64) + ")*i)")
			if lit == nil {
				return "", false
			}
			coeff := substituteSymbolAST(cloneExprAST(block.coeff), block.zVar, lit)
			arg := substituteSymbolAST(cloneExprAST(block.arg), block.zVar, lit)
			terms = append(terms, "("+strings.TrimSpace(formatExpr(coeff))+")*log("+strings.TrimSpace(formatExpr(arg))+")")
		}
		out = strings.Replace(out, "%s", "("+strings.Join(terms, " + ")+")", 1)
	}
	return out, true
}
