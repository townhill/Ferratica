package polynomial

// Real-axis acceptance of an answer of the batch 26 family C routes (inverse_hyperbolic_exp_polylog.go,
// inverse_composition_affine_power.go, inverse_hyperbolic_algebraic_by_parts.go,
// inverse_hyperbolic_radical_chart.go, inverse_hyperbolic_log_polylog.go).
//
// THE STANDARD (user decision): the variable and the parameters are REAL, of either sign; functions take
// their principal values, on a cut the value of cdEval's conventions (sqrt and log closed on top, atanh on
// [1, inf) from below and on (-inf, -1] from above, acoth = atanh at the exact reciprocal). An
// antiderivative must have D(answer) = integrand at EVERY real x where both are defined, cut intervals
// included.
//
// The complex-point certificate (verifyHypergeometricAnswerByComplexAD) samples complex x at two parameter
// sets and cannot see an answer whose pieces sit on cuts for real x and take DIFFERENT sides of them
// there: off the axis every piece is analytic and the derivative is right on both sides, on the axis it is
// not (atanh(x*sqrt(e)/sqrt(d+e*x^2))/x at d < 0: an asinh of an imaginary argument on its cut beside a
// sqrt of a negative number on its own).
//
// THE GATE. Real parameter sets of both signs (a declared parameter named e is a parameter, not Euler's
// number) (two sets of magnitudes times sign patterns: all of them up
// to four parameters, otherwise all plus, all minus, alternating, and each single flip), at each a fixed set
// of real x, D(answer) against the integrand with verifyByComplexADAtRealAxis. A sample REFUTES when the
// mismatch on the axis exceeds ihRealAxisTol while the same comparison at x + i*eps or at x - i*eps is
// clean: a mismatch that both neighbours share is the conditioning of the float64 evaluation (or a defect
// that the complex-point certificate is responsible for), not a wrong side of a cut. A refuting sample below
// 1e-2 is confirmed at 256 bits on the axis first (ihRealAxisMismatchIsRounding): rounding can put the axis
// just above the bound and a neighbour just below it. A decline of the gate is "not handled", never a verdict.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"regexp"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ihRealAxisMaxNames bounds the parameters the gate samples; above it the gate declines. The work is
// 2*(n+3) parameter sets times len(ihRealAxisPoints) for n > 4 parameters (2*2^n sets up to four), so
// it grows linearly and the bound is a guard against runaway inputs, not a cost cliff. It was 10, which
// declined the RUBI 1.1.3.6 row (e*x)^m*(a+b*x^n)^p*(A+B*x^n)*(c+d*x^n)^q, whose Appell F1 answer has
// eleven parameters, and the family's own (g*x)^m*(a+b*x^n)^p*(c+d*x^n)^q*(e+f*x^n)^r has twelve
// (Ferratica-klbos).
const (
	ihRealAxisTol      = 1e-6
	ihRealAxisOffset   = 1e-6
	ihRealAxisMaxNames = 16
)

// ihRealAxisPoints: fixed real samples on both sides of 0 and of +-1, none of them a likely special value.
var ihRealAxisPoints = []float64{-2.913, -2.377, -1.741, -1.283, -0.917, -0.613, -0.341, -0.127,
	0.153, 0.389, 0.671, 0.883, 1.317, 1.693, 2.323, 2.857}

// ihSignPatterns lists the sign vectors for n parameters.
func ihSignPatterns(n int) [][]float64 {
	var out [][]float64
	if n <= 4 {
		for mask := 0; mask < 1<<n; mask++ {
			p := make([]float64, n)
			for i := range p {
				p[i] = 1
				if mask&(1<<i) != 0 {
					p[i] = -1
				}
			}
			out = append(out, p)
		}
		return out
	}
	fill := func(f func(i int) float64) {
		p := make([]float64, n)
		for i := range p {
			p[i] = f(i)
		}
		out = append(out, p)
	}
	fill(func(int) float64 { return 1 })
	fill(func(int) float64 { return -1 })
	fill(func(i int) float64 { return 1 - 2*float64(i%2) })
	for k := 0; k < n; k++ {
		k := k
		fill(func(i int) float64 {
			if i == k {
				return -1
			}
			return 1
		})
	}
	return out
}

// ihRootSymbol matches the symbols of the parameter-radical reparametrization
// (integrate_parameter_radical_reparam.go, freshParameterRadicalSymbol): pRootQ stands for p^(1/Q).
var ihRootSymbol = regexp.MustCompile(`^.+Root([2-9])$`)

// ihRealParamSets are the parameter sets of the gate for the sorted names: real values of both signs for a
// parameter, and for a root symbol pRootQ the principal Q-th roots of a positive and of a negative real p
// (m and m*exp(i*pi/Q)), since a real root symbol of negative sign is no value of p^(1/Q) at all.
func ihRealParamSets(names []string) []map[string]complex128 {
	if len(names) == 0 {
		return []map[string]complex128{{}}
	}
	var sets []map[string]complex128
	for set := 0; set < 2; set++ {
		for _, signs := range ihSignPatterns(len(names)) {
			env := map[string]complex128{}
			for i, name := range names {
				mag := 0.43 + 1.61*math.Mod(0.6180339887498949*float64(i+1)+0.37*float64(set)+0.11, 1)
				env[name] = complex(signs[i]*mag, 0)
				if m := ihRootSymbol.FindStringSubmatch(name); m != nil && signs[i] < 0 {
					q := float64(m[1][0] - '0')
					env[name] = cmplx.Rect(mag, math.Pi/q)
				}
			}
			sets = append(sets, env)
		}
	}
	return sets
}

// ihRealAxisAccept reports whether D(answer) = integrand holds on the real axis; see the file comment.
// The reason names the first refuting sample.
func ihRealAxisAccept(expr, answer, variable string, params []string) (bool, string) {
	iast, errs := parser.Parse(expr)
	if len(errs) > 0 || iast == nil {
		return false, "integrand did not parse"
	}
	// Root sums as in verifyHypergeometricAnswerByComplexAD: a quadratic one is two explicit logarithms, any
	// other is expanded numerically at each parameter set (roots recovered at 256 bits). The pieces of a
	// partial-fraction split carry the core's Σ log parts (integrate_inverse_call_partial_fractions.go).
	var rsTemplate string
	var rsBlocks []numericRootSumBlock
	if answerHasRootSum(answer) {
		if explicit, ok := expandQuadraticRootSums(answer); ok {
			answer = explicit
		} else {
			tmpl, blocks, err := extractNumericRootSums(answer)
			if err != nil || len(blocks) == 0 {
				return false, "root sum did not extract"
			}
			rsTemplate, rsBlocks = tmpl, blocks
		}
	}
	answerExprs := []ast.Expr{}
	if rsBlocks == nil {
		aast, errs := parser.Parse(answer)
		if len(errs) > 0 || aast == nil {
			return false, "answer did not parse"
		}
		answerExprs = append(answerExprs, aast)
	} else {
		parts, ok := rootSumParts(rsTemplate, rsBlocks)
		if !ok {
			return false, "answer did not parse"
		}
		answerExprs = parts
	}
	seen := map[string]bool{}
	for _, name := range collectFreeParams(iast, variable) {
		seen[name] = true
	}
	for _, aast := range answerExprs {
		for _, name := range collectFreeParams(aast, variable) {
			seen[name] = true
		}
	}
	// A declared parameter named like a constant of the evaluator (e) is a parameter here.
	for _, name := range params {
		if name != variable && (containsVariable(iast, name) || ihAnyContains(answerExprs, name)) {
			seen[name] = true
		}
	}
	names := make([]string, 0, len(seen))
	for name := range seen {
		names = append(names, name)
	}
	sort.Strings(names)
	if len(names) > ihRealAxisMaxNames {
		return false, "too many parameters for the real-axis gate"
	}
	checked := 0
	for _, env := range ihRealParamSets(names) {
		answer := answer
		if rsBlocks != nil {
			expanded, ok := expandRootSumsNumerically(rsTemplate, rsBlocks, env, variable)
			if !ok {
				continue // no roots at this set: not evaluable, as an undefined sample is
			}
			answer = expanded
		}
		for _, x := range ihRealAxisPoints {
			on, err := verifyByComplexADAtRealAxis(answer, expr, variable, env, []complex128{complex(x, 0)})
			if err != nil {
				return false, "real-axis check failed: " + err.Error()
			}
			if on.checked == 0 {
				continue
			}
			checked++
			if on.worst <= ihRealAxisTol {
				continue
			}
			for _, eps := range []float64{ihRealAxisOffset, -ihRealAxisOffset} {
				off, errOff := verifyByComplexADAt(answer, expr, variable, env, []complex128{complex(x, eps)})
				if errOff == nil && off.checked > 0 && off.worst <= ihRealAxisTol {
					if ihRealAxisMismatchIsRounding(answer, iast, variable, env, x) {
						break
					}
					return false, fmt.Sprintf("derivative disagrees on the real axis at x = %v, %s: residual %.3g on the axis, %.3g at x%+.0ei",
						x, formatParamSet(env), on.worst, off.worst, eps)
				}
			}
		}
	}
	if checked == 0 {
		return false, "no real-axis sample was evaluable"
	}
	return true, ""
}

// rootSumParts returns the expressions of an answer with root sums, the bound variables replaced by 1: together they hold
// the symbols of the answer.
func rootSumParts(template string, blocks []numericRootSumBlock) ([]ast.Expr, bool) {
	var parts []ast.Expr
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
			if part != nil {
				parts = append(parts, substituteSymbolAST(cloneExprAST(part), b.zVar, one))
			}
		}
	}
	rest := mustParseOrNil(strings.ReplaceAll(template, "%s", "0"))
	if rest == nil {
		return nil, false
	}
	return append(parts, rest), true
}

// ihRealAxisRoundingBound is the 256-bit residual below which a float64 mismatch on the axis is rounding: the
// bound of the 256-bit rechecks of verifyHypergeometricAnswerByComplexAD.
const ihRealAxisRoundingBound = 1e-8

// ihRealAxisMismatchIsRounding reports that a float64 mismatch on the axis is the rounding of the float64
// evaluation and not a wrong side of a cut: the SAME real point and parameter set, evaluated by the 256-bit
// analytic differentiator in its real-axis mode (verifyComplexADAtHighPrecisionRealAxis, the same reading of
// a cut), agree below the bound the complex-point certificate uses for its own 256-bit rechecks (1e-8)
// (Ferratica-7j1i5).
//
// WHY. The float64 comparison loses its digits where the answer's terms cancel: the 2F1 partial-fraction
// answer of 1/((d+e*x^n)*(a+b*x^n+c*x^(2*n))^3) has float64 residuals from 1e-9 to 9e-3 over the gate's
// samples, of the same size on the axis and at x +- i*eps, and of 1e-64 or less at 256 bits everywhere
// (RUBI 1.2.3.3 line 82, measured 2026-11-28). Where such a residual happens to be above ihRealAxisTol on the
// axis and below it at one neighbour (1.36e-06 against 9.04e-07) the rule above read a branch error, and since
// the term order of an answer varies from run to run, so did the verdict (line 56 of the same file).
//
// As in verifyHypergeometricAnswerByComplexAD, only a 256-bit PASS replaces the float64 verdict, and the bound
// of the gate is unchanged. A sample the 256-bit evaluator cannot reach keeps the float64 refutation.
//
// EVERY SIZE OF MISMATCH IS RECHECKED (Ferratica-c5vv0). The rule used to stop at residuals of 1e-2, but
// the size of a float64 residual does not tell rounding from a wrong side of a cut, and the 256-bit value does.
// The Gaussian in a logarithm is the case: exp(v)*erf(w) with |w| large multiplies a derivative that is exactly
// zero by a huge value, and on F^(f*(a+b*log(c*(d+e*x)^n))^2)*(d*g+e*g*x)^2 the axis reads 0.066 in float64, both
// neighbours 8e-15 and the 256-bit axis 1.9e-17. A wrong side of a cut is a difference of VALUES, which more bits
// do not remove: TestRealAxisGateStillRefutesLargeJumps.
func ihRealAxisMismatchIsRounding(answer string, integrand ast.Expr, variable string, env map[string]complex128, x float64) bool {
	aast, errs := parser.Parse(answer)
	if len(errs) > 0 || aast == nil {
		return false
	}
	high := verifyComplexADAtHighPrecisionRealAxis(aast, integrand, variable, env, []complex128{complex(x, 0)})
	return high.checked == 1 && high.worst < ihRealAxisRoundingBound
}

// ihAnyContains reports whether one of exprs contains the symbol name.
func ihAnyContains(exprs []ast.Expr, name string) bool {
	for _, e := range exprs {
		if containsVariable(e, name) {
			return true
		}
	}
	return false
}

// ihRouteParams are the declared parameters of a request, else the symbols of the integrand.
func ihRouteParams(opts *IntegrateOptions, parsed ast.Expr, variable string) []string {
	if opts != nil && len(opts.Params) > 0 {
		return append([]string(nil), opts.Params...)
	}
	return extractSymbolicParams(parsed, variable)
}
