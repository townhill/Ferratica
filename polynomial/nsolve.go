package polynomial

// Numeric roots of one equation in one unknown, for the nsolve command.
//
// VALUES. The function is evaluated by the 256-bit complex evaluator of evalf (AnswerEvaluator), so
// the functions and the branch conventions are evalf's. Each value is rounded to float64. A point is
// usable only if the value there is real.
//
// ARITHMETIC. The iterations run on float64 numbers: a root is reported as a float64, never with
// more digits. Because each value of f comes from the 256-bit evaluator, its sign next to a root is
// the sign of f and not of float64 rounding noise (a function without a 256-bit kernel is the
// exception: answer_numeric_eval.go, "WHAT IS NOT 256-BIT").
//
// WHAT IS ESTABLISHED. A root is printed only when one of these was observed, and otherwise the
// problem is declined with the reason:
//
//   - f evaluates to exactly zero there;
//   - f changes sign between two float64 numbers that bisection could not separate further, and
//     that sign change is not a pole or a jump (nsolveCrossesZero). For a continuous f this
//     locates a root to the last digit of float64;
//   - Newton's iteration stopped at a point where f does not change sign, and |f| there is below
//     nsolveTangentRatio times |f| at relative distance nsolveProbeRelative on both sides (a root
//     of even multiplicity). This is the weakest of the three: it shows that f comes that close
//     to zero, not that it reaches it.
//
// No test here is a proof about f between the points sampled.

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

const (
	// nsolveNewtonMaxIterations bounds the Newton steps taken from a starting value.
	nsolveNewtonMaxIterations = 200
	// nsolveNewtonMaxHalvings bounds the halvings of one Newton step in search of a smaller |f|.
	nsolveNewtonMaxHalvings = 60
	// nsolveBisectionMaxIterations: bisection between two float64 numbers ends within 2100 steps
	// (the exponent range plus the mantissa).
	nsolveBisectionMaxIterations = 2200
	// nsolveProbeRelative is the relative distance of the probes that tell a root from a pole, a
	// jump or a minimum above zero: the square root of the float64 rounding unit.
	nsolveProbeRelative = 1.5e-8
	// nsolveCrossingRatio: across a root the change of f over the final bracket is a tiny fraction
	// of its change over the probes; across a jump the two are equal, and across a pole the first
	// is the larger.
	nsolveCrossingRatio = 0.25
	// nsolveTangentRatio: see the file header.
	nsolveTangentRatio = 1e-10
	// nsolveSignSearchDoublings: after Newton stops, a sign change is looked for within
	// 2^nsolveSignSearchDoublings rounding units of the point.
	nsolveSignSearchDoublings = 26
)

// NSolveMethod names, as printed in "method".
const (
	NSolveMethodBisection  = "bisection"
	NSolveMethodNewton     = "newton"
	NSolveMethodNewtonFD   = "newton-finite-difference"
	NSolveMethodPolynomial = "polynomial-roots"
)

// NSolveRoot is one root: a float64 number, complex when Im is not zero.
type NSolveRoot struct {
	Re, Im float64
}

// NSolveResult is what NSolveString established.
type NSolveResult struct {
	Roots  []NSolveRoot
	Method string
	// Iterations counts the steps of the method; -1 for NSolveMethodPolynomial, which does not
	// count them.
	Iterations int
	// Residual is the largest |f| at the printed roots, f evaluated at 256 bits at the float64
	// number printed.
	Residual float64
	// residuals has |f| at each root, where there may be several (Assume).
	residuals map[NSolveRoot]float64
}

// NSolveOptions selects the problem: a starting value, an interval, or neither (every root of a
// polynomial). Start and the two ends of the interval are expressions with a real numeric value.
type NSolveOptions struct {
	Start       string
	IntervalLo  string
	IntervalHi  string
	HasStart    bool
	HasInterval bool
}

// addRoot appends one of several roots.
func (r *NSolveResult) addRoot(root NSolveRoot, residual float64) {
	if r.residuals == nil {
		r.residuals = map[NSolveRoot]float64{}
	}
	r.Roots, r.residuals[root] = append(r.Roots, root), residual
	r.Residual = math.Max(r.Residual, residual)
}

// ErrNumericInput marks an input NSolveString or NIntegrateString cannot read; any other error
// declines the problem.
var ErrNumericInput = errors.New("invalid input")

// numericRealFunc evaluates a real function of one real variable.
type numericRealFunc func(x float64) (float64, error)

// numericRealFunction compiles expr, a function of variable alone, for evaluation at real points by
// the evaluator of evalf. A point where the value is not real is an error of that point.
//
// evalf has no abs, sgn, floor or ceil. An expression that calls one of them is evaluated by the
// real float64 evaluator of the REPL's numerical methods instead (evalNumericExprFloat64), whose
// functions are the elementary real ones: its values carry float64 rounding, and a special function
// next to abs is then outside both evaluators.
func numericRealFunction(expr, variable string) (numericRealFunc, error) {
	if parsed, err := parseStandaloneExpr(expr); err == nil && callsFloat64OnlyFunction(parsed) {
		f, err := compileNumericFunction1D(expr, variable)
		if err != nil {
			return nil, err
		}
		return func(x float64) (float64, error) {
			v, err := f(x)
			if err == nil && (math.IsNaN(v) || math.IsInf(v, 0)) {
				return 0, fmt.Errorf("the value is not finite")
			}
			return v, err
		}, nil
	}
	ev, err := NewAnswerEvaluator(expr, variable)
	if err != nil {
		return nil, err
	}
	return realValuesOf(ev, variable), nil
}

// numericFunctionWithSteps is numericRealFunction for an expression with cases, or with max, min or
// heaviside.
func numericFunctionWithSteps(expr, variable string) (numericRealFunc, error) {
	ev, err := NewAnswerEvaluator(expr, variable)
	if err != nil {
		return nil, err
	}
	ev.EvaluateSteps()
	return realValuesOf(ev, variable), nil
}

func realValuesOf(ev *AnswerEvaluator, variable string) numericRealFunc {
	return func(x float64) (float64, error) {
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return 0, fmt.Errorf("the point is not finite")
		}
		v := ev.Eval(map[string]complex128{variable: complex(x, 0)})
		if v.Err != "" {
			return 0, errors.New(v.Err)
		}
		re, _ := v.Re.Float64()
		im, _ := v.Im.Float64()
		if math.IsInf(re, 0) || math.IsNaN(re) {
			return 0, fmt.Errorf("the value is not finite")
		}
		if math.Abs(im) > 1e-13*math.Max(1, math.Abs(re)) {
			return 0, fmt.Errorf("the value is not real")
		}
		return re, nil
	}
}

// callsFloat64OnlyFunction reports a call of a function that evalNumericExprFloat64 has and the
// evaluator of evalf has not.
func callsFloat64OnlyFunction(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return callsFloat64OnlyFunction(n.Expr)
	case *ast.BinaryExpr:
		return callsFloat64OnlyFunction(n.Left) || callsFloat64OnlyFunction(n.Right)
	case *ast.CallExpr:
		if n.Callee != nil {
			switch strings.ToLower(n.Callee.Name) {
			case "abs", "modulus", "sgn", "sign", "floor", "ceil", "ceiling":
				return true
			}
		}
		for _, a := range n.Args {
			if callsFloat64OnlyFunction(a) {
				return true
			}
		}
	}
	return false
}

// numericOnlySymbol checks that parsed has no symbol but variable and the constants, and names the
// first one it finds otherwise.
func numericOnlySymbol(parsed ast.Expr, variable string) (hasVariable bool, err error) {
	symbols := map[string]bool{}
	collectSymbolNames(parsed, symbols)
	for _, name := range sortedSymbolNames(symbols) {
		switch name {
		case variable, "e", "pi", "i", "I":
		default:
			return false, fmt.Errorf("%w: the symbol %s has no numeric value", ErrNumericInput, name)
		}
	}
	return symbols[variable], nil
}

// NumericRealConstantString is the float64 value of an expression without symbols, such as pi/2 or
// pi^(1/3), by the evaluator of evalf. The value must be real and finite.
func NumericRealConstantString(expr string) (float64, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return 0, err
	}
	const noVariable = "\x00none"
	if _, err := numericOnlySymbol(parsed, noVariable); err != nil {
		return 0, err
	}
	f, err := numericRealFunction(ast.Format(parsed), noVariable)
	if needsStepValues(parsed) {
		f, err = numericFunctionWithSteps(ast.Format(parsed), noVariable)
	}
	if err != nil {
		return 0, err
	}
	return f(0)
}

// nsolveEquationText returns the text of lhs - rhs for "lhs = rhs", or of the expression itself.
func nsolveEquationText(equation string) (string, error) {
	lhs, rhs, err := splitEquation(equation)
	if err != nil {
		return "", err
	}
	left, err := parseStandaloneExpr(lhs)
	if err != nil {
		return "", err
	}
	right, err := parseStandaloneExpr(rhs)
	if err != nil {
		return "", err
	}
	if lit, ok := right.(*ast.NumberLiteral); ok && lit.Value != nil && lit.Value.Sign() == 0 {
		return ast.Format(left), nil
	}
	return ast.Format(ast.NewSub(left, right)), nil
}

// NSolveString solves equation ("lhs = rhs", or an expression taken as = 0) for variable
// numerically. The equation must contain no symbol but the variable.
func NSolveString(equation, variable string, opts NSolveOptions) (*NSolveResult, error) {
	variable = strings.TrimSpace(variable)
	text, err := nsolveEquationText(equation)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrNumericInput, err)
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrNumericInput, err)
	}
	hasVariable, err := numericOnlySymbol(parsed, variable)
	if err != nil {
		return nil, err
	}
	if !hasVariable {
		return nil, fmt.Errorf("%w: the equation does not contain %s", ErrNumericInput, variable)
	}
	if opts.HasStart && opts.HasInterval {
		return nil, fmt.Errorf("%w: give a starting value or an interval, not both", ErrNumericInput)
	}
	if !opts.HasStart && !opts.HasInterval {
		if cases, ok := stepsAsCases(parsed, solveStepNames...); ok || holdsCases(parsed) {
			if !ok {
				cases = parsed
			}
			return nsolveCasesRoots(cases, variable)
		}
		return nsolvePolynomialRoots(parsed, text, variable)
	}
	evaluate := numericRealFunction
	if needsStepValues(parsed) {
		evaluate = numericFunctionWithSteps
	}
	f, err := evaluate(text, variable)
	if err != nil {
		return nil, err
	}
	if opts.HasInterval {
		lo, err := numericBoundValue("the interval end", opts.IntervalLo)
		if err != nil {
			return nil, err
		}
		hi, err := numericBoundValue("the interval end", opts.IntervalHi)
		if err != nil {
			return nil, err
		}
		if lo == hi {
			return nil, fmt.Errorf("%w: the interval is a single point", ErrNumericInput)
		}
		if lo > hi {
			lo, hi = hi, lo
		}
		return nsolveOnInterval(f, variable, lo, hi)
	}
	start, err := numericBoundValue("the starting value", opts.Start)
	if err != nil {
		return nil, err
	}
	// The derivative is the symbolic one where the differentiator and the evaluator both have it,
	// and a central difference otherwise.
	var df numericRealFunc
	if dText, err := DiffExprString(text, variable); err == nil {
		if compiled, err := evaluate(dText, variable); err == nil {
			df = compiled
		}
	}
	return nsolveFromStart(f, df, variable, start)
}

// numericBoundValue reads a starting value or a bound: an expression without symbols whose value is
// real and finite.
func numericBoundValue(what, raw string) (float64, error) {
	v, err := NumericRealConstantString(raw)
	if err != nil {
		return 0, fmt.Errorf("%w: %s %s: %s", ErrNumericInput, what, strings.TrimSpace(raw),
			strings.TrimPrefix(err.Error(), ErrNumericInput.Error()+": "))
	}
	return v, nil
}

func sortedSymbolNames(set map[string]bool) []string {
	names := make([]string, 0, len(set))
	for name := range set {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

func nsolveNumber(x float64) string { return strconv.FormatFloat(x, 'g', -1, 64) }

func sameSign(a, b float64) bool { return (a > 0) == (b > 0) }

// nsolveOnInterval finds the root that a sign change of f on [lo, hi] brackets.
func nsolveOnInterval(f numericRealFunc, variable string, lo, hi float64) (*NSolveResult, error) {
	flo, err := f(lo)
	if err != nil {
		return nil, fmt.Errorf("the function has no value at %s = %s: %v", variable, nsolveNumber(lo), err)
	}
	fhi, err := f(hi)
	if err != nil {
		return nil, fmt.Errorf("the function has no value at %s = %s: %v", variable, nsolveNumber(hi), err)
	}
	switch {
	case flo == 0:
		return &NSolveResult{Roots: []NSolveRoot{{Re: lo}}, Method: NSolveMethodBisection}, nil
	case fhi == 0:
		return &NSolveResult{Roots: []NSolveRoot{{Re: hi}}, Method: NSolveMethodBisection}, nil
	case sameSign(flo, fhi):
		return nil, fmt.Errorf("no sign change on the interval: f(%s) = %s and f(%s) = %s",
			nsolveNumber(lo), nsolveNumber(flo), nsolveNumber(hi), nsolveNumber(fhi))
	}
	root, residual, iterations, err := nsolveBisect(f, variable, lo, hi, flo, fhi)
	if err != nil {
		return nil, err
	}
	return &NSolveResult{Roots: []NSolveRoot{{Re: root}}, Method: NSolveMethodBisection, Iterations: iterations, Residual: residual}, nil
}

// nsolveBisect halves [lo, hi], on which f changes sign, until no float64 number lies strictly
// between the ends, and returns the end with the smaller |f|. It declines when the sign change is
// not a root.
func nsolveBisect(f numericRealFunc, variable string, lo, hi, flo, fhi float64) (root, residual float64, iterations int, err error) {
	for iterations < nsolveBisectionMaxIterations {
		mid := lo + (hi-lo)/2
		if mid <= lo || mid >= hi {
			break
		}
		iterations++
		fm, err := f(mid)
		if err != nil {
			return 0, 0, iterations, fmt.Errorf("the function has no value at %s = %s, inside the interval: %v", variable, nsolveNumber(mid), err)
		}
		if fm == 0 {
			return mid, 0, iterations, nil
		}
		if sameSign(fm, flo) {
			lo, flo = mid, fm
		} else {
			hi, fhi = mid, fm
		}
	}
	if err := nsolveCrossesZero(f, variable, lo, hi, flo, fhi); err != nil {
		return 0, 0, iterations, err
	}
	if math.Abs(flo) <= math.Abs(fhi) {
		return lo, math.Abs(flo), iterations, nil
	}
	return hi, math.Abs(fhi), iterations, nil
}

// nsolveProbeDistance is the distance of the probes around x.
func nsolveProbeDistance(x float64) float64 {
	if x == 0 {
		return nsolveProbeRelative
	}
	return nsolveProbeRelative * math.Abs(x)
}

// nsolveCrossesZero tells a root from a pole or a jump. f changes sign between lo and hi, which
// bisection could not separate. Across a root of a differentiable function, f changes over that
// bracket by a tiny fraction of its change between probes at relative distance
// nsolveProbeRelative on either side; across a jump the two changes are equal, and across a pole
// the change over the bracket is the larger. A side where f has no value at the probe (the edge of
// its domain) uses the bracket end, and the test needs at least one probe.
func nsolveCrossesZero(f numericRealFunc, variable string, lo, hi, flo, fhi float64) error {
	d := math.Max(nsolveProbeDistance(lo), nsolveProbeDistance(hi))
	outLo, outHi, probes := flo, fhi, 0
	if v, err := f(lo - d); err == nil {
		outLo, probes = v, probes+1
	}
	if v, err := f(hi + d); err == nil {
		outHi, probes = v, probes+1
	}
	inner, outer := math.Abs(fhi-flo), math.Abs(outHi-outLo)
	if probes == 0 || !(inner <= nsolveCrossingRatio*outer) {
		return fmt.Errorf("the function changes sign at %s = %s without passing through zero (a pole or a jump): it is %s just below and %s just above",
			variable, nsolveNumber(lo), nsolveNumber(flo), nsolveNumber(fhi))
	}
	return nil
}

// nsolveFromStart runs Newton's iteration from start, each step halved until |f| decreases, and
// then establishes the point it stops at as a root (see the file header) or declines.
func nsolveFromStart(f, df numericRealFunc, variable string, start float64) (*NSolveResult, error) {
	usedDifference := false
	derivative := func(x float64) (float64, error) {
		if df != nil {
			if v, err := df(x); err == nil {
				return v, nil
			}
		}
		// Central difference, with the step that balances its truncation and rounding errors.
		usedDifference = true
		h := 6e-6 * math.Max(1, math.Abs(x))
		right, err := f(x + h)
		if err != nil {
			return 0, err
		}
		left, err := f(x - h)
		if err != nil {
			return 0, err
		}
		return (right - left) / (2 * h), nil
	}

	x := start
	fx, err := f(x)
	if err != nil {
		return nil, fmt.Errorf("the function has no value at the starting value %s = %s: %v", variable, nsolveNumber(x), err)
	}
	iterations := 0
	stopped := "" // why the iteration ended, when it is not for want of a smaller |f|
	for fx != 0 {
		if iterations >= nsolveNewtonMaxIterations {
			return nil, fmt.Errorf("Newton's iteration from %s did not converge in %d iterations: it is at %s = %s, where |f| = %s",
				nsolveNumber(start), iterations, variable, nsolveNumber(x), nsolveNumber(math.Abs(fx)))
		}
		d, err := derivative(x)
		if err != nil {
			stopped = "the derivative has no value there (" + err.Error() + ")"
			break
		}
		if d == 0 || math.IsInf(fx/d, 0) || math.IsNaN(fx/d) {
			stopped = "the derivative vanishes there"
			break
		}
		step := fx / d
		moved := false
		for k := 0; k < nsolveNewtonMaxHalvings; k++ {
			next := x - step
			if next == x {
				break
			}
			if fn, err := f(next); err == nil && math.Abs(fn) < math.Abs(fx) {
				x, fx, moved = next, fn, true
				break
			}
			step /= 2
		}
		if !moved {
			break // no nearby float64 number has a smaller |f|: this is where the iteration ends
		}
		iterations++
	}
	res := &NSolveResult{Method: NSolveMethodNewton, Iterations: iterations}
	if usedDifference {
		res.Method = NSolveMethodNewtonFD
	}
	if fx == 0 {
		res.Roots = []NSolveRoot{{Re: x}}
		return res, nil
	}

	// A sign change within reach of the point: bisect it to the last digit.
	ulp := math.Nextafter(math.Abs(x), math.Inf(1)) - math.Abs(x)
	for k := 0; k <= nsolveSignSearchDoublings; k++ {
		d := math.Ldexp(ulp, k)
		for _, p := range []float64{x - d, x + d} {
			fp, err := f(p)
			if err != nil || (fp != 0 && sameSign(fp, fx)) {
				continue
			}
			if fp == 0 {
				res.Roots = []NSolveRoot{{Re: p}}
				return res, nil
			}
			lo, hi, flo, fhi := p, x, fp, fx
			if lo > hi {
				lo, hi, flo, fhi = hi, lo, fhi, flo
			}
			root, residual, _, err := nsolveBisect(f, variable, lo, hi, flo, fhi)
			if err != nil {
				return nil, err
			}
			res.Roots, res.Residual = []NSolveRoot{{Re: root}}, residual
			return res, nil
		}
	}

	// No sign change: a root of even multiplicity, if |f| is negligible against its neighbours.
	d := nsolveProbeDistance(x)
	left, errL := f(x - d)
	right, errR := f(x + d)
	if errL == nil && errR == nil && math.Abs(fx) <= nsolveTangentRatio*math.Min(math.Abs(left), math.Abs(right)) {
		res.Roots, res.Residual = []NSolveRoot{{Re: x}}, math.Abs(fx)
		return res, nil
	}
	reason := "Newton's iteration from " + nsolveNumber(start) + " stopped at " + variable + " = " + nsolveNumber(x) +
		", where |f| = " + nsolveNumber(math.Abs(fx)) + " and the function does not change sign"
	if stopped != "" {
		reason += "; " + stopped
	}
	return nil, errors.New(reason + ": no real root was established from this starting value")
}

// nsolvePolynomialDegree returns the degree in variable of e when e is written as a polynomial in
// it: sums, differences and products of the variable and of subexpressions free of it, quotients by
// such subexpressions, and powers with a nonnegative integer literal exponent. ok is false for
// anything else. The degree is an upper bound when leading terms cancel.
func nsolvePolynomialDegree(e ast.Expr, variable string) (degree int, ok bool) {
	if !containsVariable(e, variable) {
		return 0, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return 1, true
	case *ast.UnaryExpr:
		return nsolvePolynomialDegree(n.Expr, variable)
	case *ast.BinaryExpr:
		l, lok := nsolvePolynomialDegree(n.Left, variable)
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			r, rok := nsolvePolynomialDegree(n.Right, variable)
			if !lok || !rok {
				return 0, false
			}
			if n.Op == ast.BinaryMul {
				return l + r, true
			}
			return max(l, r), true
		case ast.BinaryDiv:
			return l, lok && !containsVariable(n.Right, variable)
		case ast.BinaryPow:
			lit, isLit := n.Right.(*ast.NumberLiteral)
			if !lok || !isLit || lit.Value == nil || !lit.Value.IsInt() || lit.Value.Sign() < 0 || !lit.Value.Num().IsInt64() {
				return 0, false
			}
			k := lit.Value.Num().Int64()
			if k > int64(rsMaxRootDegree) {
				return rsMaxRootDegree + 1, true
			}
			return l * int(k), true
		}
	}
	return 0, false
}

// nsolvePolynomialRoots returns every root, real and complex, of a polynomial with numeric
// coefficients, by the root recovery of evalf's sums over roots (rsRecoverRoots,
// rootsum_robust_roots.go): Durand-Kerner seeds, each polished by Newton's iteration at 256 bits.
//
// WHAT THAT RECOVERY CHECKS. It returns exactly as many roots as the degree, pairwise at least
// rsMinRootSeparatio times the largest modulus apart, each with a residual below 2^-190 of the
// size of the polynomial's terms there. It declines a polynomial with a repeated or nearly
// repeated root and a degree above rsMaxRootDegree. These are numerical checks at 256 bits, not
// a proved enclosure: no disc around a printed root is proved to contain a root.
//
// The roots are rounded to float64 for printing, and the residual reported is measured at the
// rounded numbers.
func nsolvePolynomialRoots(parsed ast.Expr, text, variable string) (*NSolveResult, error) {
	degree, ok := nsolvePolynomialDegree(parsed, variable)
	if !ok {
		return nil, fmt.Errorf("%w: the equation is not a polynomial in %s: give a starting value (--start) or an interval with a sign change (--interval)", ErrNumericInput, variable)
	}
	if degree > rsMaxRootDegree {
		return nil, fmt.Errorf("the polynomial has degree above %d, the limit of the root isolation: give --start or --interval for one real root", rsMaxRootDegree)
	}
	blk := numericRootSumBlock{zVar: variable, rootPoly: parsed}
	_, roots, ok := rsRecoverRoots(blk, map[string]complex128{}, "")
	if !ok {
		return nil, fmt.Errorf("the roots could not be isolated: the polynomial has a repeated root, roots closer than %g of the largest, or coefficients that cancel its leading term (factor it first, or give --start or --interval for one real root)", rsMinRootSeparatio)
	}
	ev, err := NewAnswerEvaluator(text, variable)
	if err != nil {
		return nil, err
	}
	res := &NSolveResult{Method: NSolveMethodPolynomial, Iterations: -1}
	scale := 0.0
	for _, z := range roots {
		re, _ := z.re.Float64()
		im, _ := z.im.Float64()
		scale = math.Max(scale, math.Hypot(re, im))
	}
	realBelow := new(big.Float).Mul(big.NewFloat(scale), rsPow2(150))
	for _, z := range roots {
		re, _ := z.re.Float64()
		im, _ := z.im.Float64()
		// The recovery polishes to 2^-230 of the root scale, so an imaginary part this small is
		// the rounding of a real root (its conjugate would otherwise be a second root closer than
		// the separation the recovery requires).
		if new(big.Float).Abs(z.im).Cmp(realBelow) <= 0 {
			im = 0
		}
		if math.IsInf(re, 0) || math.IsInf(im, 0) {
			return nil, fmt.Errorf("a root is beyond the range of float64")
		}
		v := ev.Eval(map[string]complex128{variable: complex(re, im)})
		if v.Err != "" {
			return nil, fmt.Errorf("the polynomial has no value at a root found: %s", v.Err)
		}
		vr, _ := v.Re.Float64()
		vi, _ := v.Im.Float64()
		res.addRoot(NSolveRoot{Re: re, Im: im}, math.Hypot(vr, vi))
	}
	// Real roots first, by value; then the complex ones by real part, the lower half plane first.
	for i := 1; i < len(res.Roots); i++ {
		for j := i; j > 0 && nsolveRootLess(res.Roots[j], res.Roots[j-1]); j-- {
			res.Roots[j], res.Roots[j-1] = res.Roots[j-1], res.Roots[j]
		}
	}
	return res, nil
}

func nsolveRootLess(a, b NSolveRoot) bool {
	if (a.Im == 0) != (b.Im == 0) {
		return a.Im == 0
	}
	if a.Re != b.Re {
		return a.Re < b.Re
	}
	return a.Im < b.Im
}
