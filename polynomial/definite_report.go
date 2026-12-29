package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// A definite integral with the way its value was established, for callers that must report it
// (the `defint` command, and int and defint in the REPL). DefiniteIntegrateString returns the value
// alone and answers fewer integrals.

// DefiniteIntegralMethod names how the value of a definite integral was established.
type DefiniteIntegralMethod string

const (
	// DefiniteMethodCuratedFamily: the integrand and bounds matched a direct definite-integral
	// family of the curated exact library (definiteIntegrateSpecialCasesStringParsed). No
	// antiderivative is used.
	DefiniteMethodCuratedFamily DefiniteIntegralMethod = "curated_family"
	// DefiniteMethodFTC: F(upper) - F(lower) for a verified antiderivative F, after the structural
	// rules of definiteFallbackRequiresLimitAnalysis found no possible singularity of the integrand
	// on the interval and those of definiteAntiderivativeNeedsJumpAnalysis no possible
	// discontinuity of F there.
	DefiniteMethodFTC DefiniteIntegralMethod = "ftc"
	// DefiniteMethodFTCJumpCorrected: F may be discontinuous on the interval; its jumps were located
	// and subtracted with one-sided limits (definiteIntegralByJumpCorrection).
	DefiniteMethodFTCJumpCorrected DefiniteIntegralMethod = "ftc_jump_corrected"
	// DefiniteMethodFTCEntire: F(upper) - F(lower) with symbolic parameters, for an integrand and an
	// antiderivative that are entire functions of the variable by structure
	// (definiteExprEntireByStructure). The theorem then holds for every value of the bounds.
	DefiniteMethodFTCEntire DefiniteIntegralMethod = "ftc_entire"
	// DefiniteMethodImpulses: the integrand has impulses, dirac(x - p). Each one inside the interval
	// adds its weight to the integral of the rest (impulses.go).
	DefiniteMethodImpulses DefiniteIntegralMethod = "impulses"
)

// DefiniteIntegralReport is the value of a definite integral and how it was established.
type DefiniteIntegralReport struct {
	// Value is the exact value, as DefiniteIntegrateString returns it.
	Value string
	// Antiderivative is the verified antiderivative the value was computed from. It is empty for
	// DefiniteMethodCuratedFamily.
	Antiderivative string
	Method         DefiniteIntegralMethod
	// Conditions are relations between the symbols under which the value holds ("x > -1", "y != 0").
	// Empty when none is needed, or for a method other than DefiniteMethodFTCLimits.
	Conditions []string
	// Convergence is DefiniteConvergent or DefiniteDivergent for an improper integral: a bound is
	// infinite or the integrand is not bounded on the interval. Empty for a proper integral. The value
	// of a divergent integral is "oo", "-oo", or "undefined" when it tends to neither.
	Convergence string

	needs     []dfFact                // the conditions in the normal form
	primitive definitePrimitiveAnswer // what the indefinite engine found, when it was asked
	asked     bool
}

// DefiniteIntegrateReport computes a definite integral as DefiniteIntegrateString does and reports
// the method. It differs from DefiniteIntegrateString in three guarded ways, all of which only
// apply here:
//
//   - x^n on [0, 1] with a symbolic n not known to exceed -1 is declined
//     (definiteUnitMonomialExponentUnguarded);
//   - an integral with symbolic parameters, which DefiniteIntegrateString declines unless a curated
//     family matches, is answered by endpoint subtraction when the integrand and the antiderivative
//     are entire in the variable by structure (DefiniteMethodFTCEntire);
//   - a value from plain endpoint subtraction (DefiniteMethodFTC) is compared with F(upper) -
//     F(lower) evaluated numerically (definiteEndpointValuesRefute) and with a numerical
//     quadrature of the integrand (definiteQuadratureRefutes), and declined on a clear
//     disagreement with either. The rules that look for a discontinuity of the antiderivative are
//     structural and know a fixed list of constructs, and the simplifier of the difference does
//     not keep to principal branches everywhere, so these are a second line of defence. They can
//     only reject: agreement proves nothing.
func DefiniteIntegrateReport(expr, variable, lower, upper string) (*DefiniteIntegralReport, error) {
	return DefiniteIntegrateReportWithTrace(expr, variable, lower, upper, nil)
}

// DefiniteIntegrateReportWithTrace is DefiniteIntegrateReport with the phases of the calculation
// reported to tracer, which may be nil. What the user has assumed about the symbols (assume in the
// shell) is taken as given, except about the variable of integration, which is bound.
func DefiniteIntegrateReportWithTrace(expr, variable, lower, upper string, tracer Tracer) (*DefiniteIntegralReport, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	console, _ := tracer.(*RichConsoleTracer)
	if console != nil {
		console.PrintDefiniteIntegralHeader(expr, variable, lower, upper)
	}
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	var report *DefiniteIntegralReport
	var err error
	withoutAssumptions([]string{variable}, func() {
		v := newDfEnv()
		dfTry(v.knowAssumptions)
		report, err = definiteIntegrateGiven(expr, variable, lower, upper, v.facts.list, tracer)
	})
	if console != nil && err == nil {
		console.PrintDefiniteIntegralResult(expr, variable, lower, upper, report.Value)
	}
	return report, err
}

// definiteIntegrateGiven is DefiniteIntegrateReport for symbols about which facts are given; they
// are not repeated in the conditions. What the direct families and endpoint subtraction decline goes
// to the pieces between the singular points (definite_improper.go). The assumptions about the
// variable are set aside by the caller.
//
// A function by cases is integrated case by case (piecewise_calculus.go), and so is max, min and
// heaviside when everything else has declined. ceiling, round, trunc, frac and mod are then written with
// floor (definite_floor.go), which the pieces between the singular points know.
func definiteIntegrateGiven(expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, error) {
	report, err := definiteIntegrateRoutes(expr, variable, lower, upper, given, tracer)
	if err == nil && report.Convergence != DefiniteDivergent && definiteHoldsInteger(report.Value) {
		// The forms know sin(n*pi) and cos(n*pi), and not exp(i*n*pi + c).
		report.Value = RewriteResultUnderAssumptions(report.Value, false)
	}
	return report, err
}

func definiteIntegrateRoutes(expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	for _, bound := range []*string{&lower, &upper} {
		value, err := boundWithoutCases(*bound)
		if err != nil {
			return nil, fmt.Errorf("definite integration declined: %w", err)
		}
		*bound = value
	}
	if parsed, err := parseStandaloneExpr(expr); err == nil && holdsImpulse(parsed, variable) {
		return definiteWithImpulses(parsed, variable, lower, upper, given, tracer)
	}
	if parsed, ok := readCases(expr); ok {
		return definiteByCases(parsed, variable, lower, upper, given, tracer)
	}
	parsed, parseErr := parseStandaloneExpr(expr)
	if parseErr == nil {
		if terms := dsolveAdditiveTermsAST(parsed); definiteTakesTermsFirst(terms, variable) {
			if report, ok := definiteByTerms(terms, variable, lower, upper, given, tracer); ok {
				return report, nil
			}
		}
	}
	report, err := definiteIntegrateWhole(expr, variable, lower, upper, given, tracer)
	if err != nil {
		if cases, ok := stepsRoute(expr); ok {
			if byCases, casesErr := definiteByCases(cases, variable, lower, upper, given, tracer); casesErr == nil {
				return byCases, nil
			}
		}
		if parseErr == nil {
			if without, ok := definiteWithoutFactor(parsed, variable, lower, upper, given, tracer); ok {
				return without, nil
			}
			if floors, ok := stepsAsFloor(parsed, variable); ok {
				tracer.PushSection("Step Functions Written With floor")
				defer tracer.PopSection()
				tracer.AddStep("Integrand", "ceiling(u) = -floor(-u), trunc(u) = sign(u)*floor(abs(u)), frac(u) = u - trunc(u), "+
					"mod(u, m) = u - m*floor(u/m), and round(u) = floor(u + 1/2) except where u + 1/2 is an integer, at separate points.", ast.Format(floors))
				if byFloor, floorErr := definiteIntegrateRoutes(ast.Format(floors), variable, lower, upper, given, tracer); floorErr == nil {
					return byFloor, nil
				}
			}
		}
	}
	return report, err
}

// definiteIntegrateWhole is the integral of the integrand as a whole.
//
// The theorems of definite_transform.go (Beta integrals, Raabe's formula, transforms of the Bessel
// functions) come first only where they say that no antiderivative is worth looking for, and otherwise
// when the ordinary routes have no value or one with a hypergeometric function.
func definiteIntegrateWhole(expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, error) {
	if direct, ok := definiteByDirectFormula(expr, variable, lower, upper, given, tracer, true); ok {
		return direct, nil
	}
	report, err := definiteIntegrateOrdinary(expr, variable, lower, upper, given, tracer)
	if err != nil || definiteHasLargeModulus(report.Value) {
		families := []func(*dtReader) *dtAnswer{(*dtReader).legendreFirstKind}
		if legendre, ok := definiteByFamilies(families, expr, variable, lower, upper, given, tracer, false); ok {
			return legendre, nil
		}
	}
	if err != nil || definiteNamesNonElementary(report.Value) {
		if beta, ok := definiteIncompleteBetaReport(expr, variable, lower, upper); ok {
			beta.polish(variable, lower, upper)
			if definiteUnboundedAtEnd(expr, variable, lower, upper) {
				beta.Convergence = DefiniteConvergent
			}
			tracer.AddStep("Incomplete Beta function", "No simpler value was found.", beta.Value)
			return beta, nil
		}
		if direct, ok := definiteByDirectFormula(expr, variable, lower, upper, given, tracer, false); ok {
			return direct, nil
		}
	}
	return report, err
}

func definiteIntegrateOrdinary(expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, error) {
	report := &DefiniteIntegralReport{}
	parsed, err := parseStandaloneExpr(expr)
	var value string
	var declined error
	if err == nil && containsBesselCall(parsed) {
		// The direct routes put the bounds into the antiderivative, also at 0, where Y and K have no value.
		declined = ErrFunctionNotIntegrated
	} else {
		value, declined = definiteIntegrateDirect(expr, variable, lower, upper, tracer, report)
	}
	if err != nil {
		return nil, declined
	}
	if declined == nil {
		report.Value = value
		report.polish(variable, lower, upper)
		report.foldExactConstants() // exact_constants.go
		if report.Value != value {
			tracer.PushSection("Simplify")
			tracer.AddStep("Value", "The same value in a simpler form.", report.Value)
			tracer.PopSection()
		}
		if report.Method == DefiniteMethodCuratedFamily && definiteUnboundedAtEnd(expr, variable, lower, upper) {
			report.Convergence = DefiniteConvergent
		}
		if !definiteHoldsInteger(report.Value) {
			return report, nil
		}
	}
	// The pieces know that a symbol is an integer, and they state n != 0 where the simpler value needs
	// it; without an answer from them the direct one stands.
	direct := report
	if !definiteBoundReadable(lower) || !definiteBoundReadable(upper) || astHasRootOfCall(parsed) {
		if declined == nil {
			return direct, nil
		}
		return nil, declined
	}
	found := report.primitive
	if !report.asked {
		found = definitePrimitive(expr, variable)
	}
	tracer.PushSection("Pieces Between Singular Points")
	defer tracer.PopSection()
	if byResidues, ok := definiteByResidues(parsed, variable, lower, upper, given, tracer); ok {
		return byResidues, nil // definite_residues.go
	}
	answer, why := definiteByPieces(parsed, variable, lower, upper, found.text, found.verified, given)
	if answer != nil {
		report = answer.report()
		if declined != nil && definiteNamesPolylog(report.Value) {
			if special, ok := definiteBySymmetry(parsed, variable, lower, upper, given, tracer); ok && !definiteNamesPolylog(special.Value) {
				return special, nil // the same value without polylogarithms
			}
		}
		answer.trace(tracer, variable, report)
		return report, nil
	}
	if declined == nil {
		return direct, nil
	}
	if special, ok := definiteBySymmetry(parsed, variable, lower, upper, given, tracer); ok {
		return special, nil // definite_symmetry.go
	}
	if report := definiteOverRoots(parsed, variable, lower, upper); report != nil {
		tracer.AddStep("Residues at the roots of the denominator", "The denominator has no root on the interval, and each logarithm is continuous along it.", report.Value)
		return report, nil
	}
	if why == "" || !found.ok {
		err = fmt.Errorf("definite integration unsupported for this integrand: no antiderivative was found")
	} else {
		err = fmt.Errorf("definite integration declined: %s", why)
	}
	tracer.AddStep("Outcome", err.Error(), "unsupported")
	return nil, err
}

func definiteNamesPolylog(value string) bool {
	return strings.Contains(value, "polylog(") || strings.Contains(value, "Li_2(")
}

// definiteBoundReadable reports whether a bound is an infinity or an expression that names none.
func definiteBoundReadable(bound string) bool {
	if isInfiniteBound(bound) {
		return true
	}
	expr, err := parseStandaloneExpr(bound)
	return err == nil && !definiteExprNamesInfinity(expr) && !astHasRootOfCall(expr)
}

// IsInfiniteBoundString reports whether a bound is one of the spellings of infinity (oo, -inf, ...).
func IsInfiniteBoundString(bound string) bool { return isInfiniteBound(bound) }

// polish improves the form of a value of the direct routes without changing it.
//
//   - Gamma at an integer or a half-integer is written as a number.
//   - The simplifier of the endpoint difference rewrites sin(b) and cos(b) in tan(b/2), a form that
//     has no value at b = pi. A value with a trigonometric function is taken from the bounds
//     substituted in the antiderivative as it is printed instead.
//
// The new form is used only when it has the same value at sample points.
func (r *DefiniteIntegralReport) polish(variable, lower, upper string) {
	v := newDfEnv()
	old, ok := v.readForm(r.Value)
	if !ok {
		return
	}
	var better *dfForm
	switch {
	case r.Method == DefiniteMethodCuratedFamily && old.callsAny("Gamma") == false && strings.Contains(r.Value, "Gamma("):
		better = old
	case r.Antiderivative != "":
		value, errValue := parseStandaloneExpr(r.Value)
		primitive, errPrimitive := parseStandaloneExpr(r.Antiderivative)
		if errValue != nil || errPrimitive != nil || !definiteTrigRewritten(value, primitive) {
			return
		}
		F, ok := v.readForm(r.Antiderivative)
		a, okA := v.readForm(lower)
		b, okB := v.readForm(upper)
		if !ok || !okA || !okB {
			return
		}
		if _, ok := dfTry(func() {
			better = v.sub(v.substitute(F, variable, b), v.substitute(F, variable, a))
		}); !ok {
			return
		}
	}
	if better == nil || !v.sameValues(better, r.Value) {
		return
	}
	r.Value = v.format(better)
}

// definiteUnboundedAtEnd reports whether an integral of the exact library is improper: a bound is
// infinite, or the integrand tends to infinity at a bound. The families are continuous between the
// bounds, and each has a finite value.
func definiteUnboundedAtEnd(expr, variable, lower, upper string) bool {
	for i, bound := range []string{lower, upper} {
		if isInfiniteBound(bound) {
			return true
		}
		v := newDfEnv()
		f, okF := v.readForm(expr)
		s, okS := v.readForm(bound)
		if !okF || !okS {
			continue
		}
		var out dsLimit
		if _, ok := dfTry(func() { out = v.limit(f, variable, s, int64(1-2*i)) }); ok && out.value == nil && out.sign != 0 {
			return true
		}
	}
	return false
}

// callsAny reports whether u holds a call of a function of the name.
func (u *dfForm) callsAny(name string) bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.kind == dfCall && f.a.name == name {
				return true
			}
			for _, a := range f.a.args {
				if a.callsAny(name) {
					return true
				}
			}
		}
	}
	return false
}

// definiteTrigRewritten reports whether the value holds a trigonometric function in a form that the
// antiderivative does not have: under a fraction bar, one of tan, cot, sec and csc, or of a constant
// multiple of pi, whose value may be exact.
func definiteTrigRewritten(value, primitive ast.Expr) bool {
	names := func(e ast.Expr, visit func(call *ast.CallExpr, below bool)) {
		var walk func(e ast.Expr, below bool)
		walk = func(e ast.Expr, below bool) {
			switch n := e.(type) {
			case *ast.UnaryExpr:
				walk(n.Expr, below)
			case *ast.BinaryExpr:
				walk(n.Left, below)
				walk(n.Right, below || n.Op == ast.BinaryDiv)
			case *ast.CallExpr:
				visit(n, below)
				for _, a := range n.Args {
					walk(a, below)
				}
			}
		}
		walk(e, false)
	}
	have := map[string]bool{}
	names(primitive, func(c *ast.CallExpr, below bool) {
		if c.Callee != nil {
			have[c.Callee.Name] = true
			have["/"] = have["/"] || below && definiteTrigNames[c.Callee.Name]
		}
	})
	found := false
	names(value, func(c *ast.CallExpr, below bool) {
		if c.Callee == nil || !definiteTrigNames[c.Callee.Name] || len(c.Args) != 1 {
			return
		}
		name := c.Callee.Name
		switch {
		case below && !have["/"], name != "sin" && name != "cos" && !have[name]:
			found = true
		case containsSymbolName(c.Args[0], "pi"):
			found = found || !definiteFallbackHasSymbolicParameters("", c.Args[0])
		}
	})
	return found
}

var definiteTrigNames = map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}

// sameValues compares a form with a printed expression at sample points of the symbols. It is false
// when they differ or when no point gave both a value.
func (v *dfEnv) sameValues(u *dfForm, text string) bool {
	expr, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	names := map[string]bool{}
	collectSymbolNames(expr, names)
	u.symbols(names)
	for _, constant := range []string{"pi", "π", "e", "i"} {
		delete(names, constant)
	}
	compared := 0
	for _, point := range v.samplePoints(dfSortedNames(names), 6) {
		a, okA := dfNumeric(v.sumAST(u), point)
		b, okB := dfNumeric(expr, point)
		if !okA || !okB {
			continue
		}
		if cmplx.Abs(a-b) > 1e-8*(1+cmplx.Abs(b)) {
			return false
		}
		compared++
	}
	return compared > 0
}

// definiteUnitMonomialExponentUnguarded reports whether the integral is x^n on [0, 1] with an
// exponent that is not a number and not known to exceed -1. tryDefiniteUnitMonomialRecurrence
// answers 1/(n+1) for it without that condition, which is the convention of the REPL (and pinned
// by TestDefiniteIntegrateString_UnitMonomialRecurrence); for n <= -1 the integral diverges, so
// DefiniteIntegrateReport declines where the condition is not established. The other families
// with a symbolic order check their conditions against the assumptions themselves (see
// tryDefiniteBetaFamily).
func definiteUnitMonomialExponentUnguarded(parsed ast.Expr, variable, lower, upper string) bool {
	if !isZeroBound(lower) || !isOneBound(upper) {
		return false
	}
	pow, ok := parsed.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSymbol(pow.Left, variable) || containsSymbolName(pow.Right, variable) {
		return false
	}
	if _, isRat := asRatDefinite(pow.Right); isRat {
		return false
	}
	return !isGreaterThanMinusOneDefiniteExpr(pow.Right)
}

// definiteExprEntireByStructure reports whether expr is an entire function of the variable for
// every value of its other symbols, by structure alone:
//
//   - a number or a symbol;
//   - a sum, difference or product of such expressions, and a quotient of one by a nonzero
//     rational number;
//   - a nonnegative integer power of one;
//   - exp, sin, cos, sinh or cosh of one.
//
// Anything else is not claimed: a division by a parameter (exp(a*x)/a is not defined at a = 0), a
// fractional or symbolic power, and every other function.
func definiteExprEntireByStructure(expr ast.Expr) bool {
	switch t := expr.(type) {
	case *ast.NumberLiteral:
		return t != nil
	case *ast.Symbol:
		return t != nil && !isInfiniteBound(t.Name)
	case *ast.UnaryExpr:
		return t != nil && (t.Op == ast.UnaryPlus || t.Op == ast.UnaryMinus) && definiteExprEntireByStructure(t.Expr)
	case *ast.BinaryExpr:
		if t == nil {
			return false
		}
		switch t.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return definiteExprEntireByStructure(t.Left) && definiteExprEntireByStructure(t.Right)
		case ast.BinaryDiv:
			den, ok := asRatDefinite(t.Right)
			return ok && den.Sign() != 0 && definiteExprEntireByStructure(t.Left)
		case ast.BinaryPow:
			_, ok := definiteNonNegativeInteger(t.Right)
			return ok && definiteExprEntireByStructure(t.Left)
		}
	case *ast.CallExpr:
		if t == nil || t.Callee == nil || len(t.Args) != 1 {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(t.Callee.Name)) {
		case "exp", "sin", "cos", "sinh", "cosh":
			return definiteExprEntireByStructure(t.Args[0])
		}
	}
	return false
}

// definiteQuadratureMaxEvaluations bounds the integrand evaluations of definiteQuadratureRefutes.
// Past it nothing is concluded.
const definiteQuadratureMaxEvaluations = 20000

// definiteQuadratureRefutes reports whether value clearly disagrees with an adaptive quadrature of
// the integrand between the bounds. The integrand and the value are evaluated on principal
// branches by the answer evaluator (answer_numeric_eval.go), the integrand exactly as written, and
// both may be complex: x^(1/3) on [-1, 1] is integrated as the principal cube root, which is what
// the numeric value of the result is computed with. Nothing is concluded, and false is returned,
// when a bound is not a real number the evaluator can compute, when the value or the integrand at
// a sample point is not a finite number it can compute, or when the quadrature does not converge
// within its budget (definiteAdaptiveGauss).
func definiteQuadratureRefutes(integrand, variable string, lowerExpr, upperExpr ast.Expr, value string) bool {
	constant := func(text string) (complex128, bool) {
		ev, err := NewAnswerEvaluator(text, "")
		if err != nil {
			return 0, false
		}
		ev.EvaluateSteps()
		return definiteFiniteValue(ev.Eval(map[string]complex128{}))
	}
	realConstant := func(text string) (float64, bool) {
		z, ok := constant(text)
		if !ok || math.Abs(imag(z)) > 1e-12*(1+math.Abs(real(z))) {
			return 0, false
		}
		return real(z), true
	}
	lo, okLo := realConstant(ast.Format(lowerExpr))
	hi, okHi := realConstant(ast.Format(upperExpr))
	exact, okValue := constant(value)
	if !okLo || !okHi || !okValue {
		return false
	}
	flip := complex(1, 0)
	if lo > hi {
		lo, hi, flip = hi, lo, -1
	}
	ev, err := NewAnswerEvaluator(integrand, variable)
	if err != nil {
		return false
	}
	ev.EvaluateSteps()
	approx, ok := definiteAdaptiveGauss(func(t float64) (complex128, bool) {
		return definiteFiniteValue(ev.Eval(map[string]complex128{variable: complex(t, 0)}))
	}, lo, hi)
	if !ok {
		return false
	}
	approx *= flip
	return cmplx.Abs(exact-approx) > 1e-4*(1+cmplx.Abs(approx))
}

// definiteUnverifiedRefuted is definiteQuadratureRefutes for a value that comes from an antiderivative
// which the engine has not verified, at a few values of the symbols if there are any.
func definiteUnverifiedRefuted(integrand, variable string, lowerExpr, upperExpr ast.Expr, value string) bool {
	f, errF := parseStandaloneExpr(integrand)
	F, errV := parseStandaloneExpr(value)
	if errF != nil || errV != nil {
		return false
	}
	names := map[string]bool{}
	for _, e := range []ast.Expr{f, F, lowerExpr, upperExpr} {
		collectSymbolNames(e, names)
	}
	for _, known := range []string{variable, "pi", "π", "e", "i"} {
		delete(names, known)
	}
	if len(names) == 0 {
		return definiteQuadratureRefutes(integrand, variable, lowerExpr, upperExpr, value)
	}
	for _, point := range newDfEnv().samplePoints(dfSortedNames(names), 3) {
		at := func(e ast.Expr) ast.Expr {
			return mapExprAST(e, func(n ast.Expr) ast.Expr {
				if s, ok := n.(*ast.Symbol); ok && names[s.Name] {
					return ast.NewNumberLiteral(new(big.Rat).SetFloat64(point[s.Name]))
				}
				return n
			})
		}
		if definiteQuadratureRefutes(ast.Format(at(f)), variable, at(lowerExpr), at(upperExpr), ast.Format(at(F))) {
			return true
		}
	}
	return false
}

// definiteEndpointValuesRefute reports whether value clearly differs from F(upper) - F(lower)
// evaluated numerically on principal branches, F being the antiderivative as it was printed. The
// value is that difference after the simplifier has worked on it, and the simplifier does not keep
// to principal branches everywhere: it rewrites (-1)^(4/3) to 1, the real cube root, where the
// evaluator and the integrand x^(1/3) mean exp(4*pi*i/3). Nothing is concluded, and false is
// returned, when a bound, the value or F at a bound has no finite value the evaluator can compute.
func definiteEndpointValuesRefute(primitive, variable string, lowerExpr, upperExpr ast.Expr, value string) bool {
	constant := func(text string) (complex128, bool) {
		ev, err := NewAnswerEvaluator(text, "")
		if err != nil {
			return 0, false
		}
		ev.EvaluateSteps()
		return definiteFiniteValue(ev.Eval(map[string]complex128{}))
	}
	lo, okLo := constant(ast.Format(lowerExpr))
	hi, okHi := constant(ast.Format(upperExpr))
	exact, okValue := constant(value)
	ev, err := NewAnswerEvaluator(primitive, variable)
	if !okLo || !okHi || !okValue || err != nil {
		return false
	}
	ev.EvaluateSteps()
	atHi, okHi := definiteFiniteValue(ev.Eval(map[string]complex128{variable: hi}))
	atLo, okLo := definiteFiniteValue(ev.Eval(map[string]complex128{variable: lo}))
	if !okHi || !okLo {
		return false
	}
	return cmplx.Abs(exact-(atHi-atLo)) > 1e-8*(1+cmplx.Abs(atHi)+cmplx.Abs(atLo))
}

// definiteAdaptiveGauss integrates a complex-valued f over [lo, hi]: the 4-point Gauss-Legendre
// rule on 16 equal panels, each bisected until the rule on a panel and on its two halves agree to
// 1e-9 (relative to the first estimate of the whole integral). The tolerance is not divided with
// the depth, so the error is at most that tolerance times the number of final panels, far below
// what definiteQuadratureRefutes compares against. The rule has no node at an end or at the middle
// of a panel, so the bounds and the points that halve the interval repeatedly are never evaluated;
// a kink (abs(x) at 0) or a branch point (x^(1/3) at 0) inside the interval costs a few dozen
// bisections around it. ok = false when f has no value at a node, or when the evaluation budget or
// the depth limit is reached first.
func definiteAdaptiveGauss(f func(float64) (complex128, bool), lo, hi float64) (complex128, bool) {
	nodes, weights, err := gaussianTable(4)
	if err != nil {
		return 0, false
	}
	evaluations := 0
	rule := func(a, b float64) (complex128, bool) {
		var sum complex128
		for i, node := range nodes {
			evaluations++
			if evaluations > definiteQuadratureMaxEvaluations {
				return 0, false
			}
			z, ok := f((a+b)/2 + node*(b-a)/2)
			if !ok {
				return 0, false
			}
			sum += complex(weights[i], 0) * z
		}
		return sum * complex((b-a)/2, 0), true
	}
	const panels = 16
	h := (hi - lo) / panels
	coarse := make([]complex128, panels)
	var estimate complex128
	for k := range coarse {
		var ok bool
		if coarse[k], ok = rule(lo+float64(k)*h, lo+float64(k+1)*h); !ok {
			return 0, false
		}
		estimate += coarse[k]
	}
	tolerance := 1e-9 * (1 + cmplx.Abs(estimate))
	var refine func(a, b float64, whole complex128, depth int) (complex128, bool)
	refine = func(a, b float64, whole complex128, depth int) (complex128, bool) {
		mid := (a + b) / 2
		left, okLeft := rule(a, mid)
		right, okRight := rule(mid, b)
		if !okLeft || !okRight {
			return 0, false
		}
		if cmplx.Abs(left+right-whole) <= tolerance {
			return left + right, true
		}
		if depth == 0 {
			return 0, false
		}
		left, okLeft = refine(a, mid, left, depth-1)
		right, okRight = refine(mid, b, right, depth-1)
		return left + right, okLeft && okRight
	}
	var total complex128
	for k := range coarse {
		part, ok := refine(lo+float64(k)*h, lo+float64(k+1)*h, coarse[k], 40)
		if !ok {
			return 0, false
		}
		total += part
	}
	return total, true
}

// definiteFiniteValue is the value of an evaluation as a complex128, and ok = false for an error
// or a value that is not finite.
func definiteFiniteValue(v AnswerValue) (complex128, bool) {
	if v.Err != "" || v.Re == nil || v.Im == nil {
		return 0, false
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	if math.IsNaN(re) || math.IsInf(re, 0) || math.IsNaN(im) || math.IsInf(im, 0) {
		return 0, false
	}
	return complex(re, im), true
}
