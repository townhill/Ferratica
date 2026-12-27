package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"math/big"
	"strings"
)

// DefiniteIntegrateString computes a definite integral.
//
// It first tries the curated exact definite-integral families implemented from
// the repository math sources. If no direct family matches and both bounds are
// finite, it falls back to the Fundamental Theorem of Calculus by computing a
// verified symbolic antiderivative F and returning F(upper)-F(lower).
//
// Source-backed direct support remains intentionally narrow and mathematically guarded:
// Frullani-type integrals on [0, +inf):
//
//	∫_0^∞ (f(a x) - f(b x))/x dx = (f(0)-f(∞)) log(b/a)
//
// for families where f(0), f(∞) are known and finite by construction.
//
// Log-moment gamma family on [0, +inf):
//
//	∫_0^∞ x^(a-1) exp(-μ x) (log x)^n dx
//
// for n = 0..4 and μ > 0.
func DefiniteIntegrateString(expr, variable, lower, upper string) (string, error) {
	return definiteIntegrateValue(expr, variable, lower, upper)
}

// DefiniteIntegrateAliasString is DefiniteIntegrateString for the commands that need an integral on
// the way to their own result, such as fredholm and euler_maclaurin. int(f, x, a, b) of the shell uses
// DefiniteIntegrateReportWithTrace, which answers more integrals and states their conditions.
func DefiniteIntegrateAliasString(expr, variable, lower, upper string) (string, error) {
	return definiteIntegrateValue(expr, variable, lower, upper)
}

func definiteIntegrateSpecialOnlyInternal(expr, variable, lower, upper string, tracer Tracer, richTracer *RichConsoleTracer) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if tracer == nil {
		tracer = NoOpTracer{}
	}

	if richTracer != nil {
		richTracer.PrintDefiniteIntegralHeader(expr, variable, lower, upper)
	}

	tracer.PushSection("Parse and Normalize")
	tracer.AddStep("Expression", "", expr)
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		tracer.PopSection()
		msgs := make([]string, len(errs))
		for i, e := range errs {
			msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
		}
		return "", fmt.Errorf("parse error: %s", strings.Join(msgs, "; "))
	}
	parsed = normalizeDefiniteIntegrand(parsed)
	tracer.AddStep("Normalized form", "Converted the input into the guarded definite-integral AST used by the curated exact library.", ast.Format(parsed))
	if !isZeroBound(lower) {
		tracer.PopSection()
		return "", fmt.Errorf("definite integration currently supports lower bound 0 only")
	}
	upperExpr, upperErr := parseStandaloneExpr(upper)
	if upperErr != nil {
		tracer.PopSection()
		return "", fmt.Errorf("upper bound parse error: %w", upperErr)
	}
	tracer.AddStep("Bounds", "Exact bounds supplied to the curated definite-integral matcher.", fmt.Sprintf("[%s, %s]", lower, ast.Format(upperExpr)))
	tracer.PopSection()

	tracer.PushSection("Method Selection")
	if direct, ok, err := definiteIntegrateSpecialCasesStringParsed(parsed, variable, lower, upper, upperExpr); err != nil {
		tracer.PopSection()
		return "", err
	} else if ok {
		tracer.AddStep("Strategy", "Matched a direct definite-integral family from the curated exact library.", direct)
		tracer.PopSection()
		if richTracer != nil {
			richTracer.PrintDefiniteIntegralResult(expr, variable, lower, upper, direct)
		}
		return direct, nil
	}
	tracer.AddStep("Outcome", "No curated exact definite-integral family matched these bounds and integrand guards.", "unsupported")
	tracer.PopSection()
	return "", fmt.Errorf("definite integration unsupported for this integrand")
}

// definiteIntegrateValue is definiteIntegrateDirect without a report. The variable is bound, so what
// the user has assumed about a symbol of that name does not apply to it.
func definiteIntegrateValue(expr, variable, lower, upper string) (value string, err error) {
	variable = normalizeStandaloneVariable(variable, "x")
	withoutAssumptions([]string{variable}, func() {
		value, err = definiteIntegrateDirect(expr, variable, lower, upper, NoOpTracer{}, nil)
		if beta, ok := definiteIncompleteBetaReport(expr, variable, lower, upper); ok && (err != nil || definiteNamesNonElementary(value)) {
			value, err = beta.Value, nil
		}
	})
	return value, err
}

// definiteIncompleteBetaReport is an integral of x^a*(1-x)^b from 0 in terms of the incomplete Beta
// function, for exponents with an elementary antiderivative. definiteIntegrateDirect leaves it to the
// ordinary route, and this is the answer when that route has none without such a function.
func definiteIncompleteBetaReport(expr, variable, lower, upper string) (*DefiniteIntegralReport, bool) {
	parsed, errs := parser.Parse(expr)
	upperExpr, err := parseStandaloneExpr(upper)
	if len(errs) > 0 || err != nil {
		return nil, false
	}
	parsed = normalizeDefiniteIntegrand(parsed)
	if !definiteBetaIsElementary(parsed, variable) {
		return nil, false
	}
	value, ok, err := definiteIntegrateSpecialCasesStringParsed(parsed, variable, lower, upper, upperExpr)
	if !ok || err != nil || !strings.Contains(value, "IncompleteBeta(") {
		return nil, false
	}
	report := &DefiniteIntegralReport{Value: value, Method: DefiniteMethodCuratedFamily}
	report.Conditions, _ = definiteFamilyConditions(parsed, variable, upperExpr)
	return report, true
}

// definiteNotDirect is the outcome, in a trace, of an integral that endpoint subtraction cannot do.
const definiteNotDirect = "not by endpoint subtraction"

// definiteIntegrateDirect is the exact library, then endpoint subtraction. With a non-nil report it
// also records the method and the antiderivative and applies the guarded differences of
// DefiniteIntegrateReport (definite_report.go), whose caller goes on to the pieces between the
// singular points: so the trace does not call unsupported what is declined here.
func definiteIntegrateDirect(expr, variable, lower, upper string, tracer Tracer, report *DefiniteIntegralReport) (string, error) {
	tracer.PushSection("Parse and Normalize")
	tracer.AddStep("Expression", "", expr)
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		tracer.PopSection()
		msgs := make([]string, len(errs))
		for i, e := range errs {
			msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
		}
		return "", fmt.Errorf("parse error: %s", strings.Join(msgs, "; "))
	}
	parsed = normalizeDefiniteIntegrand(parsed)
	tracer.AddStep("Normalized form", "Converted the input into the guarded definite-integral AST used by the source-backed matcher and FTC fallback.", ast.Format(parsed))
	lowerExpr, lowerErr := parseStandaloneExpr(lower)
	if lowerErr != nil {
		tracer.PopSection()
		return "", fmt.Errorf("lower bound parse error: %w", lowerErr)
	}
	upperExpr, upperErr := parseStandaloneExpr(upper)
	if upperErr != nil {
		tracer.PopSection()
		return "", fmt.Errorf("upper bound parse error: %w", upperErr)
	}
	tracer.AddStep("Bounds", "Exact bounds supplied by the user.", fmt.Sprintf("[%s, %s]", ast.Format(lowerExpr), ast.Format(upperExpr)))
	tracer.PopSection()

	// A RootOf generator names a branch of an algebraic function (rootof_generator.go). Endpoint
	// subtraction would need that branch's value at each bound and its continuity on the whole
	// interval, which nothing here establishes. Say so, instead of reading the bound symbol of RootOf
	// as a symbolic parameter (Ferratica-10zte).
	if astHasRootOfCall(parsed) || astHasRootOfCall(lowerExpr) || astHasRootOfCall(upperExpr) {
		tracer.AddStep("Outcome", "A RootOf generator names a branch of an algebraic function; evaluating an antiderivative at the bounds needs that branch's values there and its continuity on the interval, which is not established.", "unsupported")
		return "", fmt.Errorf("definite integration of a RootOf expression is not supported yet: evaluating the antiderivative at the bounds needs the branch of the RootOf generator there and its continuity on the interval; integrate it indefinitely instead")
	}

	tracer.PushSection("Method Selection")
	if report != nil && definiteUnitMonomialExponentUnguarded(parsed, variable, lower, upper) {
		tracer.PopSection()
		return "", fmt.Errorf("definite integration of %s^n on [0, 1] is 1/(n+1) only for n > -1, which is not established for this symbolic exponent", variable)
	}
	if direct, ok, err := definiteIntegrateSpecialCasesStringParsed(parsed, variable, lower, upper, upperExpr); err != nil {
		tracer.PopSection()
		return "", err
	} else if ok && !(strings.Contains(direct, "IncompleteBeta(") && definiteBetaIsElementary(parsed, variable)) {
		tracer.AddStep("Strategy", "Matched a direct definite-integral family from the curated exact library.", direct)
		tracer.PopSection()
		if report != nil {
			report.Method = DefiniteMethodCuratedFamily
			report.Conditions, _ = definiteFamilyConditions(parsed, variable, upperExpr)
		}
		return direct, nil
	}
	tracer.AddStep("Strategy", "No direct definite-integral family matched; fall back to a verified symbolic antiderivative and endpoint subtraction.", "F(b) - F(a)")
	tracer.PopSection()

	if isInfiniteBound(lower) || isInfiniteBound(upper) {
		return "", fmt.Errorf("definite integration unsupported for these bounds")
	}
	// With symbolic parameters the rules below cannot place a singularity or a jump. Endpoint
	// subtraction is still the integral, for every value of the bounds, when the integrand and the
	// antiderivative are entire in the variable; only DefiniteIntegrateReport takes that route.
	entireRoute := false
	if definiteFallbackHasSymbolicParameters(variable, parsed, lowerExpr, upperExpr) {
		entireRoute = report != nil && definiteExprEntireByStructure(parsed) &&
			!definiteExprNamesInfinity(lowerExpr) && !definiteExprNamesInfinity(upperExpr)
	}
	if !entireRoute && definiteFallbackHasSymbolicParameters(variable, parsed, lowerExpr, upperExpr) {
		tracer.AddStep("Outcome", "The FTC endpoint-substitution fallback is only used for parameter-free finite integrals; symbolic parameters need a guarded direct theorem or explicit assumptions.", definiteNotDirect)
		return "", fmt.Errorf("definite integration fallback does not support symbolic parameters without a matched guarded formula")
	}
	if !entireRoute && definiteFallbackRequiresLimitAnalysis(parsed, variable, lowerExpr, upperExpr) {
		tracer.AddStep("Outcome", "Endpoint substitution would require one-sided limit or singularity analysis before the Fundamental Theorem of Calculus can be applied.", definiteNotDirect)
		return "", fmt.Errorf("definite integration requires limit/singularity analysis for this integrand")
	}

	tracer.PushSection("Integrate Indefinitely")
	outcome, err := IntegrateExpr(expr, variable, &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		CollectTrace:    false,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if report != nil {
		report.asked = true
	}
	if err != nil {
		tracer.PopSection()
		return "", err
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess || strings.TrimSpace(outcome.Formatted) == "" {
		tracer.AddStep("Outcome", "The general antiderivative engine did not produce a verified symbolic primitive suitable for endpoint evaluation.", fmt.Sprintf("status = %s", integrationOutcomeStatusText(outcome)))
		tracer.PopSection()
		return "", fmt.Errorf("definite integration unsupported for this integrand")
	}
	verified := outcome.Certificate != nil && outcome.Certificate.Verified
	if verified {
		tracer.AddStep("Antiderivative", "Verified symbolic antiderivative selected for endpoint evaluation.", outcome.Formatted)
	} else {
		tracer.AddStep("Antiderivative", "Symbolic antiderivative that is not verified: the value is compared with a numerical quadrature of the integrand.", outcome.Formatted)
	}
	tracer.PopSection()
	if report != nil {
		report.Antiderivative = outcome.Formatted
		report.primitive = definitePrimitiveAnswer{outcome.Formatted, verified, true}
	}
	if entireRoute {
		if primitive, perr := parseStandaloneExpr(outcome.Formatted); perr != nil || !definiteExprEntireByStructure(primitive) {
			return "", fmt.Errorf("definite integration fallback does not support symbolic parameters without a matched guarded formula")
		}
	}

	// F(b) - F(a) needs F continuous on the whole interval. Where it may not be, the jumps are
	// located and corrected with one-sided limits, or the integral is declined
	// (definite_jump_corrected.go, Ferratica-jv44s).
	if primitive, perr := parseStandaloneExpr(outcome.Formatted); !entireRoute && perr == nil && definiteAntiderivativeNeedsJumpAnalysis(primitive, variable, lowerExpr, upperExpr) {
		tracer.PushSection("Evaluate Endpoints")
		result, ok := definiteIntegralByJumpCorrection(expr, outcome.Formatted, variable, lowerExpr, upperExpr, tracer)
		if !ok {
			tracer.AddStep("Outcome", "The antiderivative may be discontinuous or undefined inside the interval, so F(upper) - F(lower) is not the integral; its discontinuities could not all be located and corrected.", definiteNotDirect)
			tracer.PopSection()
			return "", fmt.Errorf("definite integration requires limit/singularity analysis for the antiderivative of this integrand: it may be discontinuous on the interval")
		}
		tracer.AddStep("Difference", "Fundamental Theorem of Calculus on each subinterval where the antiderivative is continuous: F(upper-) - F(lower+) minus its jumps inside the interval.", result)
		tracer.PopSection()
		if report != nil {
			report.Method = DefiniteMethodFTCJumpCorrected
		}
		return result, nil
	}

	tracer.PushSection("Evaluate Endpoints")
	// Principal branches at the endpoints, not real odd roots (Ferratica-2je1n).
	upperValue, err := definiteEndpointValueBranchSafe(outcome.Formatted, variable, upperExpr)
	if err != nil {
		tracer.PopSection()
		return "", fmt.Errorf("upper endpoint evaluation failed: %w", err)
	}
	lowerValue, err := definiteEndpointValueBranchSafe(outcome.Formatted, variable, lowerExpr)
	if err != nil {
		tracer.PopSection()
		return "", fmt.Errorf("lower endpoint evaluation failed: %w", err)
	}
	tracer.AddStep("Upper endpoint", fmt.Sprintf("Substituted %s = %s into F(%s).", variable, ast.Format(upperExpr), variable), upperValue)
	tracer.AddStep("Lower endpoint", fmt.Sprintf("Substituted %s = %s into F(%s).", variable, ast.Format(lowerExpr), variable), lowerValue)
	result, err := definiteSubtractBranchSafe(upperValue, lowerValue, variable)
	if err != nil {
		tracer.PopSection()
		return "", fmt.Errorf("endpoint subtraction failed: %w", err)
	}
	tracer.AddStep("Difference", "Applied the Fundamental Theorem of Calculus: F(upper) - F(lower).", result)
	tracer.PopSection()
	if !verified && definiteUnverifiedRefuted(expr, variable, lowerExpr, upperExpr, result) {
		return "", fmt.Errorf("definite integration declined: the value F(upper) - F(lower) of an antiderivative that is not verified disagrees with a numerical quadrature of the integrand")
	}
	if report != nil {
		report.Method = DefiniteMethodFTC
		if entireRoute {
			report.Method = DefiniteMethodFTCEntire
		} else if definiteEndpointValuesRefute(outcome.Formatted, variable, lowerExpr, upperExpr, result) {
			return "", fmt.Errorf("definite integration declined: the simplified value differs from F(upper) - F(lower) evaluated on principal branches, so it is not reported")
		} else if definiteQuadratureRefutes(expr, variable, lowerExpr, upperExpr, result) {
			return "", fmt.Errorf("definite integration declined: the value F(upper) - F(lower) disagrees with a numerical quadrature of the integrand, so the antiderivative is not continuous on the interval or is on another branch there")
		}
	}

	return result, nil
}

// definiteExprNamesInfinity reports whether a bound mentions one of the names of infinity
// (isInfiniteBound) inside a larger expression, such as oo + 1.
func definiteExprNamesInfinity(expr ast.Expr) bool {
	symbols := make(map[string]bool)
	collectSymbolNames(expr, symbols)
	for name := range symbols {
		if isInfiniteBound(name) {
			return true
		}
	}
	return false
}

func integrationOutcomeStatusText(outcome *IntegrationOutcome) string {
	if outcome == nil {
		return "<nil>"
	}
	return string(outcome.Status)
}

func definiteFallbackHasSymbolicParameters(variable string, exprs ...ast.Expr) bool {
	symbols := make(map[string]bool)
	for _, expr := range exprs {
		collectSymbolNames(expr, symbols)
	}
	for _, allowed := range []string{variable, "pi", "π", "e", "i"} {
		delete(symbols, allowed)
	}
	return len(symbols) > 0
}

func subtractStandaloneStrings(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	var diff ast.Expr = ast.NewSub(leftExpr, rightExpr)
	diff = normalizeStandaloneExpr(diff, variable)
	return simplifyStandaloneFormattedExpr(diff, variable), nil
}

func definiteFallbackRequiresLimitAnalysis(expr ast.Expr, variable string, lowerExpr, upperExpr ast.Expr) bool {
	lower, lowerOK := asRatDefinite(lowerExpr)
	upper, upperOK := asRatDefinite(upperExpr)
	if !lowerOK || !upperOK {
		return definiteFallbackHasNonRationalBoundRisk(expr, variable)
	}
	if lower.Cmp(upper) > 0 {
		lower, upper = upper, lower
	}
	return definiteFallbackExprHasSingularityRisk(expr, variable, lower, upper)
}

func definiteFallbackHasNonRationalBoundRisk(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	switch t := expr.(type) {
	case *ast.UnaryExpr:
		return t != nil && definiteFallbackHasNonRationalBoundRisk(t.Expr, variable)
	case *ast.BinaryExpr:
		if t == nil {
			return false
		}
		if t.Op == ast.BinaryDiv && containsSymbolName(t.Right, variable) {
			return true
		}
		if t.Op == ast.BinaryPow {
			if exp, ok := asRatDefinite(t.Right); ok && exp.Sign() < 0 && containsSymbolName(t.Left, variable) {
				return true
			}
		}
		return definiteFallbackHasNonRationalBoundRisk(t.Left, variable) || definiteFallbackHasNonRationalBoundRisk(t.Right, variable)
	case *ast.CallExpr:
		if t == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(t.Callee.Name))
		if containsSymbolName(t, variable) {
			switch name {
			case "log", "ln", "tan", "cot", "sec", "csc", "coth", "csch":
				return true
			}
			if definiteCallIsGammaFamily(name) {
				return true
			}
		}
		for _, arg := range t.Args {
			if definiteFallbackHasNonRationalBoundRisk(arg, variable) {
				return true
			}
		}
	}
	return false
}

func definiteFallbackExprHasSingularityRisk(expr ast.Expr, variable string, lower, upper *big.Rat) bool {
	if expr == nil {
		return false
	}
	switch t := expr.(type) {
	case *ast.UnaryExpr:
		return t != nil && definiteFallbackExprHasSingularityRisk(t.Expr, variable, lower, upper)
	case *ast.BinaryExpr:
		if t == nil {
			return false
		}
		if t.Op == ast.BinaryDiv && definiteExprMayVanishOnInterval(t.Right, variable, lower, upper) {
			return true
		}
		if t.Op == ast.BinaryPow {
			if exp, ok := asRatDefinite(t.Right); ok && exp.Sign() < 0 && definiteExprMayVanishOnInterval(t.Left, variable, lower, upper) {
				return true
			}
		}
		return definiteFallbackExprHasSingularityRisk(t.Left, variable, lower, upper) || definiteFallbackExprHasSingularityRisk(t.Right, variable, lower, upper)
	case *ast.CallExpr:
		if t == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(t.Callee.Name))
		if len(t.Args) > 0 {
			switch name {
			case "log", "ln":
				if definiteExprMayBeNonPositiveOnInterval(t.Args[0], variable, lower, upper) {
					return true
				}
			case "tan", "cot", "sec", "csc":
				if containsSymbolName(t.Args[0], variable) {
					return true
				}
			case "coth", "csch":
				// Poles where sinh of the argument vanishes: for a real argument, at its zeros
				// (Ferratica-8w343).
				if definiteExprMayVanishOnInterval(t.Args[0], variable, lower, upper) {
					return true
				}
			}
			// gamma, digamma and polygamma have poles at the non-positive integers.
			if definiteCallIsGammaFamily(name) && definiteExprMayBeNonPositiveOnInterval(t.Args[len(t.Args)-1], variable, lower, upper) {
				return true
			}
		}
		for _, arg := range t.Args {
			if definiteFallbackExprHasSingularityRisk(arg, variable, lower, upper) {
				return true
			}
		}
	}
	return false
}

// definiteCallIsGammaFamily reports whether name is a function with poles at the non-positive
// integers of its (last) argument.
func definiteCallIsGammaFamily(name string) bool {
	switch name {
	case "gamma", "digamma", "psi", "polygamma", "lgamma", "loggamma":
		return true
	}
	return false
}

func definiteExprMayVanishOnInterval(expr ast.Expr, variable string, lower, upper *big.Rat) bool {
	coeffs, ok := definitePolynomialCoeffs(expr, variable)
	if ok {
		return definitePolynomialMayVanishOnInterval(coeffs, lower, upper)
	}
	if definiteExprProvablyPositiveOnInterval(expr, variable, lower, upper) {
		return false
	}
	return containsSymbolName(expr, variable)
}

func definiteExprMayBeNonPositiveOnInterval(expr ast.Expr, variable string, lower, upper *big.Rat) bool {
	coeffs, ok := definitePolynomialCoeffs(expr, variable)
	if !ok {
		if definiteExprProvablyPositiveOnInterval(expr, variable, lower, upper) {
			return false
		}
		return containsSymbolName(expr, variable)
	}
	return definitePolynomialMayBeNonPositiveOnInterval(coeffs, lower, upper)
}

// definiteExprProvablyPositiveOnInterval reports whether expr is a positive real number at every
// point of [lower, upper], by structure alone:
//
//   - a polynomial with rational coefficients that has no zero and is positive there;
//   - exp(u) and cosh(u) for a polynomial u with rational coefficients (u is real, so
//     exp u > 0 and cosh u >= 1);
//   - a sum, product or quotient of such expressions, and a rational power of one.
//
// Anything else is not claimed. It lets the fallback accept log(cosh(x)) and a divisor
// exp(2*x) + 1, which it used to treat as possibly singular.
func definiteExprProvablyPositiveOnInterval(expr ast.Expr, variable string, lower, upper *big.Rat) bool {
	if expr == nil {
		return false
	}
	if coeffs, ok := definitePolynomialCoeffs(expr, variable); ok {
		return !definitePolynomialMayBeNonPositiveOnInterval(coeffs, lower, upper)
	}
	switch t := expr.(type) {
	case *ast.UnaryExpr:
		return t != nil && t.Op == ast.UnaryPlus && definiteExprProvablyPositiveOnInterval(t.Expr, variable, lower, upper)
	case *ast.BinaryExpr:
		if t == nil {
			return false
		}
		switch t.Op {
		case ast.BinaryAdd, ast.BinaryMul, ast.BinaryDiv:
			return definiteExprProvablyPositiveOnInterval(t.Left, variable, lower, upper) &&
				definiteExprProvablyPositiveOnInterval(t.Right, variable, lower, upper)
		case ast.BinaryPow:
			if _, ok := asRatDefinite(t.Right); ok {
				return definiteExprProvablyPositiveOnInterval(t.Left, variable, lower, upper)
			}
		}
	case *ast.CallExpr:
		if t == nil || t.Callee == nil || len(t.Args) != 1 {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(t.Callee.Name)) {
		case "exp", "cosh":
			_, ok := definitePolynomialCoeffs(t.Args[0], variable)
			return ok
		}
	}
	return false
}

func definitePolynomialCoeffs(expr ast.Expr, variable string) (map[int]*big.Rat, bool) {
	if expr == nil {
		return nil, false
	}
	switch t := expr.(type) {
	case *ast.NumberLiteral:
		if t == nil || t.Value == nil {
			return nil, false
		}
		return map[int]*big.Rat{0: new(big.Rat).Set(t.Value)}, true
	case *ast.Symbol:
		if t == nil {
			return nil, false
		}
		if t.Name == variable {
			return map[int]*big.Rat{1: big.NewRat(1, 1)}, true
		}
		return nil, false
	case *ast.UnaryExpr:
		if t == nil {
			return nil, false
		}
		inner, ok := definitePolynomialCoeffs(t.Expr, variable)
		if !ok {
			return nil, false
		}
		if t.Op == ast.UnaryMinus {
			return definitePolyScale(inner, big.NewRat(-1, 1)), true
		}
		return inner, true
	case *ast.BinaryExpr:
		if t == nil {
			return nil, false
		}
		left, lok := definitePolynomialCoeffs(t.Left, variable)
		right, rok := definitePolynomialCoeffs(t.Right, variable)
		switch t.Op {
		case ast.BinaryAdd:
			if !lok || !rok {
				return nil, false
			}
			return definitePolyAdd(left, right), true
		case ast.BinarySub:
			if !lok || !rok {
				return nil, false
			}
			return definitePolyAdd(left, definitePolyScale(right, big.NewRat(-1, 1))), true
		case ast.BinaryMul:
			if !lok || !rok {
				return nil, false
			}
			return definitePolyMul(left, right), true
		case ast.BinaryDiv:
			if !lok || !rok {
				return nil, false
			}
			if c, ok := definitePolyConstant(right); ok && c.Sign() != 0 {
				return definitePolyScale(left, new(big.Rat).Inv(c)), true
			}
			return nil, false
		case ast.BinaryPow:
			if !lok {
				return nil, false
			}
			n, ok := definiteNonNegativeInteger(t.Right)
			if !ok {
				return nil, false
			}
			return definitePolyPow(left, n), true
		}
	}
	return nil, false
}

func definiteNonNegativeInteger(expr ast.Expr) (int, bool) {
	r, ok := asRatDefinite(expr)
	if !ok || !r.IsInt() || r.Sign() < 0 || !r.Num().IsInt64() {
		return 0, false
	}
	n := r.Num().Int64()
	if n > 32 {
		return 0, false
	}
	return int(n), true
}

func definitePolyConstant(poly map[int]*big.Rat) (*big.Rat, bool) {
	c := big.NewRat(0, 1)
	for deg, coeff := range poly {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		if deg != 0 {
			return nil, false
		}
		c = new(big.Rat).Set(coeff)
	}
	return c, true
}

func definitePolyAdd(a, b map[int]*big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(a)+len(b))
	for deg, coeff := range a {
		if coeff != nil {
			out[deg] = new(big.Rat).Set(coeff)
		}
	}
	for deg, coeff := range b {
		if coeff == nil {
			continue
		}
		if out[deg] == nil {
			out[deg] = new(big.Rat)
		}
		out[deg].Add(out[deg], coeff)
	}
	return definitePolyTrim(out)
}

func definitePolyScale(poly map[int]*big.Rat, scale *big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(poly))
	for deg, coeff := range poly {
		if coeff != nil {
			out[deg] = new(big.Rat).Mul(coeff, scale)
		}
	}
	return definitePolyTrim(out)
}

func definitePolyMul(a, b map[int]*big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat)
	for da, ca := range a {
		if ca == nil || ca.Sign() == 0 {
			continue
		}
		for db, cb := range b {
			if cb == nil || cb.Sign() == 0 {
				continue
			}
			deg := da + db
			if out[deg] == nil {
				out[deg] = new(big.Rat)
			}
			out[deg].Add(out[deg], new(big.Rat).Mul(ca, cb))
		}
	}
	return definitePolyTrim(out)
}

func definitePolyPow(poly map[int]*big.Rat, n int) map[int]*big.Rat {
	out := map[int]*big.Rat{0: big.NewRat(1, 1)}
	for i := 0; i < n; i++ {
		out = definitePolyMul(out, poly)
	}
	return out
}

func definitePolyTrim(poly map[int]*big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(poly))
	for deg, coeff := range poly {
		if coeff != nil && coeff.Sign() != 0 {
			out[deg] = coeff
		}
	}
	if len(out) == 0 {
		out[0] = big.NewRat(0, 1)
	}
	return out
}

func definitePolynomialMayVanishOnInterval(poly map[int]*big.Rat, lower, upper *big.Rat) bool {
	deg := definitePolyDegree(poly)
	switch deg {
	case 0:
		c := definitePolyCoeff(poly, 0)
		return c.Sign() == 0
	case 1:
		a := definitePolyCoeff(poly, 1)
		b := definitePolyCoeff(poly, 0)
		if a.Sign() == 0 {
			return b.Sign() == 0
		}
		root := new(big.Rat).Neg(b)
		root.Quo(root, a)
		return definiteRatInClosedInterval(root, lower, upper)
	case 2:
		a := definitePolyCoeff(poly, 2)
		b := definitePolyCoeff(poly, 1)
		c := definitePolyCoeff(poly, 0)
		if a.Sign() == 0 {
			return definitePolynomialMayVanishOnInterval(map[int]*big.Rat{1: b, 0: c}, lower, upper)
		}
		disc := new(big.Rat).Mul(b, b)
		disc.Sub(disc, new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)))
		if disc.Sign() < 0 {
			return false
		}
		if disc.Sign() == 0 {
			root := new(big.Rat).Neg(b)
			root.Quo(root, new(big.Rat).Mul(big.NewRat(2, 1), a))
			return definiteRatInClosedInterval(root, lower, upper)
		}
		return true
	default:
		return true
	}
}

func definitePolynomialMayBeNonPositiveOnInterval(poly map[int]*big.Rat, lower, upper *big.Rat) bool {
	deg := definitePolyDegree(poly)
	switch deg {
	case 0:
		return definitePolyCoeff(poly, 0).Sign() <= 0
	case 1:
		return definitePolyEval(poly, lower).Sign() <= 0 || definitePolyEval(poly, upper).Sign() <= 0
	case 2:
		a := definitePolyCoeff(poly, 2)
		b := definitePolyCoeff(poly, 1)
		c := definitePolyCoeff(poly, 0)
		if a.Sign() == 0 {
			return definitePolynomialMayBeNonPositiveOnInterval(map[int]*big.Rat{1: b, 0: c}, lower, upper)
		}
		disc := new(big.Rat).Mul(b, b)
		disc.Sub(disc, new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)))
		if disc.Sign() < 0 {
			return a.Sign() < 0
		}
		if definitePolyEval(poly, lower).Sign() <= 0 || definitePolyEval(poly, upper).Sign() <= 0 {
			return true
		}
		return disc.Sign() >= 0
	default:
		return true
	}
}

func definitePolyDegree(poly map[int]*big.Rat) int {
	deg := -1
	for d, coeff := range poly {
		if coeff != nil && coeff.Sign() != 0 && d > deg {
			deg = d
		}
	}
	if deg < 0 {
		return 0
	}
	return deg
}

func definitePolyCoeff(poly map[int]*big.Rat, degree int) *big.Rat {
	if c := poly[degree]; c != nil {
		return new(big.Rat).Set(c)
	}
	return big.NewRat(0, 1)
}

func definitePolyEval(poly map[int]*big.Rat, x *big.Rat) *big.Rat {
	total := big.NewRat(0, 1)
	for deg, coeff := range poly {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		term := new(big.Rat).Set(coeff)
		for i := 0; i < deg; i++ {
			term.Mul(term, x)
		}
		total.Add(total, term)
	}
	return total
}

func definiteRatInClosedInterval(x, lower, upper *big.Rat) bool {
	return x.Cmp(lower) >= 0 && x.Cmp(upper) <= 0
}

// definiteIntegrateSpecialCasesStringParsed is the value of a curated family. A family that does not hold
// under the assumptions is no match (definite_family_conditions.go).
func definiteIntegrateSpecialCasesStringParsed(parsed ast.Expr, variable, lower, upper string, upperExpr ast.Expr) (string, bool, error) {
	value, ok, err := definiteCuratedFamilyValue(parsed, variable, lower, upper, upperExpr)
	if ok && err == nil {
		if _, holds := definiteFamilyConditions(parsed, variable, upperExpr); !holds {
			return "", false, nil
		}
	}
	return value, ok, err
}

func definiteCuratedFamilyValue(parsed ast.Expr, variable, lower, upper string, upperExpr ast.Expr) (string, bool, error) {
	if !isZeroBound(lower) {
		return "", false, nil
	}

	if isOneBound(upper) {
		if out, ok := tryDefiniteUnitMonomialRecurrence(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteDigammaDifferenceUnitInterval(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteBetaFamily(parsed, variable, "1"); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteQuadraticLogRational(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteLogRationalPolyLog(parsed, variable); ok {
			return out, true, nil
		}
		return "", false, nil
	}

	if isInfiniteBound(upper) {
		if out, ok := tryDefiniteFresnelConstantHalfline(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteBoyadzhievScopedHalfline(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteHyperbolicBetaHalfline(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteDigammaDifferenceHalfline(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteGammaLogMoment(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefinitePoissonKernelHalfline(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteCosPowerDifferenceHalfline(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteFrullani(parsed, variable); ok {
			return out, true, nil
		}
		return "", false, nil
	}

	if isPiOverTwoBoundExpr(upperExpr) {
		if out, ok := tryDefiniteChapter2LogTrigPiOverTwo(parsed, variable); ok {
			return out, true, nil
		}
		if out, ok := tryDefiniteTrigBetaPiOverTwo(parsed, variable); ok {
			return out, true, nil
		}
	}
	if isPiBoundExpr(upperExpr) {
		if out, ok := tryDefiniteChapter2LogTrigPi(parsed, variable); ok {
			return out, true, nil
		}
	}
	if out, ok := tryDefiniteBetaFamily(parsed, variable, ast.Format(upperExpr)); ok {
		return out, true, nil
	}
	if out, ok := tryDefiniteFiniteBoseEinstein(parsed, variable, upperExpr); ok {
		return out, true, nil
	}
	return "", false, nil
}

func tryDefiniteGammaLogMoment(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactorsDefinite(expr)
	if len(factors) == 0 {
		return "", false
	}

	var xExponent ast.Expr // the sum over all factors: x*x*exp(-x) (Ferratica-f77gt)
	logPow := 0
	var mu *big.Rat
	coeffTerms := make([]string, 0, 2)

	for _, f := range factors {
		if m, ok := extractExpPositiveDecayScale(f, variable); ok {
			if mu != nil {
				return "", false
			}
			mu = m
			continue
		}
		if e, ok := variablePowerExponent(f, variable); ok {
			xExponent = addExprDefinite(xExponent, e)
			continue
		}
		if n, ok := extractLogPower(f, variable); ok {
			logPow += n
			continue
		}

		if containsSymbolName(f, variable) {
			return "", false
		}
		coeffTerms = append(coeffTerms, definiteFactorText(f))
	}

	if mu == nil || mu.Sign() <= 0 || logPow < 0 || logPow > 4 {
		return "", false
	}

	alpha := addOneToExprString(xExponent) // x^(alpha-1)

	// The Gamma moment formula requires Re(alpha)>0. Without a conditional
	// result type, emit it only when the sign is certified.
	if !isPositiveDefiniteParameterString(alpha) {
		return "", false
	}

	moment := gammaMomentExpression(alpha, formatRatDefinite(mu), logPow)
	if moment == "" {
		return "", false
	}
	coeff := foldCoefficientTerms(coeffTerms)
	if coeff != "" {
		return multiplyFactors(coeff, moment), true
	}
	return moment, true
}

func flattenMulFactorsDefinite(expr ast.Expr) []ast.Expr {
	if expr == nil {
		return nil
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil && b.Op == ast.BinaryMul {
		left := flattenMulFactorsDefinite(b.Left)
		right := flattenMulFactorsDefinite(b.Right)
		out := make([]ast.Expr, 0, len(left)+len(right))
		out = append(out, left...)
		out = append(out, right...)
		return out
	}
	return []ast.Expr{expr}
}

func extractExpPositiveDecayScale(expr ast.Expr, variable string) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "exp") || len(call.Args) != 1 {
		return nil, false
	}
	k, ok := extractLinearScale(call.Args[0], variable)
	if !ok || k.Sign() >= 0 {
		return nil, false
	}
	return new(big.Rat).Neg(k), true
}

func extractGammaMomentAlphaFromPower(expr ast.Expr, variable string) (string, bool) {
	exponent, ok := variablePowerExponent(expr, variable)
	if !ok {
		return "", false
	}
	return addOneToExprString(exponent), true
}

// variablePowerExponent is the exponent e of x^e, 1 for x itself.
func variablePowerExponent(expr ast.Expr, variable string) (ast.Expr, bool) {
	return constantExponentOf(expr, variable, func(base ast.Expr) bool { return isSymbol(base, variable) })
}

// constantExponentOf is the exponent, free of the variable, to which expr raises a base that isBase
// accepts.
func constantExponentOf(expr ast.Expr, variable string, isBase func(ast.Expr) bool) (ast.Expr, bool) {
	if isBase(expr) {
		return ratExprDefinite(big.NewRat(1, 1)), true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isBase(pow.Left) || containsSymbolName(pow.Right, variable) {
		return nil, false
	}
	return pow.Right, true
}

func extractLogPower(expr ast.Expr, variable string) (int, bool) {
	if isLogOfVariable(expr, variable) {
		return 1, true
	}

	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isLogOfVariable(pow.Left, variable) {
		return 0, false
	}
	n, ok := asNonNegativeIntDefinite(pow.Right)
	if !ok {
		return 0, false
	}
	return n, true
}

func isLogOfVariable(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "log" && name != "ln" {
		return false
	}
	return isSymbol(call.Args[0], variable)
}

func asNonNegativeIntDefinite(expr ast.Expr) (int, bool) {
	r, ok := asRatDefinite(expr)
	if !ok || r == nil || !r.IsInt() || r.Sign() < 0 {
		return 0, false
	}
	if !r.Num().IsInt64() {
		return 0, false
	}
	return int(r.Num().Int64()), true
}

func addOneToExprString(expr ast.Expr) string {
	if expr == nil {
		return "1"
	}
	if r, ok := asRatDefinite(expr); ok {
		return formatRatDefinite(new(big.Rat).Add(r, big.NewRat(1, 1)))
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil {
		one := big.NewRat(1, 1)
		switch b.Op {
		case ast.BinarySub:
			if r, ok := asRatDefinite(b.Right); ok && r.Cmp(one) == 0 {
				return ast.Format(b.Left)
			}
		case ast.BinaryAdd:
			if r, ok := asRatDefinite(b.Right); ok {
				sum := new(big.Rat).Add(r, one)
				if sum.Sign() == 0 {
					return ast.Format(b.Left)
				}
				if sum.Sign() > 0 {
					return "(" + ast.Format(b.Left) + "+" + formatRatDefinite(sum) + ")"
				}
				return "(" + ast.Format(b.Left) + formatRatDefinite(sum) + ")"
			}
			if r, ok := asRatDefinite(b.Left); ok {
				sum := new(big.Rat).Add(r, one)
				if sum.Sign() == 0 {
					return ast.Format(b.Right)
				}
				if sum.Sign() > 0 {
					return "(" + formatRatDefinite(sum) + "+" + ast.Format(b.Right) + ")"
				}
				return "(" + formatRatDefinite(sum) + "+" + ast.Format(b.Right) + ")"
			}
		}
	}
	return "(" + ast.Format(expr) + "+1)"
}

func parseStringAsRat(s string) (*big.Rat, bool) {
	r := new(big.Rat)
	if _, ok := r.SetString(strings.TrimSpace(s)); !ok {
		return nil, false
	}
	return r, true
}

// definiteFactorText prints a coefficient as a factor of the product that foldCoefficientTerms and
// multiplyFactors join as text. A sum needs its parentheses there: the value of (a+b)*x^2*exp(-x)
// on [0, oo) is (a+b)*Gamma(3), not a+b*Gamma(3).
func definiteFactorText(f ast.Expr) string {
	text := ast.Format(f)
	switch n := f.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			return "(" + text + ")"
		}
	case *ast.ComplexLiteral:
		return "(" + text + ")"
	}
	return text
}

func foldCoefficientTerms(terms []string) string {
	if len(terms) == 0 {
		return ""
	}
	out := make([]string, 0, len(terms))
	for _, t := range terms {
		ts := strings.TrimSpace(t)
		if ts == "" || ts == "1" {
			continue
		}
		out = append(out, ts)
	}
	if len(out) == 0 {
		return ""
	}
	if len(out) == 1 {
		return out[0]
	}
	return strings.Join(out, "*")
}

func multiplyFactors(parts ...string) string {
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		ps := strings.TrimSpace(p)
		if ps == "" || ps == "1" {
			continue
		}
		out = append(out, ps)
	}
	if len(out) == 0 {
		return "1"
	}
	if len(out) == 1 {
		return out[0]
	}
	return strings.Join(out, "*")
}

func gammaMomentExpression(alpha, mu string, n int) string {
	alpha = strings.TrimSpace(alpha)
	mu = strings.TrimSpace(mu)
	if alpha == "" || mu == "" || n < 0 || n > 4 {
		return ""
	}

	base := "Gamma(" + alpha + ")"
	if mu != "1" {
		base = multiplyFactors(base, "("+mu+")^(-("+alpha+"))")
	}
	if n == 0 {
		return base
	}

	delta := "Digamma(" + alpha + ")"
	if mu != "1" {
		delta = "(" + delta + "-log(" + mu + "))"
	}
	pg1 := "PolyGamma(1," + alpha + ")"
	pg2 := "PolyGamma(2," + alpha + ")"
	pg3 := "PolyGamma(3," + alpha + ")"

	var poly string
	switch n {
	case 1:
		poly = delta
	case 2:
		poly = "((" + delta + ")^2+" + pg1 + ")"
	case 3:
		poly = "((" + delta + ")^3+3*(" + delta + ")*" + pg1 + "+" + pg2 + ")"
	case 4:
		poly = "((" + delta + ")^4+6*(" + delta + ")^2*" + pg1 + "+3*(" + pg1 + ")^2+4*(" + delta + ")*" + pg2 + "+" + pg3 + ")"
	default:
		return ""
	}
	return multiplyFactors(base, poly)
}

func containsSymbolName(expr ast.Expr, symbol string) bool {
	if expr == nil {
		return false
	}
	switch t := expr.(type) {
	case *ast.Symbol:
		return t != nil && t.Name == symbol
	case *ast.UnaryExpr:
		if t == nil {
			return false
		}
		return containsSymbolName(t.Expr, symbol)
	case *ast.BinaryExpr:
		if t == nil {
			return false
		}
		return containsSymbolName(t.Left, symbol) || containsSymbolName(t.Right, symbol)
	case *ast.CallExpr:
		if t == nil {
			return false
		}
		for _, arg := range t.Args {
			if containsSymbolName(arg, symbol) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func isZeroBound(s string) bool {
	t := strings.TrimSpace(strings.ToLower(s))
	return t == "0" || t == "+0" || t == "0.0"
}

func isInfiniteBound(s string) bool {
	t := strings.TrimSpace(strings.ToLower(s))
	switch t {
	case "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity", "oo", "+oo", "-oo", "∞", "+∞", "-∞":
		return true
	default:
		return false
	}
}

func isOneBound(s string) bool {
	t := strings.TrimSpace(strings.ToLower(s))
	return t == "1" || t == "+1" || t == "1.0"
}

func tryDefiniteCosPowerDifferenceHalfline(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot == nil || quot.Op != ast.BinaryDiv || !isSymbol(quot.Right, variable) {
		return "", false
	}

	num, ok := quot.Left.(*ast.BinaryExpr)
	if !ok || num == nil || num.Op != ast.BinarySub {
		return "", false
	}

	leftScale, leftPower, ok := extractCosPowerLinearScale(num.Left, variable)
	if !ok {
		return "", false
	}
	rightScale, rightPower, ok := extractCosPowerLinearScale(num.Right, variable)
	if !ok || leftPower != rightPower {
		return "", false
	}
	if leftScale.Sign() <= 0 || rightScale.Sign() <= 0 {
		return "", false
	}

	ratio := new(big.Rat).Quo(rightScale, leftScale)
	if ratio.Sign() <= 0 {
		return "", false
	}
	logTerm := "log(" + formatRatDefinite(ratio) + ")"

	if leftPower%2 == 1 {
		// Equation (5.13): odd powers give exactly log(b/a).
		return logTerm, true
	}

	n := leftPower / 2
	if n <= 0 {
		return "", false
	}
	sum := big.NewInt(0)
	for k := 0; k <= n-1; k++ {
		sum.Add(sum, new(big.Int).Binomial(int64(2*n), int64(k)))
	}
	numerator := new(big.Int).Mul(big.NewInt(2), sum)
	denominator := new(big.Int).Exp(big.NewInt(4), big.NewInt(int64(n)), nil)
	coeff := new(big.Rat).SetFrac(numerator, denominator)
	return applyRatPrefactor(logTerm, coeff), true
}

func extractCosPowerLinearScale(expr ast.Expr, variable string) (*big.Rat, int, bool) {
	if c, ok := extractCallLinearScale(expr, "cos", variable); ok {
		return c, 1, true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, 0, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || !exp.IsInt() || exp.Sign() <= 0 || !exp.Num().IsInt64() {
		return nil, 0, false
	}
	p := int(exp.Num().Int64())
	c, ok := extractCallLinearScale(pow.Left, "cos", variable)
	if !ok || c.Sign() <= 0 {
		return nil, 0, false
	}
	return c, p, true
}

func tryDefinitePoissonKernelHalfline(expr ast.Expr, variable string) (string, bool) {
	if out, ok := tryDefinitePoissonCosKernelHalfline(expr, variable); ok {
		return out, true
	}
	if out, ok := tryDefinitePoissonCosCosKernelHalfline(expr, variable); ok {
		return out, true
	}
	if out, ok := tryDefinitePoissonArctanKernelHalfline(expr, variable); ok {
		return out, true
	}
	return "", false
}

func tryDefiniteFresnelConstantHalfline(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "cos" && name != "sin" {
		return "", false
	}

	deg, coeff, ok := extractMonomialDegreeCoeffDefinite(call.Args[0], variable)
	if !ok || deg != 2 || coeff == nil || containsSymbolName(coeff, variable) {
		return "", false
	}
	if r, ok := asRatDefinite(coeff); ok && r.Sign() <= 0 {
		return "", false
	}

	a := ast.Format(coeff)
	if r, ok := asRatDefinite(coeff); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return "sqrt(pi/8)", true
	}
	// Example 4.2.3 / Eq. (5705) at alpha=2 with scale a>0:
	// ∫_0^∞ cos(a x^2) dx = ∫_0^∞ sin(a x^2) dx = sqrt(pi/(8a)).
	return "sqrt(pi/(8*(" + a + ")))", true
}

func tryDefiniteBoyadzhievScopedHalfline(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot == nil || quot.Op != ast.BinaryDiv {
		return "", false
	}

	logArg, ok := extractLogLikeArgumentDefinite(quot.Left)
	if !ok || !isOnePlusVariableDefinite(logArg, variable) {
		return "", false
	}

	pExpr, ok := extractVariableTimesOnePlusVariablePowerExponentDefinite(quot.Right, variable)
	if !ok || pExpr == nil || containsSymbolName(pExpr, variable) {
		return "", false
	}
	if r, ok := asRatDefinite(pExpr); ok && r.Sign() <= 0 {
		return "", false
	}

	// Special Techniques Example 5.3.1 via formula (5.19):
	// ∫_0^∞ log(1+x)/((1+x)^p x) dx = zeta(2,p) = PolyGamma(1,p), p>0.
	if pr, ok := asRatDefinite(pExpr); ok && pr.Cmp(big.NewRat(1, 1)) == 0 {
		return "pi^2/6", true
	}
	return "PolyGamma(1," + ast.Format(pExpr) + ")", true
}

func extractVariableTimesOnePlusVariablePowerExponentDefinite(expr ast.Expr, variable string) (ast.Expr, bool) {
	mul, ok := expr.(*ast.BinaryExpr)
	if !ok || mul == nil || mul.Op != ast.BinaryMul {
		return nil, false
	}

	onePlusFactor := ast.Expr(nil)
	switch {
	case isSymbol(mul.Left, variable):
		onePlusFactor = mul.Right
	case isSymbol(mul.Right, variable):
		onePlusFactor = mul.Left
	default:
		return nil, false
	}

	if isOnePlusVariableDefinite(onePlusFactor, variable) {
		return ratExprDefinite(big.NewRat(1, 1)), true
	}

	pow, ok := onePlusFactor.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isOnePlusVariableDefinite(pow.Left, variable) {
		return nil, false
	}
	if containsSymbolName(pow.Right, variable) {
		return nil, false
	}
	// Exponent p must be positive.
	if r, ok := asRatDefinite(pow.Right); ok {
		if r.Sign() <= 0 {
			return nil, false
		}
		return pow.Right, true
	}
	return pow.Right, true
}

func isOnePlusVariableDefinite(expr ast.Expr, variable string) bool {
	add, ok := expr.(*ast.BinaryExpr)
	if !ok || add == nil || add.Op != ast.BinaryAdd {
		return false
	}
	if c1, ok := asRatDefinite(add.Left); ok && c1.Cmp(big.NewRat(1, 1)) == 0 && isSymbol(add.Right, variable) {
		return true
	}
	if c1, ok := asRatDefinite(add.Right); ok && c1.Cmp(big.NewRat(1, 1)) == 0 && isSymbol(add.Left, variable) {
		return true
	}
	return false
}

func tryDefinitePoissonCosKernelHalfline(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot == nil || quot.Op != ast.BinaryDiv {
		return "", false
	}
	aExpr, ok := extractCosLinearScaleExpr(quot.Left, variable)
	if !ok || !isPositiveConstantWithRespectTo(aExpr, variable) {
		return "", false
	}
	xExpr, ok := extractQuadraticKernelParameterExpr(quot.Right, variable)
	if !ok || !isPositiveConstantWithRespectTo(xExpr, variable) {
		return "", false
	}

	x := ast.Format(xExpr)
	a := ast.Format(aExpr)
	return multiplyFactors(
		"pi/(2*("+x+"))",
		"exp(-("+a+")*("+x+"))",
	), true
}

func tryDefinitePoissonCosCosKernelHalfline(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactorsWithDivisionDefinite(expr)
	if len(factors) != 3 {
		return "", false
	}

	var alphaExpr, betaExpr ast.Expr
	var xExpr ast.Expr

	for _, f := range factors {
		if cExpr, ok := extractCosLinearScaleExpr(f, variable); ok {
			if betaExpr == nil {
				betaExpr = cExpr
			} else if alphaExpr == nil {
				alphaExpr = cExpr
			} else {
				return "", false
			}
			continue
		}
		if kExpr, ok := extractReciprocalQuadraticKernelParameterExpr(f, variable); ok {
			if xExpr != nil {
				return "", false
			}
			xExpr = kExpr
			continue
		}
		return "", false
	}
	if alphaExpr == nil || betaExpr == nil || xExpr == nil {
		return "", false
	}
	if !isPositiveConstantWithRespectTo(alphaExpr, variable) || !isPositiveConstantWithRespectTo(betaExpr, variable) || !isPositiveConstantWithRespectTo(xExpr, variable) {
		return "", false
	}
	if alphaRat, ok := asRatDefinite(alphaExpr); ok {
		if betaRat, ok := asRatDefinite(betaExpr); ok && alphaRat.Cmp(betaRat) > 0 {
			// Source guard for (5.6): 0 < alpha <= beta.
			return "", false
		}
	}

	x := ast.Format(xExpr)
	alpha := ast.Format(alphaExpr)
	beta := ast.Format(betaExpr)
	return multiplyFactors(
		"pi/(2*("+x+"))",
		"exp(-("+beta+")*("+x+"))",
		"cosh(("+alpha+")*("+x+"))",
	), true
}

func tryDefinitePoissonArctanKernelHalfline(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot == nil || quot.Op != ast.BinaryDiv {
		return "", false
	}
	call, ok := quot.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "arctan") || len(call.Args) != 1 {
		return "", false
	}
	alphaExpr, ok := extractLinearScaleExpr(call.Args[0], variable)
	if !ok || !isPositiveConstantWithRespectTo(alphaExpr, variable) {
		return "", false
	}

	denFactors := flattenMulFactorsDefinite(quot.Right)
	if len(denFactors) != 2 {
		return "", false
	}
	var kernelExpr ast.Expr
	hasVarFactor := false
	for _, f := range denFactors {
		if isSymbol(f, variable) {
			hasVarFactor = true
			continue
		}
		kernelExpr = f
	}
	if !hasVarFactor || kernelExpr == nil {
		return "", false
	}
	xExpr, ok := extractQuadraticKernelParameterExpr(kernelExpr, variable)
	if !ok || !isPositiveConstantWithRespectTo(xExpr, variable) {
		return "", false
	}

	x := ast.Format(xExpr)
	alpha := ast.Format(alphaExpr)
	return "(pi/2)*log(1+(" + alpha + ")*(" + x + "))/(" + "(" + x + ")^2" + ")", true
}

func extractReciprocalQuadraticKernelParameterExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Cmp(big.NewRat(-1, 1)) != 0 {
		return nil, false
	}
	return extractQuadraticKernelParameterExpr(pow.Left, variable)
}

func extractQuadraticKernelParameterExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	add, ok := expr.(*ast.BinaryExpr)
	if !ok || add == nil || add.Op != ast.BinaryAdd {
		return nil, false
	}
	if isVariableSquare(add.Left, variable) {
		return extractConstantSquareBase(add.Right, variable)
	}
	if isVariableSquare(add.Right, variable) {
		return extractConstantSquareBase(add.Left, variable)
	}
	return nil, false
}

func isVariableSquare(expr ast.Expr, variable string) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return false
	}
	exp, ok := asRatDefinite(pow.Right)
	return ok && exp.Cmp(big.NewRat(2, 1)) == 0 && isSymbol(pow.Left, variable)
}

func extractConstantSquareBase(expr ast.Expr, variable string) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Cmp(big.NewRat(2, 1)) != 0 {
		return nil, false
	}
	if containsSymbolName(pow.Left, variable) {
		return nil, false
	}
	return pow.Left, true
}

func extractCosLinearScaleExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "cos") || len(call.Args) != 1 {
		return nil, false
	}
	return extractLinearScaleExpr(call.Args[0], variable)
}

func isPositiveConstantWithRespectTo(expr ast.Expr, variable string) bool {
	if expr == nil || containsSymbolName(expr, variable) {
		return false
	}
	if r, ok := asRatDefinite(expr); ok {
		return r.Sign() > 0
	}
	return true
}

type frullaniFamily int

const (
	frullaniUnknown frullaniFamily = iota
	frullaniExpNeg
	frullaniExpNegPower
	frullaniReciprocalAffinePower
	frullaniSech
	frullaniSechPower
	frullaniTanh
	frullaniArctanPower
)

type frullaniTerm struct {
	family frullaniFamily
	scale  *big.Rat
	// param is currently used only for reciprocal affine powers (the exponent p > 0).
	param *big.Rat
}

func tryDefiniteFrullani(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot.Op != ast.BinaryDiv {
		return "", false
	}
	if !isSymbol(quot.Right, variable) {
		return "", false
	}

	num, ok := quot.Left.(*ast.BinaryExpr)
	if !ok || num.Op != ast.BinarySub {
		return "", false
	}

	leftTerm, ok := extractFrullaniTerm(num.Left, variable)
	if !ok {
		return "", false
	}
	rightTerm, ok := extractFrullaniTerm(num.Right, variable)
	if !ok {
		return "", false
	}
	if leftTerm.family != rightTerm.family {
		return "", false
	}
	if frullaniFamilyRequiresMatchingParam(leftTerm.family) {
		if leftTerm.param == nil || rightTerm.param == nil || leftTerm.param.Cmp(rightTerm.param) != 0 {
			return "", false
		}
	}
	if leftTerm.scale == nil || rightTerm.scale == nil {
		return "", false
	}
	if leftTerm.scale.Sign() <= 0 || rightTerm.scale.Sign() <= 0 {
		return "", false
	}

	ratio := new(big.Rat).Quo(rightTerm.scale, leftTerm.scale)
	if ratio.Sign() <= 0 {
		return "", false
	}
	if leftTerm.family == frullaniArctanPower {
		return frullaniArctanPowerResult(leftTerm, rightTerm)
	}

	f0, fInf, ok := frullaniEndpointValues(leftTerm.family)
	if !ok {
		return "", false
	}
	if f0 == nil || fInf == nil {
		return "", false
	}
	coeff := new(big.Rat).Sub(f0, fInf)
	if leftTerm.family == frullaniExpNegPower {
		if leftTerm.param == nil || leftTerm.param.Sign() <= 0 {
			return "", false
		}
		coeff.Quo(coeff, leftTerm.param)
	}

	return frullaniResult(coeff, ratio), true
}

func frullaniFamilyRequiresMatchingParam(f frullaniFamily) bool {
	switch f {
	case frullaniExpNegPower, frullaniReciprocalAffinePower, frullaniSechPower, frullaniArctanPower:
		return true
	default:
		return false
	}
}

func frullaniEndpointValues(f frullaniFamily) (*big.Rat, *big.Rat, bool) {
	switch f {
	case frullaniExpNeg:
		return big.NewRat(1, 1), big.NewRat(0, 1), true
	case frullaniExpNegPower:
		return big.NewRat(1, 1), big.NewRat(0, 1), true
	case frullaniReciprocalAffinePower:
		return big.NewRat(1, 1), big.NewRat(0, 1), true
	case frullaniSech:
		return big.NewRat(1, 1), big.NewRat(0, 1), true
	case frullaniSechPower:
		return big.NewRat(1, 1), big.NewRat(0, 1), true
	case frullaniTanh:
		return big.NewRat(0, 1), big.NewRat(1, 1), true
	default:
		return nil, nil, false
	}
}

func frullaniResult(coeff, ratio *big.Rat) string {
	if coeff == nil || ratio == nil {
		return ""
	}
	logTerm := "log(" + formatRatDefinite(ratio) + ")"
	switch coeff.Cmp(big.NewRat(1, 1)) {
	case 0:
		return logTerm
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-(" + logTerm + ")"
	}
	return "(" + formatRatDefinite(coeff) + ")*(" + logTerm + ")"
}

func extractFrullaniTerm(expr ast.Expr, variable string) (*frullaniTerm, bool) {
	// arctan(a*x)^p, p > 0
	if c, p, ok := extractCallLinearScalePositivePower(expr, "arctan", variable); ok {
		return &frullaniTerm{
			family: frullaniArctanPower,
			scale:  c,
			param:  p,
		}, true
	}
	// exp(-a*x)
	if c, ok := extractExpNegativeScale(expr, variable); ok {
		return &frullaniTerm{
			family: frullaniExpNeg,
			scale:  c,
		}, true
	}
	// exp(-a*x^p), p > 0
	if c, p, ok := extractExpNegativeScalePower(expr, variable); ok {
		return &frullaniTerm{
			family: frullaniExpNegPower,
			scale:  c,
			param:  p,
		}, true
	}
	// (1+a*x)^(-p), p > 0
	if c, p, ok := extractReciprocalAffinePower(expr, variable); ok {
		return &frullaniTerm{
			family: frullaniReciprocalAffinePower,
			scale:  c,
			param:  p,
		}, true
	}
	// sech(a*x)
	if c, ok := extractCallLinearScale(expr, "sech", variable); ok {
		return &frullaniTerm{
			family: frullaniSech,
			scale:  c,
		}, true
	}
	// sech(a*x)^p, p > 0
	if c, p, ok := extractCallLinearScalePositivePower(expr, "sech", variable); ok {
		return &frullaniTerm{
			family: frullaniSechPower,
			scale:  c,
			param:  p,
		}, true
	}
	// tanh(a*x)
	if c, ok := extractCallLinearScale(expr, "tanh", variable); ok {
		return &frullaniTerm{
			family: frullaniTanh,
			scale:  c,
		}, true
	}
	return nil, false
}

func extractExpNegativeScale(expr ast.Expr, variable string) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "exp") || len(call.Args) != 1 {
		return nil, false
	}
	k, ok := extractLinearScale(call.Args[0], variable)
	if !ok || k.Sign() >= 0 {
		return nil, false
	}
	return new(big.Rat).Neg(k), true
}

func extractExpNegativeScalePower(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "exp") || len(call.Args) != 1 {
		return nil, nil, false
	}
	scale, p, ok := extractScaledVariablePower(call.Args[0], variable)
	if !ok || scale.Sign() >= 0 || p.Sign() <= 0 {
		return nil, nil, false
	}
	if p.Cmp(big.NewRat(1, 1)) == 0 {
		return nil, nil, false
	}
	return new(big.Rat).Neg(scale), p, true
}

func extractCallLinearScalePositivePower(expr ast.Expr, name, variable string) (*big.Rat, *big.Rat, bool) {
	if c, ok := extractCallLinearScale(expr, name, variable); ok {
		return c, big.NewRat(1, 1), true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, nil, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Sign() <= 0 {
		return nil, nil, false
	}
	c, ok := extractCallLinearScale(pow.Left, name, variable)
	if !ok {
		return nil, nil, false
	}
	return c, exp, true
}

func extractScaledVariablePower(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	if isSymbol(expr, variable) {
		return big.NewRat(1, 1), big.NewRat(1, 1), true
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil {
		switch u.Op {
		case ast.UnaryMinus:
			c, p, ok := extractScaledVariablePower(u.Expr, variable)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Neg(c), p, true
		case ast.UnaryPlus:
			return extractScaledVariablePower(u.Expr, variable)
		}
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return nil, nil, false
	}
	switch b.Op {
	case ast.BinaryPow:
		if !isSymbol(b.Left, variable) {
			return nil, nil, false
		}
		p, ok := asRatDefinite(b.Right)
		if !ok || p.Sign() <= 0 {
			return nil, nil, false
		}
		return big.NewRat(1, 1), p, true
	case ast.BinaryMul:
		if c, ok := asRatDefinite(b.Left); ok {
			baseC, p, ok := extractScaledVariablePower(b.Right, variable)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Mul(c, baseC), p, true
		}
		if c, ok := asRatDefinite(b.Right); ok {
			baseC, p, ok := extractScaledVariablePower(b.Left, variable)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Mul(c, baseC), p, true
		}
	case ast.BinaryDiv:
		if c, ok := asRatDefinite(b.Right); ok && c.Sign() != 0 {
			baseC, p, ok := extractScaledVariablePower(b.Left, variable)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Quo(baseC, c), p, true
		}
	}
	return nil, nil, false
}

func frullaniArctanPowerResult(left, right *frullaniTerm) (string, bool) {
	if left == nil || right == nil || left.scale == nil || right.scale == nil || left.param == nil {
		return "", false
	}
	if left.scale.Sign() <= 0 || right.scale.Sign() <= 0 || left.param.Sign() <= 0 {
		return "", false
	}
	coeff := "(pi/2)"
	if left.param.Cmp(big.NewRat(1, 1)) != 0 {
		coeff = "(pi/2)^(" + formatRatDefinite(left.param) + ")"
	}
	// Equation (5.14): (pi/2)^p * log(a/b), where a and b are left/right scales.
	logTerm := "log(" + formatRatDefinite(new(big.Rat).Quo(left.scale, right.scale)) + ")"
	return multiplyFactors(coeff, logTerm), true
}

func extractCallLinearScale(expr ast.Expr, name, variable string) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || !strings.EqualFold(call.Callee.Name, name) || len(call.Args) != 1 {
		return nil, false
	}
	c, ok := extractLinearScale(call.Args[0], variable)
	if !ok || c.Sign() <= 0 {
		return nil, false
	}
	return c, true
}

func extractReciprocalAffinePower(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return nil, nil, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Sign() >= 0 {
		return nil, nil, false
	}
	p := new(big.Rat).Neg(exp)
	if p.Sign() <= 0 {
		return nil, nil, false
	}
	scale, ok := extractAffineUnitScale(pow.Left, variable)
	if !ok || scale.Sign() <= 0 {
		return nil, nil, false
	}
	return scale, p, true
}

func extractAffineUnitScale(expr ast.Expr, variable string) (*big.Rat, bool) {
	// Expect 1 + c*x (or c*x + 1).
	add, ok := expr.(*ast.BinaryExpr)
	if !ok || add.Op != ast.BinaryAdd {
		return nil, false
	}
	if c1, ok := asRatDefinite(add.Left); ok && c1.Cmp(big.NewRat(1, 1)) == 0 {
		return extractLinearScale(add.Right, variable)
	}
	if c1, ok := asRatDefinite(add.Right); ok && c1.Cmp(big.NewRat(1, 1)) == 0 {
		return extractLinearScale(add.Left, variable)
	}
	return nil, false
}

func extractLinearScale(expr ast.Expr, variable string) (*big.Rat, bool) {
	// x
	if isSymbol(expr, variable) {
		return big.NewRat(1, 1), true
	}
	// -(linear term)
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil {
		switch u.Op {
		case ast.UnaryMinus:
			if k, ok := extractLinearScale(u.Expr, variable); ok {
				return new(big.Rat).Neg(k), true
			}
			return nil, false
		case ast.UnaryPlus:
			return extractLinearScale(u.Expr, variable)
		default:
			return nil, false
		}
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch b.Op {
	case ast.BinaryMul:
		if c, ok := asRatDefinite(b.Left); ok && isSymbol(b.Right, variable) {
			return c, true
		}
		if c, ok := asRatDefinite(b.Right); ok && isSymbol(b.Left, variable) {
			return c, true
		}
		if c, ok := asRatDefinite(b.Left); ok {
			if k, ok := extractLinearScale(b.Right, variable); ok {
				return new(big.Rat).Mul(c, k), true
			}
		}
		if c, ok := asRatDefinite(b.Right); ok {
			if k, ok := extractLinearScale(b.Left, variable); ok {
				return new(big.Rat).Mul(c, k), true
			}
		}
	case ast.BinaryDiv:
		if c, ok := asRatDefinite(b.Right); ok && c.Sign() != 0 {
			if k, ok := extractLinearScale(b.Left, variable); ok {
				return new(big.Rat).Quo(k, c), true
			}
		}
	}
	return nil, false
}

func isSymbol(expr ast.Expr, name string) bool {
	s, ok := expr.(*ast.Symbol)
	return ok && s != nil && s.Name == name
}

func asRatDefinite(expr ast.Expr) (*big.Rat, bool) {
	switch t := expr.(type) {
	case *ast.NumberLiteral:
		if t == nil || t.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(t.Value), true
	case *ast.UnaryExpr:
		if t == nil || t.Expr == nil {
			return nil, false
		}
		v, ok := asRatDefinite(t.Expr)
		if !ok {
			return nil, false
		}
		if t.Op == ast.UnaryMinus {
			return new(big.Rat).Neg(v), true
		}
		if t.Op == ast.UnaryPlus {
			return v, true
		}
	case *ast.BinaryExpr:
		if t == nil {
			return nil, false
		}
		l, lok := asRatDefinite(t.Left)
		r, rok := asRatDefinite(t.Right)
		if !lok || !rok {
			return nil, false
		}
		switch t.Op {
		case ast.BinaryAdd:
			return new(big.Rat).Add(l, r), true
		case ast.BinarySub:
			return new(big.Rat).Sub(l, r), true
		case ast.BinaryMul:
			return new(big.Rat).Mul(l, r), true
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(l, r), true
		}
	}
	return nil, false
}

func formatRatDefinite(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return r.Num().String() + "/" + r.Denom().String()
}

func tryDefiniteLogRationalPolyLog(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactorsWithDivisionDefinite(expr)
	if len(factors) == 0 {
		return "", false
	}

	logPow := 0
	var affineScale *big.Rat // denominator form: 1 + affineScale*x
	coeffTerms := make([]string, 0, 2)

	for _, f := range factors {
		if n, ok := extractLogPower(f, variable); ok {
			logPow += n
			continue
		}
		if c, ok := extractReciprocalAffineLinearScaleSigned(f, variable); ok {
			if affineScale != nil {
				return "", false
			}
			affineScale = c
			continue
		}
		if containsSymbolName(f, variable) {
			return "", false
		}
		coeffTerms = append(coeffTerms, definiteFactorText(f))
	}

	if affineScale == nil || affineScale.Sign() == 0 || logPow < 0 {
		return "", false
	}
	// Pole guard for denominator 1 + c*x on [0,1].
	// A pole appears in the interval iff c <= -1.
	if affineScale.Cmp(big.NewRat(-1, 1)) <= 0 {
		return "", false
	}

	n := logPow + 1
	if n <= 0 {
		return "", false
	}

	// Transform 1 + c*x into 1 - a*x with a = -c:
	// ∫_0^1 log(x)^m/(1-a*x) dx = (-1)^m m! PolyLog(m+1,a)/a.
	a := new(big.Rat).Neg(affineScale)
	if a.Sign() == 0 {
		return "", false
	}

	mFact := factorialAsRat(logPow)
	if logPow%2 == 1 {
		mFact.Neg(mFact)
	}
	prefactor := new(big.Rat).Quo(mFact, a)

	core := fmt.Sprintf("PolyLog(%d,%s)", n, formatRatDefinite(a))
	if coeff := foldCoefficientTerms(coeffTerms); coeff != "" {
		core = multiplyFactors(coeff, core)
	}
	return applyRatPrefactor(core, prefactor), true
}

func flattenMulFactorsWithDivisionDefinite(expr ast.Expr) []ast.Expr {
	if expr == nil {
		return nil
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil {
		switch b.Op {
		case ast.BinaryMul:
			left := flattenMulFactorsWithDivisionDefinite(b.Left)
			right := flattenMulFactorsWithDivisionDefinite(b.Right)
			out := make([]ast.Expr, 0, len(left)+len(right))
			out = append(out, left...)
			out = append(out, right...)
			return out
		case ast.BinaryDiv:
			out := flattenMulFactorsWithDivisionDefinite(b.Left)
			inv := &ast.BinaryExpr{
				Op:    ast.BinaryPow,
				Left:  b.Right,
				Right: &ast.NumberLiteral{Value: big.NewRat(-1, 1)},
			}
			out = append(out, inv)
			return out
		}
	}
	return []ast.Expr{expr}
}

func extractReciprocalAffineLinearScaleSigned(expr ast.Expr, variable string) (*big.Rat, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Cmp(big.NewRat(-1, 1)) != 0 {
		return nil, false
	}
	return extractAffineUnitScaleSigned(pow.Left, variable)
}

func extractAffineUnitScaleSigned(expr ast.Expr, variable string) (*big.Rat, bool) {
	add, ok := expr.(*ast.BinaryExpr)
	if !ok || add == nil {
		return nil, false
	}
	switch add.Op {
	case ast.BinaryAdd:
		if c1, ok := asRatDefinite(add.Left); ok && c1.Cmp(big.NewRat(1, 1)) == 0 {
			return extractLinearScale(add.Right, variable)
		}
		if c1, ok := asRatDefinite(add.Right); ok && c1.Cmp(big.NewRat(1, 1)) == 0 {
			return extractLinearScale(add.Left, variable)
		}
	case ast.BinarySub:
		if c1, ok := asRatDefinite(add.Left); ok && c1.Cmp(big.NewRat(1, 1)) == 0 {
			if k, ok := extractLinearScale(add.Right, variable); ok {
				return new(big.Rat).Neg(k), true
			}
		}
	}
	return nil, false
}

func factorialAsRat(n int) *big.Rat {
	if n <= 1 {
		return big.NewRat(1, 1)
	}
	acc := big.NewInt(1)
	for i := 2; i <= n; i++ {
		acc.Mul(acc, big.NewInt(int64(i)))
	}
	return new(big.Rat).SetInt(acc)
}

func applyRatPrefactor(expr string, c *big.Rat) string {
	if c == nil || c.Sign() == 0 {
		return "0"
	}
	switch {
	case c.Cmp(big.NewRat(1, 1)) == 0:
		return expr
	case c.Cmp(big.NewRat(-1, 1)) == 0:
		return "-(" + expr + ")"
	default:
		return "(" + formatRatDefinite(c) + ")*(" + expr + ")"
	}
}

func tryDefiniteQuadraticLogRational(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactorsWithDivisionDefinite(expr)
	if len(factors) == 0 {
		return "", false
	}

	logPow := 0
	xPower := 0
	var linearCoeff ast.Expr // denominator is x^2 + linearCoeff*x + 1
	coeffTerms := make([]string, 0, 2)

	for _, f := range factors {
		if n, ok := extractLogPower(f, variable); ok {
			logPow += n
			continue
		}
		if c, ok := extractReciprocalUnitQuadraticLinearCoeffExpr(f, variable); ok {
			if linearCoeff != nil {
				return "", false
			}
			linearCoeff = c
			continue
		}
		if n, ok := extractVariableIntegerPowerDefinite(f, variable); ok {
			xPower += n
			continue
		}
		if containsSymbolName(f, variable) {
			return "", false
		}
		coeffTerms = append(coeffTerms, definiteFactorText(f))
	}

	if linearCoeff == nil || logPow != 1 || xPower < 0 || xPower > 1 {
		return "", false
	}

	core, ok := definiteQuadraticLogRationalCore(linearCoeff, xPower)
	if !ok {
		return "", false
	}
	if coeff := foldCoefficientTerms(coeffTerms); coeff != "" {
		core = multiplyFactors(coeff, "("+core+")")
	}
	return core, true
}

func definiteQuadraticLogRationalCore(linearCoeff ast.Expr, xPower int) (string, bool) {
	one := big.NewRat(1, 1)
	if cr, ok := asRatDefinite(linearCoeff); ok {
		// Domain/pole guard from source assumptions: this route only handles
		// irreducible quadratics x^2-2*a*x+1 with a^2 < 1.
		discriminant := new(big.Rat).Sub(new(big.Rat).Mul(cr, cr), big.NewRat(4, 1))
		if discriminant.Sign() >= 0 {
			return "", false
		}

		switch xPower {
		case 0:
			if cr.Cmp(one) == 0 {
				// 4.233.1 / (12.2.19)
				return "4*pi^2/27-(2/9)*PolyGamma(1,1/3)", true
			}
			if cr.Cmp(new(big.Rat).Neg(one)) == 0 {
				// 4.233.2 / (12.2.17)
				return "2*pi^2/9-(1/3)*PolyGamma(1,1/3)", true
			}
		case 1:
			if cr.Cmp(one) == 0 {
				// 4.233.3 / (12.2.20)
				return "-7*pi^2/54+(1/9)*PolyGamma(1,1/3)", true
			}
			if cr.Cmp(new(big.Rat).Neg(one)) == 0 {
				// 4.233.4 / (12.2.21)
				return "5*pi^2/36-(1/6)*PolyGamma(1,1/3)", true
			}
		}
	}

	if xPower != 0 {
		return "", false
	}

	// Generic irreducible family (12.3.6):
	// g(a) = -Cl_2(arccos(a))/sqrt(1-a^2), with denominator x^2 - 2*a*x + 1.
	aExpr := extractQuadraticCenterExpr(linearCoeff)
	if aExpr == nil {
		return "", false
	}
	a := ast.Format(aExpr)
	return "-(Cl_2(arccos(" + a + ")))/(sqrt(1-(" + a + ")^2))", true
}

func extractReciprocalUnitQuadraticLinearCoeffExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Cmp(big.NewRat(-1, 1)) != 0 {
		return nil, false
	}
	return extractUnitQuadraticLinearCoeffExpr(pow.Left, variable)
}

func extractUnitQuadraticLinearCoeffExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	terms := make([]signedExprDefinite, 0, 4)
	flattenAddTermsDefinite(expr, 1, &terms)
	if len(terms) == 0 {
		return nil, false
	}

	coeffByDegree := map[int]ast.Expr{
		0: ratExprDefinite(big.NewRat(0, 1)),
		1: ratExprDefinite(big.NewRat(0, 1)),
		2: ratExprDefinite(big.NewRat(0, 1)),
	}

	for _, st := range terms {
		deg, coeff, ok := extractMonomialDegreeCoeffDefinite(st.expr, variable)
		if !ok || deg < 0 || deg > 2 {
			return nil, false
		}
		if st.sign < 0 {
			coeff = negateExprDefinite(coeff)
		}
		coeffByDegree[deg] = addExprDefinite(coeffByDegree[deg], coeff)
	}

	if !isOneDefiniteExpr(coeffByDegree[0]) || !isOneDefiniteExpr(coeffByDegree[2]) {
		return nil, false
	}
	return coeffByDegree[1], true
}

type signedExprDefinite struct {
	expr ast.Expr
	sign int
}

func flattenAddTermsDefinite(expr ast.Expr, sign int, out *[]signedExprDefinite) {
	if expr == nil || sign == 0 {
		return
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil {
		switch b.Op {
		case ast.BinaryAdd:
			flattenAddTermsDefinite(b.Left, sign, out)
			flattenAddTermsDefinite(b.Right, sign, out)
			return
		case ast.BinarySub:
			flattenAddTermsDefinite(b.Left, sign, out)
			flattenAddTermsDefinite(b.Right, -sign, out)
			return
		}
	}
	*out = append(*out, signedExprDefinite{expr: expr, sign: sign})
}

func extractMonomialDegreeCoeffDefinite(expr ast.Expr, variable string) (int, ast.Expr, bool) {
	if expr == nil {
		return 0, nil, false
	}
	if !containsSymbolName(expr, variable) {
		return 0, expr, true
	}
	if isSymbol(expr, variable) {
		return 1, ratExprDefinite(big.NewRat(1, 1)), true
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil {
		deg, coeff, ok := extractMonomialDegreeCoeffDefinite(u.Expr, variable)
		if !ok {
			return 0, nil, false
		}
		switch u.Op {
		case ast.UnaryPlus:
			return deg, coeff, true
		case ast.UnaryMinus:
			return deg, negateExprDefinite(coeff), true
		default:
			return 0, nil, false
		}
	}
	if p, ok := expr.(*ast.BinaryExpr); ok && p != nil && p.Op == ast.BinaryPow && isSymbol(p.Left, variable) {
		exp, ok := asRatDefinite(p.Right)
		if !ok || !exp.IsInt() || exp.Sign() < 0 {
			return 0, nil, false
		}
		if !exp.Num().IsInt64() {
			return 0, nil, false
		}
		return int(exp.Num().Int64()), ratExprDefinite(big.NewRat(1, 1)), true
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return 0, nil, false
	}
	switch b.Op {
	case ast.BinaryMul:
		dl, cl, okL := extractMonomialDegreeCoeffDefinite(b.Left, variable)
		dr, cr, okR := extractMonomialDegreeCoeffDefinite(b.Right, variable)
		if !okL || !okR {
			return 0, nil, false
		}
		return dl + dr, multiplyExprDefinite(cl, cr), true
	case ast.BinaryDiv:
		if containsSymbolName(b.Right, variable) {
			return 0, nil, false
		}
		dn, cn, okN := extractMonomialDegreeCoeffDefinite(b.Left, variable)
		if !okN {
			return 0, nil, false
		}
		return dn, divideExprDefinite(cn, b.Right), true
	default:
		return 0, nil, false
	}
}

func extractVariableIntegerPowerDefinite(expr ast.Expr, variable string) (int, bool) {
	if isSymbol(expr, variable) {
		return 1, true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSymbol(pow.Left, variable) {
		return 0, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || !exp.IsInt() || exp.Sign() < 0 || !exp.Num().IsInt64() {
		return 0, false
	}
	return int(exp.Num().Int64()), true
}

func extractQuadraticCenterExpr(linearCoeff ast.Expr) ast.Expr {
	if linearCoeff == nil {
		return nil
	}
	if c, ok := asRatDefinite(linearCoeff); ok {
		return ratExprDefinite(new(big.Rat).Quo(new(big.Rat).Neg(c), big.NewRat(2, 1)))
	}

	// If linearCoeff = -2*a (or equivalent), return a directly.
	if fact, rest, ok := stripNumericFactorDefinite(linearCoeff); ok {
		if fact.Cmp(big.NewRat(-2, 1)) == 0 {
			return rest
		}
	}
	if u, ok := linearCoeff.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		if fact, rest, ok := stripNumericFactorDefinite(u.Expr); ok && fact.Cmp(big.NewRat(2, 1)) == 0 {
			return rest
		}
	}

	return divideExprDefinite(negateExprDefinite(linearCoeff), ratExprDefinite(big.NewRat(2, 1)))
}

func stripNumericFactorDefinite(expr ast.Expr) (*big.Rat, ast.Expr, bool) {
	if expr == nil {
		return nil, nil, false
	}
	if r, ok := asRatDefinite(expr); ok {
		return r, ratExprDefinite(big.NewRat(1, 1)), true
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil || b.Op != ast.BinaryMul {
		return nil, nil, false
	}
	if r, ok := asRatDefinite(b.Left); ok {
		return r, b.Right, true
	}
	if r, ok := asRatDefinite(b.Right); ok {
		return r, b.Left, true
	}
	return nil, nil, false
}

func isOneDefiniteExpr(expr ast.Expr) bool {
	r, ok := asRatDefinite(expr)
	return ok && r.Cmp(big.NewRat(1, 1)) == 0
}

func addExprDefinite(left, right ast.Expr) ast.Expr {
	if left == nil {
		return right
	}
	if right == nil {
		return left
	}
	if l, ok := asRatDefinite(left); ok && l.Sign() == 0 {
		return right
	}
	if r, ok := asRatDefinite(right); ok && r.Sign() == 0 {
		return left
	}
	if l, ok := asRatDefinite(left); ok {
		if r, ok := asRatDefinite(right); ok {
			return ratExprDefinite(new(big.Rat).Add(l, r))
		}
	}
	return &ast.BinaryExpr{Op: ast.BinaryAdd, Left: left, Right: right}
}

func normalizeDefiniteIntegrand(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}

	switch t := expr.(type) {
	case *ast.BinaryExpr:
		left := normalizeDefiniteIntegrand(t.Left)
		right := normalizeDefiniteIntegrand(t.Right)

		switch t.Op {
		case ast.BinaryDiv:
			if den, ok := normalizeDenominatorSubOne(right); ok {
				return &ast.BinaryExpr{
					Op:    ast.BinaryDiv,
					Left:  negateExprDefinite(left),
					Right: den,
				}
			}
		case ast.BinaryPow:
			if exp, ok := asRatDefinite(right); ok && exp.Cmp(big.NewRat(-1, 1)) == 0 {
				if den, ok := normalizeDenominatorSubOne(left); ok {
					recip := &ast.BinaryExpr{
						Op:    ast.BinaryPow,
						Left:  den,
						Right: right,
					}
					return multiplyExprDefinite(ratExprDefinite(big.NewRat(-1, 1)), recip)
				}
			}
		}

		return &ast.BinaryExpr{
			Op:    t.Op,
			Left:  left,
			Right: right,
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{
			Op:   t.Op,
			Expr: normalizeDefiniteIntegrand(t.Expr),
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = normalizeDefiniteIntegrand(a)
		}
		return &ast.CallExpr{
			Callee: t.Callee,
			Args:   args,
		}
	default:
		return expr
	}
}

func normalizeDenominatorSubOne(expr ast.Expr) (ast.Expr, bool) {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil || b.Op != ast.BinarySub {
		return nil, false
	}
	if c1, ok := asRatDefinite(b.Right); !ok || c1.Cmp(big.NewRat(1, 1)) != 0 {
		return nil, false
	}
	return &ast.BinaryExpr{
		Op:    ast.BinarySub,
		Left:  ratExprDefinite(big.NewRat(1, 1)),
		Right: b.Left,
	}, true
}

func isPiOverTwoBoundExpr(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil {
		if b.Op == ast.BinaryDiv && isSymbol(b.Left, "pi") {
			if d, ok := asRatDefinite(b.Right); ok && d.Cmp(big.NewRat(2, 1)) == 0 {
				return true
			}
		}
		if b.Op == ast.BinaryMul {
			if r, ok := asRatDefinite(b.Left); ok && r.Cmp(big.NewRat(1, 2)) == 0 && isSymbol(b.Right, "pi") {
				return true
			}
			if r, ok := asRatDefinite(b.Right); ok && r.Cmp(big.NewRat(1, 2)) == 0 && isSymbol(b.Left, "pi") {
				return true
			}
		}
	}
	return false
}

func isPiBoundExpr(expr ast.Expr) bool {
	return isSymbol(expr, "pi")
}

func tryDefiniteChapter2LogTrigPiOverTwo(expr ast.Expr, variable string) (string, bool) {
	arg, ok := extractLogLikeArgumentDefinite(expr)
	if !ok {
		return "", false
	}
	alphaExpr, ok := extractOnePlusAlphaTrigPowerDefinite(arg, variable, "sin", 2)
	if !ok || !isAlphaAtLeastMinusOneDefinite(alphaExpr, variable) {
		return "", false
	}
	alpha := ast.Format(alphaExpr)
	// Special Techniques (2.18): ∫_0^{pi/2} log(1+alpha*sin^2(theta)) dtheta
	return "pi*log((1+sqrt(1+(" + alpha + ")))/2)", true
}

func tryDefiniteChapter2LogTrigPi(expr ast.Expr, variable string) (string, bool) {
	if out, ok := tryDefiniteChapter2LogOverCosPi(expr, variable); ok {
		return out, true
	}
	if out, ok := tryDefiniteChapter2LogCosPi(expr, variable); ok {
		return out, true
	}
	if out, ok := tryDefiniteChapter2QuadraticLogCosPi(expr, variable); ok {
		return out, true
	}
	return "", false
}

func tryDefiniteChapter2LogOverCosPi(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot == nil || quot.Op != ast.BinaryDiv {
		return "", false
	}
	if !isTrigOfVariableDefinite(quot.Right, "cos", variable) {
		return "", false
	}
	arg, ok := extractLogLikeArgumentDefinite(quot.Left)
	if !ok {
		return "", false
	}
	alphaExpr, ok := extractOnePlusAlphaTrigPowerDefinite(arg, variable, "cos", 1)
	if !ok || !isAlphaWithinUnitIntervalDefinite(alphaExpr, variable) {
		return "", false
	}
	return "pi*arcsin(" + ast.Format(alphaExpr) + ")", true
}

func tryDefiniteChapter2LogCosPi(expr ast.Expr, variable string) (string, bool) {
	arg, ok := extractLogLikeArgumentDefinite(expr)
	if !ok {
		return "", false
	}
	alphaExpr, ok := extractOnePlusAlphaTrigPowerDefinite(arg, variable, "cos", 1)
	if !ok || !isAlphaWithinUnitIntervalDefinite(alphaExpr, variable) {
		return "", false
	}
	alpha := ast.Format(alphaExpr)
	// Special Techniques (2.21): ∫_0^pi log(1+alpha*cos(theta)) dtheta
	return "pi*log((1+sqrt(1-(" + alpha + ")^2))/2)", true
}

func tryDefiniteChapter2QuadraticLogCosPi(expr ast.Expr, variable string) (string, bool) {
	arg, ok := extractLogLikeArgumentDefinite(expr)
	if !ok {
		return "", false
	}
	alphaExpr, ok := extractOneMinusTwoAlphaCosPlusAlphaSquaredDefinite(arg, variable)
	if !ok {
		return "", false
	}
	alphaRat, ok := asRatDefinite(alphaExpr)
	if !ok {
		// Keep this path strict: numeric alpha only for piecewise branch selection.
		return "", false
	}
	absAlpha := new(big.Rat).Abs(new(big.Rat).Set(alphaRat))
	if absAlpha.Cmp(big.NewRat(1, 1)) < 0 {
		// Special Techniques (2.22): F(alpha)=0 for |alpha|<1.
		return "0", true
	}
	// Special Techniques (2.22): F(alpha)=pi*log(alpha^2) for |alpha|>=1.
	alpha := formatRatDefinite(alphaRat)
	return "pi*log((" + alpha + ")^2)", true
}

func extractLogLikeArgumentDefinite(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "log" && name != "ln" {
		return nil, false
	}
	return call.Args[0], true
}

func extractOnePlusAlphaTrigPowerDefinite(arg ast.Expr, variable, trigName string, trigPower int) (ast.Expr, bool) {
	terms := make([]signedExprDefinite, 0, 4)
	flattenAddTermsDefinite(arg, 1, &terms)
	if len(terms) == 0 {
		return nil, false
	}

	constant := big.NewRat(0, 1)
	var alpha ast.Expr

	for _, term := range terms {
		if r, ok := asRatDefinite(term.expr); ok {
			if term.sign >= 0 {
				constant.Add(constant, r)
			} else {
				constant.Sub(constant, r)
			}
			continue
		}

		coeff, ok := extractCoeffTimesTrigPowerDefinite(term.expr, variable, trigName, trigPower)
		if !ok || alpha != nil {
			return nil, false
		}
		if term.sign < 0 {
			coeff = negateExprDefinite(coeff)
		}
		if containsSymbolName(coeff, variable) {
			return nil, false
		}
		alpha = coeff
	}

	if constant.Cmp(big.NewRat(1, 1)) != 0 || alpha == nil {
		return nil, false
	}
	return alpha, true
}

func extractCoeffTimesTrigPowerDefinite(expr ast.Expr, variable, trigName string, trigPower int) (ast.Expr, bool) {
	if isTrigPowerOfVariableDefinite(expr, trigName, variable, trigPower) {
		return ratExprDefinite(big.NewRat(1, 1)), true
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil {
		coeff, ok := extractCoeffTimesTrigPowerDefinite(u.Expr, variable, trigName, trigPower)
		if !ok {
			return nil, false
		}
		switch u.Op {
		case ast.UnaryPlus:
			return coeff, true
		case ast.UnaryMinus:
			return negateExprDefinite(coeff), true
		default:
			return nil, false
		}
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return nil, false
	}
	switch b.Op {
	case ast.BinaryMul:
		if isTrigPowerOfVariableDefinite(b.Left, trigName, variable, trigPower) && !containsSymbolName(b.Right, variable) {
			return b.Right, true
		}
		if isTrigPowerOfVariableDefinite(b.Right, trigName, variable, trigPower) && !containsSymbolName(b.Left, variable) {
			return b.Left, true
		}
	case ast.BinaryDiv:
		if isTrigPowerOfVariableDefinite(b.Left, trigName, variable, trigPower) && !containsSymbolName(b.Right, variable) {
			return divideExprDefinite(ratExprDefinite(big.NewRat(1, 1)), b.Right), true
		}
	}
	return nil, false
}

func isTrigPowerOfVariableDefinite(expr ast.Expr, trigName, variable string, power int) bool {
	if power <= 0 {
		return false
	}
	if power == 1 {
		return isTrigOfVariableDefinite(expr, trigName, variable)
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Cmp(big.NewRat(int64(power), 1)) != 0 {
		return false
	}
	return isTrigOfVariableDefinite(pow.Left, trigName, variable)
}

func isTrigOfVariableDefinite(expr ast.Expr, trigName, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	return strings.EqualFold(call.Callee.Name, trigName) && isSymbol(call.Args[0], variable)
}

func isAlphaAtLeastMinusOneDefinite(alphaExpr ast.Expr, variable string) bool {
	if alphaExpr == nil || containsSymbolName(alphaExpr, variable) {
		return false
	}
	if r, ok := asRatDefinite(alphaExpr); ok {
		return r.Cmp(big.NewRat(-1, 1)) >= 0
	}
	if symbol, ok := symbolNameDefinite(alphaExpr); ok {
		return assumptionSymbolIsUnitInterval(symbol) || assumptionSymbolIsNonNegative(symbol)
	}
	return false
}

func isAlphaWithinUnitIntervalDefinite(alphaExpr ast.Expr, variable string) bool {
	if alphaExpr == nil || containsSymbolName(alphaExpr, variable) {
		return false
	}
	if r, ok := asRatDefinite(alphaExpr); ok {
		abs := new(big.Rat).Abs(new(big.Rat).Set(r))
		return abs.Cmp(big.NewRat(1, 1)) <= 0
	}
	if symbol, ok := symbolNameDefinite(alphaExpr); ok {
		return assumptionSymbolIsUnitInterval(symbol)
	}
	return false
}

func symbolNameDefinite(expr ast.Expr) (string, bool) {
	s, ok := expr.(*ast.Symbol)
	if !ok || s == nil || strings.TrimSpace(s.Name) == "" {
		return "", false
	}
	return s.Name, true
}

func isPositiveDefiniteParameterString(raw string) bool {
	expr, err := parseStandaloneExpr(raw)
	if err != nil {
		return false
	}
	return isPositiveDefiniteParameterExpr(expr)
}

func isPositiveDefiniteParameterExpr(expr ast.Expr) bool {
	if r, ok := asRatDefinite(expr); ok {
		return r.Sign() > 0
	}
	if symbol, ok := symbolNameDefinite(expr); ok {
		return assumptionSymbolIsPositive(symbol)
	}
	return false
}

func isNegativeDefiniteParameterExpr(expr ast.Expr) bool {
	if r, ok := asRatDefinite(expr); ok {
		return r.Sign() < 0
	}
	if symbol, ok := symbolNameDefinite(expr); ok {
		return assumptionSymbolIsNegative(symbol)
	}
	return false
}

func isUnitIntervalDefiniteParameterExpr(expr ast.Expr) bool {
	if r, ok := asRatDefinite(expr); ok {
		return r.Sign() >= 0 && r.Cmp(big.NewRat(1, 1)) <= 0
	}
	if symbol, ok := symbolNameDefinite(expr); ok {
		return assumptionSymbolIsUnitInterval(symbol)
	}
	return false
}

func isGreaterThanMinusOneDefiniteExpr(expr ast.Expr) bool {
	if r, ok := asRatDefinite(expr); ok {
		return r.Cmp(big.NewRat(-1, 1)) > 0
	}
	if symbol, ok := symbolNameDefinite(expr); ok {
		return assumptionSymbolIsNonNegative(symbol)
	}
	return false
}

func extractOneMinusTwoAlphaCosPlusAlphaSquaredDefinite(arg ast.Expr, variable string) (ast.Expr, bool) {
	terms := make([]signedExprDefinite, 0, 5)
	flattenAddTermsDefinite(arg, 1, &terms)
	if len(terms) < 3 {
		return nil, false
	}

	constant := big.NewRat(0, 1)
	var cosCoeff ast.Expr
	var squareBase ast.Expr

	for _, term := range terms {
		if r, ok := asRatDefinite(term.expr); ok {
			if term.sign >= 0 {
				constant.Add(constant, r)
			} else {
				constant.Sub(constant, r)
			}
			continue
		}

		if coeff, ok := extractCoeffTimesTrigPowerDefinite(term.expr, variable, "cos", 1); ok {
			if cosCoeff != nil {
				return nil, false
			}
			if term.sign < 0 {
				coeff = negateExprDefinite(coeff)
			}
			cosCoeff = coeff
			continue
		}

		if term.sign < 0 {
			return nil, false
		}
		base, ok := extractConstantSquareBase(term.expr, variable)
		if !ok || squareBase != nil {
			return nil, false
		}
		squareBase = base
	}

	if constant.Cmp(big.NewRat(1, 1)) != 0 || cosCoeff == nil || squareBase == nil {
		return nil, false
	}
	if !coeffMatchesNegativeDoubleDefinite(cosCoeff, squareBase) {
		return nil, false
	}
	if containsSymbolName(squareBase, variable) {
		return nil, false
	}
	return squareBase, true
}

func coeffMatchesNegativeDoubleDefinite(coeff, alpha ast.Expr) bool {
	if coeff == nil || alpha == nil {
		return false
	}
	if cr, ok := asRatDefinite(coeff); ok {
		if ar, ok := asRatDefinite(alpha); ok {
			want := new(big.Rat).Mul(big.NewRat(-2, 1), ar)
			return cr.Cmp(want) == 0
		}
	}
	target := multiplyExprDefinite(ratExprDefinite(big.NewRat(-2, 1)), alpha)
	return ast.Format(coeff) == ast.Format(target)
}

func tryDefiniteTrigBetaPiOverTwo(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactorsWithDivisionDefinite(expr)
	if len(factors) == 0 {
		return "", false
	}

	var sinExp ast.Expr
	var cosExp ast.Expr
	matched := false
	coeffTerms := make([]string, 0, 2)

	for _, f := range factors {
		if e, ok := extractUnaryFunctionPowerExponentDefinite(f, "sin", variable); ok {
			sinExp = addExprDefinite(sinExp, e)
			matched = true
			continue
		}
		if e, ok := extractUnaryFunctionPowerExponentDefinite(f, "cos", variable); ok {
			cosExp = addExprDefinite(cosExp, e)
			matched = true
			continue
		}
		if containsSymbolName(f, variable) {
			return "", false
		}
		coeffTerms = append(coeffTerms, definiteFactorText(f))
	}

	if !matched {
		return "", false
	}
	if sinExp == nil {
		sinExp = ratExprDefinite(big.NewRat(0, 1))
	}
	if cosExp == nil {
		cosExp = ratExprDefinite(big.NewRat(0, 1))
	}

	if !isGreaterThanMinusOneDefiniteExpr(sinExp) {
		return "", false
	}
	if !isGreaterThanMinusOneDefiniteExpr(cosExp) {
		return "", false
	}

	alpha := betaParamStringFromExpr(divideExprDefinite(addExprDefinite(sinExp, ratExprDefinite(big.NewRat(1, 1))), ratExprDefinite(big.NewRat(2, 1))))
	beta := betaParamStringFromExpr(divideExprDefinite(addExprDefinite(cosExp, ratExprDefinite(big.NewRat(1, 1))), ratExprDefinite(big.NewRat(2, 1))))
	core := multiplyFactors("1/2", completeBetaAsGammaRatio(alpha, beta))
	if coeff := foldCoefficientTerms(coeffTerms); coeff != "" {
		core = multiplyFactors(coeff, core)
	}
	return core, true
}

func tryDefiniteHyperbolicBetaHalfline(expr ast.Expr, variable string) (string, bool) {
	if out, ok := tryDefiniteTanhSechBetaHalfline(expr, variable); ok {
		return out, true
	}
	return tryDefiniteSinhCoshBetaHalfline(expr, variable)
}

func tryDefiniteTanhSechBetaHalfline(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactorsWithDivisionDefinite(expr)
	if len(factors) == 0 {
		return "", false
	}

	var tanhExp ast.Expr
	var sechExp ast.Expr
	matched := false
	coeffTerms := make([]string, 0, 2)

	for _, f := range factors {
		if e, ok := extractUnaryFunctionPowerExponentDefinite(f, "tanh", variable); ok {
			tanhExp = addExprDefinite(tanhExp, e)
			matched = true
			continue
		}
		if e, ok := extractUnaryFunctionPowerExponentDefinite(f, "sech", variable); ok {
			sechExp = addExprDefinite(sechExp, e)
			matched = true
			continue
		}
		if containsSymbolName(f, variable) {
			return "", false
		}
		coeffTerms = append(coeffTerms, definiteFactorText(f))
	}

	if !matched || sechExp == nil {
		return "", false
	}
	if tanhExp == nil {
		tanhExp = ratExprDefinite(big.NewRat(0, 1))
	}

	if !isGreaterThanMinusOneDefiniteExpr(tanhExp) {
		return "", false
	}
	if !isPositiveDefiniteParameterExpr(sechExp) {
		return "", false
	}

	alpha := betaParamStringFromExpr(divideExprDefinite(addExprDefinite(tanhExp, ratExprDefinite(big.NewRat(1, 1))), ratExprDefinite(big.NewRat(2, 1))))
	beta := betaParamStringFromExpr(divideExprDefinite(sechExp, ratExprDefinite(big.NewRat(2, 1))))
	core := multiplyFactors("1/2", completeBetaAsGammaRatio(alpha, beta))
	if coeff := foldCoefficientTerms(coeffTerms); coeff != "" {
		core = multiplyFactors(coeff, core)
	}
	return core, true
}

func tryDefiniteSinhCoshBetaHalfline(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactorsWithDivisionDefinite(expr)
	if len(factors) == 0 {
		return "", false
	}

	var sinhExp ast.Expr
	var coshExp ast.Expr
	matched := false
	coeffTerms := make([]string, 0, 2)

	for _, f := range factors {
		if e, ok := extractUnaryFunctionPowerExponentDefinite(f, "sinh", variable); ok {
			sinhExp = addExprDefinite(sinhExp, e)
			matched = true
			continue
		}
		if e, ok := extractUnaryFunctionPowerExponentDefinite(f, "cosh", variable); ok {
			coshExp = addExprDefinite(coshExp, e)
			matched = true
			continue
		}
		if containsSymbolName(f, variable) {
			return "", false
		}
		coeffTerms = append(coeffTerms, definiteFactorText(f))
	}

	if !matched || coshExp == nil {
		return "", false
	}
	if sinhExp == nil {
		sinhExp = ratExprDefinite(big.NewRat(0, 1))
	}

	if !isGreaterThanMinusOneDefiniteExpr(sinhExp) {
		return "", false
	}
	sum := addExprDefinite(sinhExp, coshExp)
	if !isNegativeDefiniteParameterExpr(sum) {
		return "", false
	}

	alpha := betaParamStringFromExpr(divideExprDefinite(addExprDefinite(sinhExp, ratExprDefinite(big.NewRat(1, 1))), ratExprDefinite(big.NewRat(2, 1))))
	beta := betaParamStringFromExpr(divideExprDefinite(negateExprDefinite(sum), ratExprDefinite(big.NewRat(2, 1))))
	core := multiplyFactors("1/2", completeBetaAsGammaRatio(alpha, beta))
	if coeff := foldCoefficientTerms(coeffTerms); coeff != "" {
		core = multiplyFactors(coeff, core)
	}
	return core, true
}

func extractUnaryFunctionPowerExponentDefinite(expr ast.Expr, fnName, variable string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if ok && call != nil && call.Callee != nil && strings.EqualFold(call.Callee.Name, fnName) && len(call.Args) == 1 && isSymbol(call.Args[0], variable) {
		return ratExprDefinite(big.NewRat(1, 1)), true
	}

	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	baseCall, ok := pow.Left.(*ast.CallExpr)
	if !ok || baseCall == nil || baseCall.Callee == nil || !strings.EqualFold(baseCall.Callee.Name, fnName) || len(baseCall.Args) != 1 || !isSymbol(baseCall.Args[0], variable) {
		return nil, false
	}
	if containsSymbolName(pow.Right, variable) {
		return nil, false
	}
	return pow.Right, true
}

func betaParamStringFromExpr(expr ast.Expr) string {
	if expr == nil {
		return "0"
	}
	if r, ok := asRatDefinite(expr); ok {
		return formatRatDefinite(r)
	}
	return ast.Format(expr)
}

func tryDefiniteFiniteBoseEinstein(expr ast.Expr, variable string, upper ast.Expr) (string, bool) {
	if upper == nil || containsSymbolName(upper, variable) {
		return "", false
	}
	if ur, ok := asRatDefinite(upper); ok && ur.Sign() < 0 {
		return "", false
	}

	factors := flattenMulFactorsWithDivisionDefinite(expr)
	if len(factors) == 0 {
		return "", false
	}

	xPower := 0
	var scale ast.Expr
	coeffTerms := make([]string, 0, 2)

	for _, f := range factors {
		if n, ok := extractVariableIntegerPowerDefinite(f, variable); ok {
			xPower += n
			continue
		}
		if s, ok := extractReciprocalOneMinusExpNegativeScaleExpr(f, variable); ok {
			if scale != nil {
				return "", false
			}
			scale = s
			continue
		}
		if containsSymbolName(f, variable) {
			return "", false
		}
		coeffTerms = append(coeffTerms, definiteFactorText(f))
	}

	if scale == nil || xPower != 1 {
		return "", false
	}
	if sr, ok := asRatDefinite(scale); ok && sr.Sign() <= 0 {
		return "", false
	}

	u := ast.Format(multiplyExprDefinite(scale, upper))
	core := "(1/2)*(" + u + ")^2-PolyLog(2,exp(-(" + u + ")))+pi^2/6-(" + u + ")*log(1-exp(-(" + u + ")))"
	if invSq := reciprocalSquareExprString(scale); invSq != "" {
		core = multiplyFactors(invSq, "("+core+")")
	}
	if coeff := foldCoefficientTerms(coeffTerms); coeff != "" {
		core = multiplyFactors(coeff, "("+core+")")
	}
	return core, true
}

func extractReciprocalOneMinusExpNegativeScaleExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exp, ok := asRatDefinite(pow.Right)
	if !ok || exp.Cmp(big.NewRat(-1, 1)) != 0 {
		return nil, false
	}
	return extractOneMinusExpNegativeScaleExpr(pow.Left, variable)
}

func reciprocalSquareExprString(expr ast.Expr) string {
	if expr == nil {
		return ""
	}
	if r, ok := asRatDefinite(expr); ok {
		if r.Sign() == 0 {
			return ""
		}
		sq := new(big.Rat).Mul(r, r)
		inv := new(big.Rat).Inv(sq)
		if inv.Cmp(big.NewRat(1, 1)) == 0 {
			return ""
		}
		return formatRatDefinite(inv)
	}
	s := ast.Format(expr)
	if s == "1" {
		return ""
	}
	return "(1/((" + s + ")^2))"
}

// definiteBetaExponents reads coefficient*x^a*(1-x)^b, where the coefficient does not hold the variable.
// An exponent is nil when there is no factor of its base.
func definiteBetaExponents(expr ast.Expr, variable string) (a, b ast.Expr, coefficient []string, ok bool) {
	// Each exponent is the sum over all factors: x*x is x^2 (Ferratica-f77gt).
	for _, f := range flattenMulFactorsWithDivisionDefinite(expr) {
		if e, ok := variablePowerExponent(f, variable); ok {
			a = addExprDefinite(a, e)
			continue
		}
		if e, ok := constantExponentOf(f, variable, func(base ast.Expr) bool { return isOneMinusVariable(base, variable) }); ok {
			b = addExprDefinite(b, e)
			continue
		}
		if containsSymbolName(f, variable) {
			return nil, nil, nil, false
		}
		coefficient = append(coefficient, definiteFactorText(f))
	}
	return a, b, coefficient, a != nil || b != nil
}

const definiteBetaMaxExponent = 1000

// definiteBetaIsElementary reports whether x^a*(1-x)^b has an elementary antiderivative: one of a and b
// is a whole number from 0 on, or one of a, b and a+b is an integer. For rational exponents there are no
// other cases (Chebyshev's theorem on binomial differentials). An exponent beyond definiteBetaMaxExponent
// is not reported: the value would be a fraction with that many digits.
func definiteBetaIsElementary(expr ast.Expr, variable string) bool {
	a, b, _, ok := definiteBetaExponents(expr, variable)
	if !ok {
		return false
	}
	var exponents []*big.Rat
	for _, e := range []ast.Expr{a, b} {
		if e == nil {
			e = ast.NewNumberLiteral(new(big.Rat)) // no such factor
		}
		q, ok := asRatDefinite(e)
		if !ok {
			continue
		}
		if new(big.Rat).Abs(q).Cmp(big.NewRat(definiteBetaMaxExponent, 1)) > 0 {
			return false
		}
		exponents = append(exponents, q)
	}
	for _, q := range exponents {
		if q.IsInt() && q.Sign() >= 0 {
			return true
		}
	}
	if len(exponents) < 2 {
		return false
	}
	return exponents[0].IsInt() || exponents[1].IsInt() || new(big.Rat).Add(exponents[0], exponents[1]).IsInt()
}

// definiteNamesNonElementary reports a value written with IncompleteBeta or a hypergeometric function.
func definiteNamesNonElementary(value string) bool {
	return strings.Contains(value, "IncompleteBeta(") || strings.Contains(value, "Hypergeometric")
}

func tryDefiniteBetaFamily(expr ast.Expr, variable, upper string) (string, bool) {
	xExponent, oneMinusXExponent, coeffTerms, ok := definiteBetaExponents(expr, variable)
	if !ok {
		return "", false
	}
	alpha := addOneToExprString(xExponent)        // x^(alpha-1)
	beta := addOneToExprString(oneMinusXExponent) // (1-x)^(beta-1)

	// Basic convergence guards near endpoints. Symbolic orders need explicit
	// assumptions before the unconditional Beta formula is safe to print.
	if !isPositiveDefiniteParameterString(alpha) {
		return "", false
	}
	if !isPositiveDefiniteParameterString(beta) {
		return "", false
	}

	core := ""
	switch strings.TrimSpace(upper) {
	case "1":
		core = completeBetaAsGammaRatio(alpha, beta)
	default:
		if ur, ok := parseStringAsRat(upper); ok {
			if ur.Sign() < 0 || ur.Cmp(big.NewRat(1, 1)) > 0 {
				return "", false
			}
		} else {
			upperExpr, err := parseStandaloneExpr(upper)
			if err != nil || !isUnitIntervalDefiniteParameterExpr(upperExpr) {
				return "", false
			}
		}
		core = fmt.Sprintf("IncompleteBeta(%s,%s,%s)", alpha, beta, upper)
	}

	if coeff := foldCoefficientTerms(coeffTerms); coeff != "" {
		core = multiplyFactors(coeff, core)
	}
	return core, true
}

func isOneMinusVariable(expr ast.Expr, variable string) bool {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil || b.Op != ast.BinarySub {
		return false
	}
	if c1, ok := asRatDefinite(b.Left); !ok || c1.Cmp(big.NewRat(1, 1)) != 0 {
		return false
	}
	return isSymbol(b.Right, variable)
}

func completeBetaAsGammaRatio(alpha, beta string) string {
	return multiplyFactors(
		"Gamma("+alpha+")",
		"Gamma("+beta+")",
		"(Gamma(("+alpha+")+("+beta+")))^(-1)",
	)
}

func tryDefiniteDigammaDifferenceUnitInterval(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot == nil || quot.Op != ast.BinaryDiv {
		return "", false
	}
	if !isOneMinusVariable(quot.Right, variable) {
		return "", false
	}

	num, ok := quot.Left.(*ast.BinaryExpr)
	if !ok || num == nil || num.Op != ast.BinarySub {
		return "", false
	}
	a, ok := extractGammaMomentAlphaFromPower(num.Left, variable)
	if !ok {
		return "", false
	}
	b, ok := extractGammaMomentAlphaFromPower(num.Right, variable)
	if !ok {
		return "", false
	}
	if !isPositiveDefiniteParameterString(a) {
		return "", false
	}
	if !isPositiveDefiniteParameterString(b) {
		return "", false
	}
	if a == b {
		return "0", true
	}
	return "Digamma(" + b + ")-Digamma(" + a + ")", true
}

func tryDefiniteDigammaDifferenceHalfline(expr ast.Expr, variable string) (string, bool) {
	quot, ok := expr.(*ast.BinaryExpr)
	if !ok || quot == nil || quot.Op != ast.BinaryDiv {
		return "", false
	}
	q, ok := extractOneMinusExpNegativeScaleExpr(quot.Right, variable)
	if !ok {
		return "", false
	}

	num, ok := quot.Left.(*ast.BinaryExpr)
	if !ok || num == nil || num.Op != ast.BinarySub {
		return "", false
	}
	a, ok := extractExpPositiveDecayScaleExpr(num.Left, variable)
	if !ok {
		return "", false
	}
	b, ok := extractExpPositiveDecayScaleExpr(num.Right, variable)
	if !ok {
		return "", false
	}
	if !isPositiveDefiniteParameterExpr(a) {
		return "", false
	}
	if !isPositiveDefiniteParameterExpr(b) {
		return "", false
	}
	if !isPositiveDefiniteParameterExpr(q) {
		return "", false
	}

	aOverQ := ratioExprString(a, q)
	bOverQ := ratioExprString(b, q)
	if aOverQ == "" || bOverQ == "" {
		return "", false
	}
	if aOverQ == bOverQ {
		return "0", true
	}

	core := "Digamma(" + bOverQ + ")-Digamma(" + aOverQ + ")"
	if invQ := reciprocalExprString(q); invQ != "" {
		return multiplyFactors(invQ, "("+core+")"), true
	}
	return core, true
}

func extractOneMinusExpNegativeScaleExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil || b.Op != ast.BinarySub {
		return nil, false
	}
	if c1, ok := asRatDefinite(b.Left); !ok || c1.Cmp(big.NewRat(1, 1)) != 0 {
		return nil, false
	}
	return extractExpPositiveDecayScaleExpr(b.Right, variable)
}

func extractExpPositiveDecayScaleExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "exp") || len(call.Args) != 1 {
		return nil, false
	}
	coeff, ok := extractLinearScaleExpr(call.Args[0], variable)
	if !ok {
		return nil, false
	}
	if kr, ok := asRatDefinite(coeff); ok {
		if kr.Sign() >= 0 {
			return nil, false
		}
		return ratExprDefinite(new(big.Rat).Neg(kr)), true
	}
	mag, ok := extractExplicitNegatedExpr(coeff)
	if !ok || mag == nil {
		return nil, false
	}
	if _, stillNeg := extractExplicitNegatedExpr(mag); stillNeg {
		return nil, false
	}
	if mr, ok := asRatDefinite(mag); ok && mr.Sign() <= 0 {
		return nil, false
	}
	return mag, true
}

func extractLinearScaleExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	if isSymbol(expr, variable) {
		return ratExprDefinite(big.NewRat(1, 1)), true
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil {
		k, ok := extractLinearScaleExpr(u.Expr, variable)
		if !ok {
			return nil, false
		}
		switch u.Op {
		case ast.UnaryPlus:
			return k, true
		case ast.UnaryMinus:
			return negateExprDefinite(k), true
		default:
			return nil, false
		}
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return nil, false
	}
	switch b.Op {
	case ast.BinaryMul:
		leftHas := containsSymbolName(b.Left, variable)
		rightHas := containsSymbolName(b.Right, variable)
		if leftHas == rightHas {
			return nil, false
		}
		if leftHas {
			k, ok := extractLinearScaleExpr(b.Left, variable)
			if !ok || containsSymbolName(b.Right, variable) {
				return nil, false
			}
			return multiplyExprDefinite(k, b.Right), true
		}
		k, ok := extractLinearScaleExpr(b.Right, variable)
		if !ok || containsSymbolName(b.Left, variable) {
			return nil, false
		}
		return multiplyExprDefinite(k, b.Left), true
	case ast.BinaryDiv:
		if containsSymbolName(b.Right, variable) {
			return nil, false
		}
		k, ok := extractLinearScaleExpr(b.Left, variable)
		if !ok {
			return nil, false
		}
		return divideExprDefinite(k, b.Right), true
	default:
		return nil, false
	}
}

func ratExprDefinite(r *big.Rat) ast.Expr {
	if r == nil {
		return &ast.NumberLiteral{Value: big.NewRat(0, 1)}
	}
	return &ast.NumberLiteral{Value: new(big.Rat).Set(r)}
}

func negateExprDefinite(expr ast.Expr) ast.Expr {
	if expr == nil {
		return ratExprDefinite(big.NewRat(0, 1))
	}
	if r, ok := asRatDefinite(expr); ok {
		return ratExprDefinite(new(big.Rat).Neg(r))
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil && b.Op == ast.BinarySub {
		return &ast.BinaryExpr{
			Op:    ast.BinarySub,
			Left:  b.Right,
			Right: b.Left,
		}
	}
	if mag, ok := extractExplicitNegatedExpr(expr); ok {
		return mag
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		return u.Expr
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: expr}
}

func multiplyExprDefinite(left, right ast.Expr) ast.Expr {
	if left == nil {
		return right
	}
	if right == nil {
		return left
	}
	if l, ok := asRatDefinite(left); ok {
		if l.Sign() == 0 {
			return ratExprDefinite(big.NewRat(0, 1))
		}
		if l.Cmp(big.NewRat(1, 1)) == 0 {
			return right
		}
	}
	if r, ok := asRatDefinite(right); ok {
		if r.Sign() == 0 {
			return ratExprDefinite(big.NewRat(0, 1))
		}
		if r.Cmp(big.NewRat(1, 1)) == 0 {
			return left
		}
	}
	return &ast.BinaryExpr{Op: ast.BinaryMul, Left: left, Right: right}
}

func divideExprDefinite(left, right ast.Expr) ast.Expr {
	if left == nil || right == nil {
		return nil
	}
	if r, ok := asRatDefinite(right); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return left
	}
	return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: left, Right: right}
}

func extractExplicitNegatedExpr(expr ast.Expr) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	if r, ok := asRatDefinite(expr); ok {
		if r.Sign() < 0 {
			return ratExprDefinite(new(big.Rat).Neg(r)), true
		}
		return nil, false
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		return u.Expr, true
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return nil, false
	}
	switch b.Op {
	case ast.BinaryMul:
		if mag, ok := extractExplicitNegativeFactor(b.Left); ok {
			return multiplyExprDefinite(mag, b.Right), true
		}
		if mag, ok := extractExplicitNegativeFactor(b.Right); ok {
			return multiplyExprDefinite(b.Left, mag), true
		}
	case ast.BinaryDiv:
		if mag, ok := extractExplicitNegativeFactor(b.Left); ok {
			return divideExprDefinite(mag, b.Right), true
		}
	}
	return nil, false
}

func extractExplicitNegativeFactor(expr ast.Expr) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	if r, ok := asRatDefinite(expr); ok && r.Sign() < 0 {
		return ratExprDefinite(new(big.Rat).Neg(r)), true
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		return u.Expr, true
	}
	return nil, false
}

func ratioExprString(num, den ast.Expr) string {
	if num == nil || den == nil {
		return ""
	}
	if nr, ok := asRatDefinite(num); ok {
		if dr, ok := asRatDefinite(den); ok && dr.Sign() != 0 {
			return formatRatDefinite(new(big.Rat).Quo(nr, dr))
		}
	}
	n := ast.Format(num)
	d := ast.Format(den)
	if n == d {
		return "1"
	}
	if d == "1" {
		return n
	}
	return "(" + n + ")/(" + d + ")"
}

func reciprocalExprString(expr ast.Expr) string {
	if expr == nil {
		return ""
	}
	if r, ok := asRatDefinite(expr); ok {
		if r.Sign() <= 0 || r.Cmp(big.NewRat(1, 1)) == 0 {
			return ""
		}
		return formatRatDefinite(new(big.Rat).Inv(r))
	}
	s := ast.Format(expr)
	if s == "1" {
		return ""
	}
	return "(1/(" + s + "))"
}

// tryDefiniteUnitMonomialRecurrence solves I_n = ∫_0^1 x^n dx using the
// first-order recurrence I_0=1, I_n = n/(n+1) I_{n-1}, returning 1/(n+1).
func tryDefiniteUnitMonomialRecurrence(expr ast.Expr, variable string) (string, bool) {
	if isSymbol(expr, variable) {
		return "1/2", true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSymbol(pow.Left, variable) {
		return "", false
	}
	if containsSymbolName(pow.Right, variable) {
		return "", false
	}
	if r, ok := asRatDefinite(pow.Right); ok && r.Cmp(big.NewRat(-1, 1)) <= 0 {
		return "", false
	}
	den := addOneToExprString(pow.Right)
	return "1/(" + den + ")", true
}

func unitMonomialRecurrenceValue(n int) *big.Rat {
	if n < 0 {
		return nil
	}
	val := big.NewRat(1, 1) // I_0
	for k := 1; k <= n; k++ {
		step := big.NewRat(int64(k), int64(k+1))
		val.Mul(val, step)
	}
	return val
}
