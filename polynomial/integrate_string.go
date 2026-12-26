package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"errors"
	"fmt"
	"slices"
	"strings"
	"time"
)

var polyMVToPolyOverFieldSafeFn = PolyMVToPolyOverFieldSafe

// IntegrateString parses an expression string and integrates it with respect to the given variable.
// Returns the result as a formatted string suitable for display.
//
// This function automatically handles function calls like sqrt(), exp(), and log()
// by dynamically constructing the appropriate field extensions.
//
// When no antiderivative is returned, the text says whether non-elementarity was proved:
// "Non-elementary integral" only for a proved verdict, UndecidedIntegralText for a decline
// (publicIntegrationText). Code inside this package that tests the result for the
// "Non-elementary" sentinel calls integrateStringSentinel instead.
//
// An optional Tracer can be passed to capture the integration steps for educational purposes.
func IntegrateString(expr string, variable string, tracers ...Tracer) (string, error) {
	outcome, err := integrateStringOutcome(expr, variable, nil, AlgebraicLogDisplayExplicit, tracers...)
	if err != nil {
		return "", err
	}
	return publicIntegrationText(outcome), nil
}

// IntegrateStringWithDisplayMode integrates and formats with a specific algebraic-log
// display mode (explicit, canonical, or both). Declines print as in IntegrateString.
func IntegrateStringWithDisplayMode(expr string, variable string, mode AlgebraicLogDisplayMode, tracers ...Tracer) (string, error) {
	outcome, err := integrateStringOutcome(expr, variable, nil, mode, tracers...)
	if err != nil {
		return "", err
	}
	return publicIntegrationText(outcome), nil
}

// IntegrateStringWithRenderMode integrates and formats with both algebraic-log
// display mode and output syntax (text, latex, or png).
func IntegrateStringWithRenderMode(expr string, variable string, mode AlgebraicLogDisplayMode, syntax OutputSyntax, tracers ...Tracer) (string, error) {
	text, _, err := integrateStringRendered(expr, variable, mode, syntax, tracers...)
	return text, err
}

// IntegrateStringWithRenderModeNote is IntegrateStringWithRenderMode plus the one-line note of
// UnverifiedAnswerNote ("" when the answer was verified or no answer is printed). The text is
// byte-identical to IntegrateStringWithRenderMode's; the CLI and REPL print the note on its own
// line after the answer (Ferratica-njlip).
func IntegrateStringWithRenderModeNote(expr string, variable string, mode AlgebraicLogDisplayMode, syntax OutputSyntax, tracers ...Tracer) (text, note string, err error) {
	text, outcome, err := integrateStringRendered(expr, variable, mode, syntax, tracers...)
	if err != nil {
		return "", "", err
	}
	return text, UnverifiedAnswerNote(outcome), nil
}

// IntegrateStringWithRenderModeOutcome is IntegrateStringWithRenderModeNote plus the outcome the
// text and the note were computed from, for a front end that reports the outcome's semantics and
// verification (`integrate --output json`: AnswerVerified, OutcomeVerificationVerdict). The text and
// the note are byte-identical to IntegrateStringWithRenderModeNote's. The outcome is nil exactly
// when err is not.
func IntegrateStringWithRenderModeOutcome(expr string, variable string, mode AlgebraicLogDisplayMode, syntax OutputSyntax, tracers ...Tracer) (text, note string, outcome *IntegrationOutcome, err error) {
	text, outcome, err = integrateStringRendered(expr, variable, mode, syntax, tracers...)
	if err != nil {
		return "", "", nil, err
	}
	return text, UnverifiedAnswerNote(outcome), outcome, nil
}

// integrateStringRendered is the shared body of the RenderMode APIs: the rendered text and the
// outcome it was rendered from.
func integrateStringRendered(expr string, variable string, mode AlgebraicLogDisplayMode, syntax OutputSyntax, tracers ...Tracer) (string, *IntegrationOutcome, error) {
	// The trace's result section is closed here, with the rendered text the caller prints (the
	// equivalence expansion of RenderIntegrationOutputWithContext runs after integrateStringOutcome).
	rich := richConsoleTracerFrom(tracers...)
	rich.beginResultDeferral(expr, variable)
	outcome, err := integrateStringOutcome(expr, variable, nil, mode, tracers...)
	if err != nil {
		rich.endResultDeferral("", "")
		return "", nil, err
	}
	text := publicIntegrationText(outcome)
	if rich != nil {
		rendered, renderErr := RenderIntegrationOutputWithContext(expr, variable, text, OutputSyntaxText)
		if renderErr != nil {
			rendered = text
		}
		rich.endResultDeferral(rendered, outcome.Semantics)
	}
	out, err := RenderIntegrationOutputWithContext(expr, variable, text, syntax)
	return out, outcome, err
}

// IntegrateStringWithParams integrates an expression with declared parameters.
// Declared parameters are symbolic constants with D(param) = 0. Declines print as in
// IntegrateString.
func IntegrateStringWithParams(expr string, variable string, params []string, tracers ...Tracer) (string, error) {
	outcome, err := integrateStringOutcome(expr, variable, params, AlgebraicLogDisplayExplicit, tracers...)
	if err != nil {
		return "", err
	}
	return publicIntegrationText(outcome), nil
}

// integrateStringSentinel is IntegrateString for routes inside this package. It returns the
// internal "Non-elementary integral" sentinel for EVERY outcome without an antiderivative, proved
// or undecided: routes test the sentinel to mean "no formula here" (strings.Contains,
// isNonElementaryOutputString, ...), and the public UndecidedIntegralText would read as a formula
// to most of those checks. It never claims a proof; only the public text does, from the outcome's
// semantics. TestInternalRoutesDoNotCallPublicStringAPIs keeps the package's own code on these.
func integrateStringSentinel(expr string, variable string, tracers ...Tracer) (string, error) {
	outcome, err := integrateStringOutcome(expr, variable, nil, AlgebraicLogDisplayExplicit, tracers...)
	if err != nil {
		return "", err
	}
	return outcome.Formatted, nil
}

// integrateStringWithParamsSentinel is IntegrateStringWithParams for routes inside this package;
// see integrateStringSentinel.
func integrateStringWithParamsSentinel(expr string, variable string, params []string, tracers ...Tracer) (string, error) {
	outcome, err := integrateStringOutcome(expr, variable, params, AlgebraicLogDisplayExplicit, tracers...)
	if err != nil {
		return "", err
	}
	return outcome.Formatted, nil
}

// integrateStringOutcome runs IntegrateExpr with the string APIs' options and normalizes the
// formatted text. outcome.Formatted still carries the internal sentinel for every outcome without
// an antiderivative.
//
// A function by cases is integrated case by case (integrateByCases), and so is one with max, min or
// heaviside, which the engine cannot read.
func integrateStringOutcome(expr string, variable string, params []string, mode AlgebraicLogDisplayMode, tracers ...Tracer) (*IntegrationOutcome, error) {
	if parsed, err := parseStandaloneExpr(expr); err == nil && holdsImpulse(parsed, normalizeStandaloneVariable(variable, "x")) {
		return integrateImpulses(parsed, expr, normalizeStandaloneVariable(variable, "x"), params, mode)
	}
	if parsed, ok := readCases(expr); ok {
		return integrateByCases(parsed, variable, params, mode)
	}
	outcome, err := integrateStringOutcomeOnWork(expr, variable, params, mode, nil, tracers...)
	if err != nil || outcome.Status != IntegrationStatusSuccess {
		if cases, ok := stepsRoute(expr); ok {
			if byCases, casesErr := integrateByCases(cases, variable, params, mode); casesErr == nil {
				byCases.Expr = expr
				return byCases, nil
			}
		}
	}
	if err != nil {
		err = stepIntegralError(expr, err)
	}
	return outcome, err
}

// ErrFunctionNotIntegrated marks an integrand with a function that the program evaluates and does not
// integrate: floor, ceiling, round, trunc, frac or mod, or a Bessel function outside the rules of
// bessel_integrate.go. It is no statement about the integral.
var ErrFunctionNotIntegrated = errors.New("no antiderivative was found: the integrator has no rule for")

func stepIntegralError(expr string, err error) error {
	parsed, parseErr := parseStandaloneExpr(expr)
	if parseErr != nil {
		return err
	}
	name := ""
	holdsCall(parsed, func(c *ast.CallExpr) bool {
		if slices.Contains(limitJumpNames, stepFunctionName(c)) {
			name = strings.ToLower(c.Callee.Name)
		}
		return name != ""
	})
	if name == "" {
		return err
	}
	return fmt.Errorf("%w %s", ErrFunctionNotIntegrated, name)
}

// integrateStringOutcomeOnWork is integrateStringOutcome with the request's route work given
// (nil: created on first use).
func integrateStringOutcomeOnWork(expr string, variable string, params []string, mode AlgebraicLogDisplayMode, work *integrationRouteWork, tracers ...Tracer) (*IntegrationOutcome, error) {
	// The radicand respelling below runs after IntegrateExpr, so the trace's result section is closed
	// here, with the respelled text (steps-mode spec F7, Ferratica-ducgu).
	rich := richConsoleTracerFrom(tracers...)
	rich.beginResultDeferral(expr, variable)
	outcome, err := IntegrateExpr(expr, variable, &IntegrateOptions{
		Params:          append([]string(nil), params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		CollectTrace:    len(tracers) > 0,
		Verify:          true,
		DisplayMode:     mode,
		routeWork:       work,
	}, tracers...)
	if err != nil {
		rich.endResultDeferral("", "")
		return nil, err
	}
	outcome.Formatted = displayTextKeepingCertificate(outcome, expr, variable, respellRadicandsAsInIntegrand(expr,
		normalizeRedundantSymbolParens(normalizeKeptPatternResult(outcome.Formatted)), variable))
	rich.endResultDeferral(publicIntegrationText(outcome), outcome.Semantics)
	return outcome, nil
}

// displayTextKeepingCertificate returns the display-normalized text of an outcome, unless the outcome's
// answer was accepted on a branch-aware complex-AD certificate and the normalized text no longer
// certifies: then the certified text is returned unchanged. The display rewrites are meant to be
// spelling only, but the certificate is the acceptance test of those routes, so the text the caller
// receives must be a text that passes it. RUBI batch 22: for 1/(a*sin(x)^3)^(5/2) the trig-linear-chart
// answer certified at 3.3e-15 and its normalized spelling (1/sqrt(u) for u^(-(1/2)), regrouped quotients)
// was refuted at 6.4e-06, the two texts having equal values to 1e-16 at every sample.
func displayTextKeepingCertificate(outcome *IntegrationOutcome, expr, variable, display string) string {
	if outcome == nil || display == outcome.Formatted || outcome.Status != IntegrationStatusSuccess {
		return display
	}
	cert := outcome.Certificate
	if cert == nil || cert.Verification == nil || !cert.Verification.Certifies() ||
		!strings.Contains(cert.Verification.Details, "branch-aware complex AD") {
		return display
	}
	if verifyHypergeometricAnswerByComplexAD(expr, display, variable).Certifies() {
		return display
	}
	return outcome.Formatted
}

// integrateStringInternal is the shared implementation for IntegrateString and IntegrateStringWithParams.
func integrateStringInternal(expr string, variable string, params []string, allowSplit bool, displayMode AlgebraicLogDisplayMode, deadline time.Time, tracers ...Tracer) (string, error) {
	return integrateStringInternalWithWork(
		expr, variable, params, allowSplit, displayMode, deadline, newIntegrationRouteWork(), tracers...,
	)
}

func integrateStringInternalWithWork(expr string, variable string, params []string, allowSplit bool, displayMode AlgebraicLogDisplayMode, deadline time.Time, work *integrationRouteWork, tracers ...Tracer) (string, error) {
	return integrateStringAfterCore(expr, variable, params, allowSplit, displayMode, deadline, work, false, tracers...)
}

// An elementary obstruction applies only to this integrand and its nonzero
// constant multiples. A summand or arbitrary subproblem needs its own proof.
func integrateStringAfterCore(expr string, variable string, params []string, allowSplit bool, displayMode AlgebraicLogDisplayMode, deadline time.Time, work *integrationRouteWork, elementaryObstructed bool, tracers ...Tracer) (string, error) {
	if work == nil {
		work = newIntegrationRouteWork()
	}
	// Cooperative time limit (Ferratica-92v2): the zero deadline means unbounded.
	// The check also runs at every recursive re-entry (constant-factor peel, reciprocal
	// rationalization, additive-decomposition terms), so a bounded request stops grinding
	// through further routes once its window has closed. errIntegrationTimeLimit is an
	// abort signal, never a mathematical verdict.
	if integrationDeadlinePassed(deadline) {
		return "", errIntegrationTimeLimit
	}
	displayMode = NormalizeAlgebraicLogDisplayMode(displayMode)

	// Setup tracer
	var tracer Tracer = NoOpTracer{}
	var richTracer *RichConsoleTracer
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
		// Check if it's a rich tracer for header/result printing
		if rt, ok := tracers[0].(*RichConsoleTracer); ok {
			richTracer = rt
		} else if provider, ok := tracers[0].(interface {
			richConsoleTracer() *RichConsoleTracer
		}); ok {
			richTracer = provider.richConsoleTracer()
		}
	}

	// Print header if using rich tracer
	if richTracer != nil {
		richTracer.PrintHeader(expr, variable)
	}

	tracer.PushSection("Parse and Normalize")
	tracer.AddStep("Expression", "", expr)
	tracer.AddStep("Simplification", "Checking for algebraic simplifications", "")

	// Kept fast-path patterns (simple + safe).
	if result, ok := tryIntegrateSimpleTrig(expr, variable); ok {
		ver := VerifyByDifferentiation(expr, result, variable)
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if ver.AcceptsUncertified() {
			tracer.AddStep("Pattern", "Detected simple trig pattern", result)
			tracer.PopSection()
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, result)
			}
			return result, nil
		}
	}
	tracer.PopSection()

	// 1. Parse the expression
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		msgs := make([]string, len(errs))
		for i, e := range errs {
			msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
		}
		return "", fmt.Errorf("parse error: %s", strings.Join(msgs, "; "))
	}
	parsedBeforeRewrites := strings.TrimSpace(formatExpr(parsed))
	emittedNormalizationTrace := false
	earlyNormalized := rewriteExpLogCompositions(cloneExprAST(parsed))
	earlyNormalized = rewriteNeutralElements(earlyNormalized)
	earlyAfterRewrites := strings.TrimSpace(formatExpr(earlyNormalized))
	if parsedBeforeRewrites != "" && earlyAfterRewrites != "" && parsedBeforeRewrites != earlyAfterRewrites {
		tracer.PushSection("Normalization Rewrites")
		tracer.AddStep("Before", "Parsed form before canonical rewrites", parsedBeforeRewrites)
		tracer.AddStep("After", "Rewritten form used for early candidate selection", earlyAfterRewrites)
		tracer.AddStep("Why", "This reduces avoidable tower complexity while preserving the same derivative class.", "")
		tracer.PopSection()
		parsed = earlyNormalized
		emittedNormalizationTrace = true
	}

	rawAutoParams := params
	if len(rawAutoParams) == 0 {
		rawAutoParams = extractSymbolicParams(parsed, variable)
	}
	// Only a DECIDED Risch DE is a verdict here (Ferratica-fgvm3, power_tower_rde.go); any
	// other variable-exponent power continues down the cascade instead of being declined as
	// "non-elementary".
	if _, decided := decideRationalPowerTowerNonElementary(parsed, variable, params); decided {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, "Non-elementary integral")
		}
		return "Non-elementary integral", nil
	}
	if special, ok := tryIntegrateVariableExponentPowerDerivative(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateHyperexponentialProductRuleDerivative(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Canonicalize the half-angle perfect-square trig radicals (1±cos(u))^(1/2) and
	// (1±sin(u))^(1/2) to their sqrt(...) call form so the dedicated handlers below fire
	// for the power spelling too (Ferratica-gwqk / -1jmz). Polynomial radicands
	// (Chebyshev binomials) are left untouched.
	parsed = rewriteHalfAngleTrigRadicalPower(parsed)
	if special, ok := tryIntegrateCyclotomicCosQuarticRadical(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateHalfAngleSinCosHalfIntegerPower(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateLogXSquaredPlusSqrtCMinusXSquared(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateInvVarSqrtSymbolicQuadratic(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Canonical inverse quadratic-radical primitives are simpler and branch-cleaner
	// than the general Euler substitution output.  In particular,
	// ∫dx/sqrt(c-x^2) should surface as arcsin(x/sqrt(c)), not an equivalent
	// -arctan(sqrt(c-x^2)/x) form from the broader R(x,sqrt(q)) route.
	if special, ok := tryIntegrateSqrtQuadraticGeneral(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegratePolynomialOverSqrtConstMinusXSquared(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegratePolynomialOverSqrtNegQuadraticGeneral(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateRationalOfSqrtQuadraticWithWork(parsed, variable, work); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Pseudo-elliptic ∫p(x)/√g dx with g squarefree of even degree ≥ 4 (genus ≥ 1):
	// elementary cases reduce to κ·log(A+B√g) via the polynomial Pell equation.
	// Self-verifying, so safe to run before the generic algebraic path declines.
	if special, ok := tryIntegratePseudoEllipticLog(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Pseudo-elliptic ∫R(x)/√g dx with R rational and g a (skew-)palindromic quartic:
	// the Abel/Chebyshev reciprocal substitution t=x±1/x collapses √g=x·√Q(t) to a
	// √-quadratic and reduces to ∫S(t)/√Q(t) dt (arctan/atanh). Self-verifying; the
	// companion to the polynomial-p/√g Pell-log route above. e.g. the reported
	// ∫(1−x²)/((1+x²)√(1+x⁴)) dx.
	if special, ok := tryIntegrateReciprocalQuarticRadical(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// ∫√(P+Q·sin²x)/sin(x) dx (and the cos analogue), P,Q symbolic constants: bridge
	// t=cos x / t=sin x into the general √-quadratic decomposition. Self-verifying.
	// This is the reported ∫√(A²+B²sin²x)/sin(x) family (Ferratica-ymj7).
	if special, ok := tryIntegrateSqrtQuadraticInSinCos(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateQuadraticRadicalQuotientAtanh(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateRadicalSumLogDerivative(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateAffineTrigWithParams(parsed, variable, rawAutoParams); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}

	if special, ok := tryIntegrateArcsinArccosProduct(parsed, variable); ok {
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if ver := VerifyByDifferentiation(expr, special, variable); ver.AcceptsUncertified() {
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
	}

	// Kept pattern: handle sqrt(1-cos(x)) before trig rewrites can obscure it.
	if special, ok := tryIntegrateSqrtOneMinusCos(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}

	// This quadratic-radical split is exact on the original AST:
	// after t=sqrt(x), sqrt(c+t+sqrt((c+t)^2+t^2)) decomposes into
	// conjugate linear radicals. Run it before generic radical rewrites so
	// equivalent expanded/unexpanded inputs avoid the algebraic fallback.
	if special, ok := tryIntegrateConstPlusSqrtBaseNestedQuadraticRadical(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}

	// Normalization rewrites
	parsed = rewriteDeepFractionalSqrtPower(parsed)
	parsed = rewriteSqrtReciprocal(parsed)
	parsed = rewriteSqrtReciprocal(parsed)
	parsed = rewriteSqrtRationalArgument(parsed)
	if hasAdditiveNumeratorFactor(parsed, false) {
		parsed = rewriteExactAdditiveQuotientCancellation(parsed)
	}
	parsed = rewriteSqrtProductForVar(parsed, variable)
	parsed = rewriteNestedSqrtChainToPower(parsed, variable)
	parsed = rewriteSqrtQuotientForVar(parsed, variable) // sqrt(a)/sqrt(b) → a/sqrt(a*b) for polynomial radicand
	// Genus-0 fast path of the term-level square class (Ferratica-v33p), the same step
	// and the same position (after rewriteSqrtQuotientForVar) as in normalizeIntegrationServiceAST
	// so both entry points descend alike.
	parsed = rewriteRadicalProductSquareClass(parsed, variable)
	// (1/2)*log((1+u)/(1-u)) is NOT rewritten to arctanh(u) here (rewriteInverseHyperbolicLogForms):
	// the principal logarithm is the conjugate of 2*arctanh(u) for real u > 1, and the builder now
	// prints the two differently (builder_atanh_display_ry8rt.go, Ferratica-ry8rt).
	parsed = rewriteTrigInverseTrigCompositions(parsed)
	parsed = rewriteInverseTrigCofunctionIdentities(parsed)
	parsed = simplifyPythagoreanIdentityAST(parsed, variable)
	parsed = rewriteExpLogCompositions(parsed)
	parsed = rewriteExpSumToProduct(parsed) // exp(a+exp(b)) → exp(a)*exp(exp(b)): correctly splits tower
	parsed = rewriteNeutralElements(parsed)
	parsed = rewriteSameBaseRationalPowerProducts(parsed)
	parsed = rewriteHyperbolicLogComposition(parsed)
	parsed = rewriteExactMulDivCancellation(parsed)
	parsedAfterRewrites := strings.TrimSpace(formatExpr(parsed))
	if !emittedNormalizationTrace && parsedBeforeRewrites != "" && parsedAfterRewrites != "" && parsedBeforeRewrites != parsedAfterRewrites {
		tracer.PushSection("Normalization Rewrites")
		tracer.AddStep("Before", "Parsed form before canonical rewrites", parsedBeforeRewrites)
		tracer.AddStep("After", "Rewritten form used for field construction", parsedAfterRewrites)
		tracer.AddStep("Why", "This reduces avoidable tower complexity while preserving the same derivative class.", "")
		tracer.PopSection()
	}

	// If the normalized integrand is constant with respect to the base variable,
	// integrate directly as c*x to avoid unnecessary tower construction.
	if constantIntegral, ok := tryIntegrateConstantWrtVar(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, constantIntegral)
		}
		return constantIntegral, nil
	}

	// Kept post-parse patterns (high-value closed forms / perf guardrails).
	autoParams := params
	if len(autoParams) == 0 {
		autoParams = extractSymbolicParams(parsed, variable)
	}

	// Constant factor extraction is a correctness-preserving normalization:
	// if c is constant with respect to `variable`, then ∫ c*f = c*∫f.
	// This was historically handled inside the old matcher cascade; keep it as
	// a general-purpose normalization.
	{
		paramSet := make(map[string]bool)
		for _, p := range autoParams {
			paramSet[p] = true
		}
		if constStr, remainingExpr, hasConstant := extractConstantFactor(parsed, variable, paramSet); hasConstant && remainingExpr != nil {
			remainingStr := formatExpr(remainingExpr)
			originalStr := formatExpr(parsed)
			if remainingStr != "" && remainingStr != originalStr {
				result, err := integrateStringAfterCore(remainingStr, variable, params, allowSplit, displayMode, deadline, work, elementaryObstructed)
				if err == nil && result != "" && result != "Non-elementary integral" {
					finalResult := result
					if constStr != "1" && constStr != "(1)/(1)" {
						if combined, ok := combineLeadingNumericConstants(constStr, result); ok {
							finalResult = combined
						} else {
							finalResult = "(" + constStr + ")*(" + result + ")"
						}
					}
					if richTracer != nil {
						richTracer.PrintResult(expr, variable, finalResult)
					}
					return finalResult, nil
				}
			}
		}
	}

	// Direct Clausen-family log-sine integrals are mathematically exact and
	// expensive if allowed to fall through the full primitive/hypertangent
	// search first. Recognize the narrow top-level family early.
	if special, ok := tryIntegrateClausenPhase13Direct(parsed, expr, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}

	if special, ok := tryIntegrateAffineTrigWithParams(parsed, variable, autoParams); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateLogLaurentEiSubstitution(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateHypTrigProduct(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateArcsinOfSqrt(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateArcsinXOverSqrtOneMinusXSquared(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// F(x, √(c·x+a), √(c·x+b)) with exactly two distinct linear-radical sqrts: the reciprocal
	// substitution t=√(c·x+b)−√(c·x+a) rationalizes both radicals and x simultaneously
	// (e.g. ∫arcsin(√(1+x)−√x)dx → ∫arcsin(t)·(t⁴−1)/(2t³)dt). Self-verifying numerically.
	if special, ok := tryIntegrateTwoLinearRadicalReciprocal(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateChainRule(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateAffineTrigDerivativeSubstitution(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateAffineTanDerivativeSubstitution(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTanSquareAlgebraicSubstitution(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSecDerivativeSubstitution(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTanQuadraticRadicalSubstitution(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if rationalized, ok := tryRationalizeReciprocalSqrtBinomial(parsed, variable); ok {
		result, err := integrateStringInternalWithWork(rationalized, variable, params, allowSplit, displayMode, deadline, work)
		if err == nil && result != "" && result != "Non-elementary integral" {
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, result)
			}
			return result, nil
		}
	}
	if special, ok := tryIntegrateShiftedSinRatioDirect(parsed, expr, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigSquareOverAffineSquare(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigSquareTimesAffineTrigProduct(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSinOverSqrtOneMinusSinSixCharlwood(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigOddPowerProduct(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigQuotientPowerReduction(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigEvenPowerReduction(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Symbolic-frequency generalization of the Euler trig-polynomial route: P(x)·trig(k·x)^n
	// with k a symbolic constant. Reduces via y=k·x to the rational-frequency handler below,
	// avoiding the Weierstrass tan(k·x/2) tower whose special factor (1+u²)^n breaks Hermite
	// reduction. Placed first so symbolic k is caught before the *big.Rat-frequency handler.
	if special, ok := tryIntegratePolyTimesTrigSymbolicFreq(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Euler's formulas turn finite sin/cos products and powers into a finite
	// Fourier sum, avoiding the heavier tangent/Risch routes for trig polynomials.
	if special, ok := tryIntegrateTrigPolyComplex(parsed, variable, tracer); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryClassifyNestedExpTowerNonElementary(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryClassifyAffineTimesExpOfAffineExpNonElementary(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryRejectVariableModulusEllipticEPhase11Direct(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryClassifyExpOfExpNonElementary(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateErfErfcLinear(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateGammaIncPhase10Direct(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateInverseHyperbolicSubstitution(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateChainInvSqrtOnePlusSqrt(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtArgOverArgPlusSqrtArgLogDerivative(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtOnePlusVarOverVarPlusSqrtOnePlusSqrtOnePlusVar(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateReciprocalVarPlusMinusSqrtOnePlusSqrtOnePlusVar(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadraticSqrtOnePlusVar(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadratic(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtShiftedNestedRadicalOverVarSquared(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateReciprocalSubstitutionSqrtShiftedNestedRadical(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateConstPlusSqrtBaseNestedQuadraticRadical(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateNestedSqrt2SqrtBase(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateOnePlusSqrtBaseNestedQuadraticRadical(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSecNestedRadicalCharlwood(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateVarOverVarPlusSqrtOneMinusSqrtOnePlusVar(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateReciprocalSqrtNestedSelf(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateParametricQuadraticRadicalRubi(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateInvSqrtVarSquaredPlusSqrtQuarticPlusOne(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateReciprocalSqrtSymbolicSquareDifference(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateInvVarSqrtSymbolicQuadratic(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Prefer the completed-square first-kind formula over Euler substitution for
	// pure inverse sqrt quadratics; this keeps bounded quadratics in arcsin form.
	if special, ok := tryIntegrateSqrtQuadraticGeneral(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegratePolynomialOverSqrtConstMinusXSquared(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegratePolynomialOverSqrtNegQuadraticGeneral(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtNegQuadraticGeneral(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Rational function of x and a single bounded sqrt of a quadratic,
	// R(x, sqrt(a*x^2+b*x+c)): after the cleaner first-kind handlers above, prefer
	// the certified Bronstein Ch. 5 decomposition before broader radical candidates
	// or the generic algebraic integrator see the expression.
	if special, ok := tryIntegrateSqrtQuadraticCertifiedPreempt(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateRationalOfSqrtQuadraticWithWork(parsed, variable, work); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSymbolicSquareDifferenceHalfIntegerPower(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateXPowerOverSqrtQuartic(parsed, variable); ok {
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateArcsecQuarticRootIBP(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateChebyshevDifferentialBinomial(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		special = FinalizeOutput(special, OutputFinalizeOptions{
			Variable:                      variable,
			ApplyLegacyTrigSimplification: true,
		})
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}

	// (inverse-trig or log)·algebraic via integration by parts, with the resulting
	// algebraic sub-integral routed through the candidate above. Fixes e.g.
	// int(x*arctan(x)/sqrt(1-x^2)) (Ferratica-z97f).
	if special, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(parsed, variable, work); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// ∫ w(u)·R(x) dx with w inverse-trig/log and R a general proper-rational multiplier:
	// integrate by parts (∫w·R = w·∫R − ∫(∫R)·w'). The single-term field integrator does not
	// split such a multiplier (e.g. (t^4-1)/(2t^3)) and returns non-elementary. Self-verifying.
	if special, ok := tryIntegrateInverseTrigTimesRationalIBP(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}

	// Kept patterns: high-value closed forms / perf guardrails that are safe to run
	// before building the full differential-field tower.
	if special, ok := tryIntegrateSinOverCos(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtLog(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTanSqrt(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateAffinePlusTanDenominator(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTanOverAffinePlusTan(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateArctanSqrtConstMinusVarSquared(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtVarTimesArctanVar(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateInvDegree6BinomialReal(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateRationalOverSimpleLinearFactors(parsed, variable, params); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateXMinusOneOverXnMinusOneSymbolicSum(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateOneOverXnPlusOneSymbolicSum(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateProperRationalSimpleRootSymbolicSum(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := work.logPowerRationalSubstitution(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateHyperbolicElementarySpecials(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateLinearTimesTrigIBP(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtPowerDerivative(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateRationalPowerDerivative(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSqrtLogDerivative(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateLogTimesDerivative(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateQuadraticChainLog(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateArcUnitDenominatorChain(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateLogDerivative(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSinCosOfLog(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateAffineArctanPrimitive(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateReciprocalLogLogAffine(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateInverseTrigSubstitution(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegratePolynomialTimesAbsX(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigSquareProduct(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigSquareTimesAffineTrigProduct(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigSquares(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Symbolic-frequency generalization (P(x)·trig(k·x)^n, k symbolic): reduce via y=k·x to
	// the rational-frequency handler below, before the Weierstrass/Risch tower is built.
	if special, ok := tryIntegratePolyTimesTrigSymbolicFreq(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	// Source: Euler finite trig-polynomial expansion, as used in Bronstein's
	// trigonometric-to-exponential reduction notes. This path is exact and
	// terminating for products/powers of sin(kx), cos(kx) with polynomial factors.
	if special, ok := tryIntegrateTrigPolyComplex(parsed, variable, tracer); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTripleSinProductToSum(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigProductToSum(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateReciprocalTrigSumOfCubes(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateGlobalReciprocalCosAffine(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateReciprocalSinCosPlusSqrt2(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateSinOverAffineSinSquare(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegratePureTrigWeierstrassDirect(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateExpTimesTrig(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateOddPowerQuadraticExpElementary(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateXExpTimesTrig(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateExpTimesHyperbolic(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateAcotExpOverExp(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateTrigOfFractionalPower(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateLCMRadicalBaseVar(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateMonomialOverSqrtVarPlusSqrtVar(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegratePolynomialOverSqrtVarPlusSqrtVar(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}
	if special, ok := tryIntegrateMonomialTimesSqrtVarPlusSqrtVar(parsed, variable); ok {
		special = normalizeKeptPatternResult(special)
		if richTracer != nil {
			richTracer.PrintResult(expr, variable, special)
		}
		return special, nil
	}

	// General trig-rational decomposition:
	// (a*sin(x)+b*cos(x))/(c+d*sin(x)) -> A*x + B*log(c+d*sin(x)) + K*∫dx/(c+d*sin(x)).
	// Accept only when exact differentiation validates the candidate.
	if special, ok := tryIntegrateTrigDecomposed(formatExpr(parsed), variable, tracer); ok {
		special = normalizeKeptPatternResult(special)
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if ver := VerifyByDifferentiation(expr, special, variable); ver.AcceptsUncertified() {
			tracer.AddStep("Trig Decomposition", "Accepted decomposition candidate after exact differentiation check", special)
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
	}

	// Power rule patterns: x^n, c*x^n, (ax+b)^n with symbolic exponents.
	powerParams := params
	if len(powerParams) == 0 {
		powerParams = extractSymbolicParams(parsed, variable)
	}
	if len(powerParams) > 0 {
		if result, ok := PowerRuleMatch(parsed, variable, powerParams); ok {
			tracer.PushSection("Pattern Match Integration")
			tracer.AddStep("Power Rule", fmt.Sprintf("Detected symbolic power pattern with params %v", powerParams), result)
			tracer.PopSection()
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, result)
			}
			return result, nil
		}
	}

	// Detect if integrand is a "tan polynomial" and rewrite sec/csc powers where safe.
	isTanPoly, trigArg := analyzeTanPolynomial(parsed, variable)
	if isTanPoly && trigArg != "" {
		parsed = rewriteAllSecCscToTanCot(parsed)
	}

	// 2. Build field and polynomial using FieldBuilder
	tracer.PushSection("Choose Differential Field Representation")
	tracer.AddStep("Base field", "K₀ = ℚ(x) with derivation D where D(x) = 1", "")

	effectiveParams := params
	if len(effectiveParams) == 0 {
		effectiveParams = extractSymbolicParams(parsed, variable)
	}

	var builder *FieldBuilder
	if len(effectiveParams) > 0 {
		builder = NewFieldBuilderWithParams(variable, effectiveParams)
		tracer.AddStep("Parameters", fmt.Sprintf("D(%s) = 0 (symbolic constants)", strings.Join(effectiveParams, ", ")), "")
	} else {
		builder = NewFieldBuilder(variable)
	}
	if isTanPoly {
		builder.UseTanDirectExtension = true
	}
	builder.UseWeierstrassForTan = tanMixedWithOtherTrig(parsed)

	// Represent the integrand's own coefficient field exactly. Trager (Integration of Algebraic
	// Functions, p.275) defines K as "the field generated by the coefficients" of the integrand
	// and the splitting field of R as "the smallest extension of the coefficient field in which
	// the integration can be performed" — so K is a FACT ABOUT THIS INTEGRAND, not a heuristic
	// choice, and a numeric radical appearing in it belongs in K rather than in the
	// algebraic-function tower.
	//
	// THIS BUILDER ONLY. Turning promotion on globally is catastrophic and for a reason that is
	// easy to miss: the expensive cases are ones whose INPUT contains no numeric radical at all.
	// int(sqrt(2-x^2)) has K = Q — the sqrt(2) belongs to the splitting field of R and shows up
	// only in the answer arcsin(x/sqrt(2)) — yet the builders created downstream to construct
	// and VERIFY that answer do see a numeric radical in their input and would promote it.
	// Measured with promotion forced on every FieldBuilder: int(sqrt(2-x^2)) 0.13s -> 146s and
	// the affine-arctan family fails outright, while the integrand's own field correctly
	// acquires no constant at all.
	if exprHasNumericRadicalCoefficient(parsed, variable) {
		builder.SetPromoteNumericRadicalsToConstantField(true)
	}
	if exprHasParametricRadicalCoefficient(parsed, variable) {
		builder.SetPromoteParametricRadicalsToConstantField(true)
	}

	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		tracer.PopSection()
		return "", fmt.Errorf("conversion error: %w", err)
	}
	// The nested-tower stage acts only on a reading that a branch-safe build of expr, as this
	// function received it and before its rewrites, reproduces exactly
	// (nested_tower_branch_reading.go, Ferratica-6nbz4). The second build runs on first use.
	readingAST, readingParams, readingTanPoly := parsed, append([]string(nil), effectiveParams...), isTanPoly
	builder.Field.radicalReading = newRadicalReadingCheck(builder, rf, func() (*FieldBuilder, *RationalFunc, error) {
		typed, parseErrs := parser.Parse(expr)
		if len(parseErrs) > 0 || typed == nil {
			return nil, nil, fmt.Errorf("the input did not parse a second time")
		}
		exact := NewFieldBuilder(variable)
		if len(readingParams) > 0 {
			exact = NewFieldBuilderWithParams(variable, readingParams)
		}
		exact.UseTanDirectExtension = readingTanPoly
		exact.UseWeierstrassForTan = tanMixedWithOtherTrig(readingAST)
		if exprHasNumericRadicalCoefficient(readingAST, variable) {
			exact.SetPromoteNumericRadicalsToConstantField(true)
		}
		if exprHasParametricRadicalCoefficient(readingAST, variable) {
			exact.SetPromoteParametricRadicalsToConstantField(true)
		}
		exact.SetBranchSafeRadicals(true)
		exactRF, buildErr := exact.BuildNormalized(typed)
		return exact, exactRF, buildErr
	})
	// CAS pre-simplification pipeline for integrand representation.
	// Keep repeated-factor normalization off here as a guardrail for large inputs.
	preSimplifyOpts := DefaultCASSimplifyOptions()
	preSimplifyOpts.NormalizeRepeatedFactors = false
	rf = SimplifyCASRationalWithTracer(rf, &preSimplifyOpts, tracer, "CAS Simplification Pipeline (Pre-Integrate)")
	topVar := builder.Field.GetTopVariable()
	fNum, err := polyMVToPolyOverFieldSafeFn(rf.Num, topVar)
	if err != nil {
		tracer.PopSection()
		return "", fmt.Errorf("conversion error: numerator conversion failed: %w", err)
	}
	fDen, err := polyMVToPolyOverFieldSafeFn(rf.Den, topVar)
	if err != nil {
		tracer.PopSection()
		return "", fmt.Errorf("conversion error: denominator conversion failed: %w", err)
	}

	if len(builder.Field.Extensions) > 0 {
		for _, ext := range builder.Field.Extensions {
			extDesc := describeExtension(ext)
			tracer.AddStep("Extension", extDesc, "")
		}
	}
	tracer.AddStep("Integrand representation", fmt.Sprintf("f = (%s) / (%s)", fNum, fDen), "")
	tracer.PopSection()

	// Parallel Risch pipeline (Phases 1–4 + AST candidates), verified by differentiation.
	acceptParallelRisch := func(res *parallelRischPipelineResult) (string, bool) {
		switch res.Method {
		case parallelRischPipelineHeuristic:
			tracer.PushSection("Parallel Risch Heuristic")
			tracer.AddStep("Method", "Linear ansatz (polynomial/rational + log-derivative terms); linear system over ℚ; verified by differentiation", "")
		case parallelRischPipelineCandidates:
			tracer.PushSection("Parallel Risch Candidates")
			tracer.AddStep("Method", "AST kernel harvest + candidate generation; solve f = Σ cᵢ·D(φᵢ) over ℚ; verified by differentiation", "")
		default:
			tracer.PushSection("Parallel Risch")
		}

		if formatted, ok := formatParallelRischPipelineResult(res, variable); ok && parallelRischCandidateHasInternalConstant(formatted) {
			// The heuristic adjoined splitting-field roots (alpha_split_k, parallel_risch_algebraic_closure.go)
			// and its formatted answer still names them: not an expression in the input's symbols, so it
			// is no answer at all, and its differentiation check ran for minutes on
			// 1/(cosh(2+3*x)^2+2*sinh(2+3*x)^2), whose exact-core answer is arctan((exp(2*(2+3*x))-3)/(2*exp(2*(2+3*x)))/sqrt(2))/(3*sqrt(2))
			// (RUBI 6.7, batch 16). The full pipeline below continues as after any rejected candidate.
			tracer.AddStep("Rejected", "Parallel candidate names an internal splitting-field constant; continuing with full pipeline.", formatted)
		} else if ok {
			// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
			if ver := VerifyByDifferentiation(expr, formatted, variable); ver.AcceptsUncertified() {
				tracer.AddStep("Result", "", formatted)
				tracer.PopSection()
				if richTracer != nil {
					richTracer.PrintResult(expr, variable, formatted)
				}
				return formatted, true
			}
			tracer.AddStep("Rejected", "Parallel candidate failed final differentiation check against original integrand; continuing with full pipeline.", formatted)
		}
		// The candidate was rejected or did not format, and the full pipeline continues on the
		// request's field: without the constants the heuristic adjoined for it (Ferratica-11w7i).
		res.discard()
		tracer.PopSection()
		return "", false
	}
	if res, ok := tryParallelRischPipeline(parsed, variable, builder, rf, deadline, elementaryObstructed); ok && res != nil {
		if formatted, accepted := acceptParallelRisch(res); accepted {
			return formatted, nil
		}
	}

	// 3. Simplify by GCD reduction
	gcd, err := PolyGCD(fNum, fDen)
	if err == nil && shouldCancelGCDInIntegrateString(gcd) {
		quotNum, remNum, errNum := PolyDivide(fNum, gcd)
		quotDen, remDen, errDen := PolyDivide(fDen, gcd)
		if errNum == nil && errDen == nil && remNum.IsZero() && remDen.IsZero() {
			fNum = quotNum
			fDen = quotDen
		}
	}

	// 3b. Extension reordering for mixed algebraic/transcendental towers.
	// Work on a cloned integration field so display/format pipelines keep the
	// original builder field ordering unchanged.
	integrationField := cloneDifferentialField(builder.Field)
	// Share the request context with the exact core's field, so an identical algebraic
	// integration already done by the exact core is reused, not repeated
	// (Ferratica-vas6, algebraic_core_memo.go).
	integrationField.routeWork = work
	fNum, fDen = reorderFieldAndPolynomials(integrationField, fNum, fDen)
	// This is the request's top-level call: the public cascade runs again on the same integrand
	// after this core, which the algebraic bridge's genus-0 restore relies on. Every descended or
	// transformed field built below this call stays false (Ferratica-v33p).
	integrationField.TopLevelRequest = true

	// 4. Run integration with the constructed field
	result, err := Integrate(fNum, fDen, integrationField, tracer)
	if undecided, ok := undecidedTopLevelResult(err); ok {
		tracer.AddStep("Undecided", fmt.Sprintf("The exact core did not decide this integral: %v", err), "")
		result, err = undecided, nil
	} else if undecided, ok := outermostCoreDeclineResult(err, work.outermostCoreDeclined() && routeFramesOnStack(integrateExprPipelineFuncName) <= 1); ok {
		// The same decline the request's exact core already converted (outermostCoreDeclineResult).
		tracer.AddStep("Undecided", fmt.Sprintf("The exact core did not decide this integral: %v", err), "")
		result, err = undecided, nil
	}
	if err != nil {
		return "", fmt.Errorf("integration error: %w", err)
	}

	// Require that the integrator's claimed elementary result actually verifies
	// in-field. This prevents false positives from leaking into IntegrateString
	// output.
	if result != nil && result.IsElementary {
		if skip, reason := shouldSkipStringResultVerification(result, builder.Field); skip {
			tracer.PushSection("Verification")
			tracer.AddStep("Skipped", reason, "")
			tracer.PopSection()
		} else {
			// Verify against the integrand the integrator actually worked on. When a
			// preprocessing phase replaced algebraically dependent generators with a
			// proper Risch tower (cosh(u) -> (E + E^-1)/2 over E = exp(u)), the
			// pre-rewrite fNum/fDen still carry "cosh(u)" as an INDEPENDENT variable and
			// therefore do not denote this integrand; comparing against them rejects
			// correct answers. See IntegrationResult.WorkingNum.
			verifyNum, verifyDen, verifyField := fNum, fDen, integrationField
			if result.WorkingNum != nil && result.WorkingDen != nil && result.WorkingField != nil {
				verifyNum, verifyDen, verifyField = result.WorkingNum, result.WorkingDen, result.WorkingField
			}
			verifyOpts := verificationOptionsForStringResult(result)
			if ver := VerifyIntegrationResult(result, verifyNum, verifyDen, verifyField, verifyOpts); ver != nil {
				tracer.PushSection("Verification")
				// The legacy Valid flag alone is not proof: VerifyIntegrationResult reports Valid=true
				// on a SKIPPED check too (e.g. every algebraic field, since the default options here
				// set SkipAlgebraic=true), for backwards compatibility. Reporting that as "Passed"
				// claims a differentiation check that never ran -- exactly the false "verified"
				// label that let a wrong algebraic answer (int(1/((a+b/x)^(3/2)*x^(3/2)), x), the
				// 27ri regression) look checked. The typed verdict is the authoritative signal.
				// AcceptsUnskipped also admits a pending-review record and a route recomputation, for
				// which nothing was checked: those ship as before but are never traced as "Passed".
				if ver.Certifies() {
					title, line := verificationCertificateStep(ver)
					tracer.AddStep(title, line, "")
				} else if ver.Unreviewed() {
					tracer.AddStep("Pending review", ver.Details, "")
				} else if ver.IsSkipped() {
					tracer.AddStep("Skipped", ver.Details, "")
				} else {
					tracer.AddStep("Mismatch", "Integrator returned an elementary result that did not verify; it is discarded. This is not a proof that no elementary antiderivative exists.", ver.Details)
					result.IsElementary = false
				}
				tracer.PopSection()
			}
		}
	}

	// A function of a hyperbolic call the core has not decided is searched over the hyperbolic rewrite
	// only once every other route has declined (hyperbolic_tower_search_route.go, Ferratica-ouwe9).

	// 4b. Attempt to convert Weierstrass rational parts (t = tan(x/2)) back to trig.
	trigRational, _ := applyWeierstrassPostProcess(result, variable, builder)

	// CAS post-simplification pipeline on the rational part when exact conversion is available.
	if result != nil && result.RationalPartNum != nil && result.RationalPartDen != nil {
		if ratPart, convErr := polyOverFieldFracToRationalFuncMultivariate(result.RationalPartNum, result.RationalPartDen); convErr == nil && ratPart != nil {
			postSimplifyOpts := DefaultCASSimplifyOptions()
			postSimplifyOpts.NormalizeRepeatedFactors = false
			postRat := SimplifyCASRationalWithTracer(ratPart, &postSimplifyOpts, tracer, "CAS Simplification Pipeline (Post-Integrate)")
			if postRat != nil && postRat.Den != nil && !postRat.Den.IsZero() {
				topVar := integrationField.GetTopVariable()
				result.RationalPartNum = convertPolyMVToPolyOverField(postRat.Num, topVar)
				result.RationalPartDen = convertPolyMVToPolyOverField(postRat.Den, topVar)
			}
		}
	}

	// 5. Format and return result. Keep explicit mode as baseline for policy checks and
	// special-function fallback selection.
	formatted := FormatIntegrationResultWithMode(result, variable, AlgebraicLogDisplayExplicit)
	if shouldUseASTResultConversion() {
		if astFormatted, ok := formatIntegrationResultViaAST(result, variable); ok {
			formatted = astFormatted
		}
	}
	formatted = FinalizeOutput(formatted, OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		VarSubstitutions:              result.VarSubstitutions,
		TrigArg:                       result.TrigArg,
		TrigRational:                  trigRational,
		ApplyLegacyTrigSimplification: true,
	})
	if isNonElementaryOutputString(formatted) {
		if special, ok := tryEiPhase3FallbackFromExpLogObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryErfPhase4FallbackFromHyperexpResidual(expr, variable, builder, result, fNum, fDen, trigRational); ok {
			formatted = special
		} else if special, ok := trySSCErfDecisionFallback(expr, variable, builder, fNum, fDen); ok {
			formatted = special
		} else if special, ok := trySiCiPhase5FallbackFromTrigObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryEllipticFPhase6FallbackFromRadicalObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryEllipticEPhase11FallbackFromTrigRadicalObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryLi2Phase7FallbackFromLogObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryTi2Phase14FallbackFromLogQuadraticObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryLiPhase15FallbackFromLogIntegralObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryClausenPhase13FallbackFromLogSineObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		} else if special, ok := tryIntegrateLogTrigIdentityRewriteString(expr, variable); ok {
			formatted = special
		} else if special, ok := tryFresnelPhase9FallbackFromTrigSquareObstruction(expr, variable, builder, result, trigRational); ok {
			formatted = special
		}
	}
	if special, ok := tryGammaIncPhase10FallbackFromHyperexpPowerObstruction(expr, variable, builder, result, trigRational); ok {
		formatted = special
	}
	if special, ok := tryIncompleteBetaPhase12FallbackFromPowerObstruction(expr, variable, builder, result, trigRational); ok {
		formatted = special
	}

	// Phase 8 policy keeps truly non-elementary outcomes as non-elementary, but
	// additive expressions can still be elementarily integrable term-by-term
	// (e.g. sums of independent algebraic radicals). Try additive splitting when:
	//   1) the result is currently marked non-elementary, or
	//   2) internal extension vars leaked into output.
	if allowSplit && !isNonElementaryOutputString(formatted) && !containsExposedInternalVar(formatted, variable) {
		// Targeted safety check only for forms where additive/distributive fallback can
		// recover a missed term. Keep this narrow to avoid global verification slowdowns.
		shouldCheckFinal := false
		if len(collectAddTerms(parsed)) > 1 {
			shouldCheckFinal = true
		} else if _, ok := expandTopLevelProductOverAdd(parsed); ok {
			shouldCheckFinal = true
		} else if _, ok := expandTopLevelQuotientOverAdd(parsed, variable); ok {
			shouldCheckFinal = true
		}
		// Guard against pathological verification cost on very large closed forms.
		if shouldCheckFinal && len(formatted) <= 180 && len(expr) <= 120 {
			// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
			if ver := VerifyByDifferentiation(expr, formatted, variable); !ver.AcceptsUncertified() {
				tracer.PushSection("Final Verification")
				details := ""
				if ver != nil {
					details = ver.Details
				}
				tracer.AddStep("Mismatch", "Formatted result failed differentiation check; attempting recovery fallback.", details)
				tracer.PopSection()
				formatted = "Non-elementary integral"
			}
		}
	}

	if allowSplit && (isNonElementaryOutputString(formatted) || containsExposedInternalVar(formatted, variable)) {
		tracer.PushSection("Additive Decomposition")
		tracer.AddStep("Reason", "Trying term-by-term integration because no verified antiderivative was found for the whole integrand, or its form exposes internal variables.", "")
		splitResult, ok, err := tryIntegrateSumFallback(parsed, variable, params, deadline, work)
		if err != nil {
			tracer.PopSection()
			return "", err
		}
		if ok {
			formatted = splitResult
			tracer.AddStep("Recovered", "Integrated each additive summand separately and recombined.", splitResult)
		} else {
			if expanded, expandOK := expandTopLevelProductOverAdd(parsed); expandOK {
				if distributed, distOK, distErr := tryIntegrateSumFallback(expanded, variable, params, deadline, work); distErr != nil {
					tracer.PopSection()
					return "", distErr
				} else if distOK {
					formatted = distributed
					tracer.AddStep("Recovered", "Expanded a product over addition, integrated each summand, then recombined.", distributed)
					tracer.PopSection()
					goto postSplitCheck
				}
			}
			if expanded, expandOK := expandTopLevelQuotientOverAdd(parsed, variable); expandOK {
				if distributed, distOK, distErr := tryIntegrateSumFallback(expanded, variable, params, deadline, work); distErr != nil {
					tracer.PopSection()
					return "", distErr
				} else if distOK {
					formatted = distributed
					tracer.AddStep("Recovered", "Split an additive numerator over the common denominator, integrated each summand, then recombined.", distributed)
					tracer.PopSection()
					goto postSplitCheck
				}
			}
			// Not "non-elementary": a term that no route integrated is undecided, and the public line
			// says so (PR #235; steps-mode spec F6, Ferratica-ducgu).
			tracer.AddStep("No Recovery", "At least one additive term was not integrated. This is not a proof that it has no elementary antiderivative.", "")
		}
		tracer.PopSection()
	}

postSplitCheck:
	if containsExposedInternalVar(formatted, variable) {
		return "Non-elementary integral", nil
	}
	if isNonElementaryOutputString(formatted) {
		// Last resort before declaring non-elementary: the general ∫R(x,√(a x²+b x+c))
		// decomposition (Bronstein Ch. 5) for bounded radicands (a<0) with real
		// off-curve poles — e.g. sqrt(2-x^2)/(1-x^2) — which the generic algebraic core
		// leaves non-elementary (and could hang on). Placed here so it never preempts a
		// path that already succeeds; the result is self-verified numerically.
		if special, ok := tryIntegrateSqrtQuadraticLastResort(parsed, variable); ok {
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
		// Odd rational functions whose denominator carries a symbolic constant that a
		// parametric Rothstein-Trager cannot factor (e.g. x/(a^4+x^4), which needs a √2
		// extension over Q(a)): the substitution u = x^2 keeps everything in Q(params)[u]
		// and reduces to an arctan/log. Last resort so it never preempts the cleaner
		// numeric-constant forms; numerically self-verified. (Ferratica-m0bs case 3.)
		if special, ok := tryIntegrateOddRationalViaXSquared(parsed, variable, params); ok {
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
		// General primitive-cofactor integration by parts (∫f·w = w·∫f − ∫(∫f)·w' for a
		// primitive factor w = arcsin/…/log), recursing through the full pipeline for the
		// sub-integrals — covers multi-primitive products (arcsin·log), non-quadratic
		// radical cofactors and trig-tower cofactors (Ferratica-822g). Placed here
		// so it never preempts a succeeding route; differentiation-checked before return.
		if special, ok := tryIntegratePrimitiveCofactorIBPWithWork(parsed, variable, work); ok {
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
		// Trig integrands of one common argument that turn algebraic under u = sin θ or
		// u = cos θ (sec/csc/tan/cot first normalized to sin/cos) — e.g.
		// ∫sec(x)/sqrt(sec(x)^4−1) dx → ∫du/(u·sqrt(2−u²)) (Ferratica-fkuo).
		// The transformed primitive is differentiation-checked in its exact algebraic
		// field; preserve that proof so IntegrateExpr does not rebuild the much larger
		// original trigonometric tower for a redundant second verification.
		exactTrigCarrierProof := false
		if special, ok := tryIntegrateTrigOddCofactorSubstitutionWithProofAndWork(parsed, variable, &exactTrigCarrierProof, work); ok {
			if exactTrigCarrierProof {
				if recorder, records := tracer.(interface {
					RecordExactHeuristicCertificate(method, reason string)
				}); records {
					recorder.RecordExactHeuristicCertificate(
						"exact-trig-carrier-algebraic-substitution",
						"the common affine trigonometric carrier was replaced exactly by u=sin(theta), u=cos(theta), or u=tan(theta); the algebraic image primitive was certified by exact differentiation and the original result follows by the explicitly constructed Jacobian",
					)
				}
			}
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
		// exp(E)·trig-power products with symbolic rates and a common frequency base:
		// exact linearization + delegation to the single-trig closed form
		// (Ferratica-pxxv), derivative-verified.
		if special, ok := tryIntegrateExpTrigProductLinearize(parsed, variable); ok {
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
		// Classical Si/Ci family Σ c·sin^p·cos^q(m·x)/x^n: exact linearization + IBP
		// recursion to Si/Ci (Ferratica-r6oj), symbolically derivative-verified.
		if special, ok := tryIntegrateTrigOverPowerSiCi(parsed, variable); ok {
			if richTracer != nil {
				richTracer.PrintResult(expr, variable, special)
			}
			return special, nil
		}
		// NAME the integral before declaring defeat (Ferratica-5tum). "Non-elementary
		// integral" is correct but says nothing about WHAT it is; when the integrand is a
		// hyperelliptic differential the genus and the kind (first/second/third) are decidable
		// exactly, so record them on the trace.
		//
		// Deliberately additive: the RETURNED STRING is untouched, because "Non-elementary
		// integral" is compared literally by callers such as complex_path_integrals.go and by a
		// wide set of tests. The classifier declines on anything outside what it can prove, so a
		// non-hyperelliptic integrand simply gets no extra step.
		if classification, cerr := AlgebraicIntegralClassificationString(expr, variable); cerr == nil &&
			strings.TrimSpace(classification) != "" {
			// Titled distinctly from the algebraic core's "Abelian classification", which is a
			// STRONGER, certificate-backed statement emitted when the first/second-kind
			// obstruction verifies. This one is structural and always available for the family,
			// and it additionally names the KIND (first/second/third) that the certificate
			// message does not. Where both fire they agree; where the certificate is absent
			// (higher genus, or a certificate that declined) this is the only classification.
			tracer.AddStep("Hyperelliptic classification", classification, "")
		}
		return "Non-elementary integral", nil
	}

	// Display-only mode override for algebraic-log output.
	switch displayMode {
	case AlgebraicLogDisplayCanonical:
		if result != nil && result.IsElementary {
			canonical := FormatIntegrationResultWithMode(result, variable, AlgebraicLogDisplayCanonical)
			canonical = FinalizeOutput(canonical, OutputFinalizeOptions{
				Variable:                      variable,
				Builder:                       builder,
				VarSubstitutions:              result.VarSubstitutions,
				TrigArg:                       result.TrigArg,
				TrigRational:                  trigRational,
				ApplyLegacyTrigSimplification: true,
			})
			if canonical != "" {
				formatted = canonical
			}
		}
	case AlgebraicLogDisplayBoth:
		if result != nil && result.IsElementary {
			canonical := FormatIntegrationResultWithMode(result, variable, AlgebraicLogDisplayCanonical)
			canonical = FinalizeOutput(canonical, OutputFinalizeOptions{
				Variable:                      variable,
				Builder:                       builder,
				VarSubstitutions:              result.VarSubstitutions,
				TrigArg:                       result.TrigArg,
				TrigRational:                  trigRational,
				ApplyLegacyTrigSimplification: true,
			})
			canonical = strings.TrimSpace(canonical)
			explicit := strings.TrimSpace(formatted)
			if canonical != "" && explicit != "" && canonical != explicit {
				formatted = "Canonical: " + canonical + "\nExplicit: " + explicit
			}
		}
	}

	if displayMode != AlgebraicLogDisplayBoth {
		if simplified, ok := tryPostSimplifyShiftedSinRatioIntegral(parsed, expr, variable, formatted); ok {
			formatted = simplified
		}
	}

	if richTracer != nil {
		richTracer.PrintResult(expr, variable, formatted)
	}

	return formatted, nil
}

// parallelRischCandidateHasInternalConstant reports a formatted parallel-Risch candidate that names a
// splitting-field root the heuristic adjoined to its own field (nextSplitRootName); such a string is
// not an expression in the integrand's symbols and is rejected before any verification.
func parallelRischCandidateHasInternalConstant(formatted string) bool {
	return strings.Contains(formatted, "alpha_split_")
}
