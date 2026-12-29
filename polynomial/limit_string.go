package polynomial

import (
	"ferratica/ast"
	"errors"
	"fmt"
	"math/big"
	"strings"
)

const (
	limitPositiveInfinity = "Infinity"
	limitNegativeInfinity = "-Infinity"
	limitDoesNotExist     = "Does not exist"
)

type limitPointKind int

const (
	limitPointFinite limitPointKind = iota
	limitPointPosInf
	limitPointNegInf
)

type limitTraceContext struct {
	tracer                   Tracer
	disableSeriesFallback    bool
	disableComplexHeuristics bool
	// skipLeadingTerms is set for the quotients of derivatives: limitByLeadingTerms has seen the quotient itself.
	skipLeadingTerms bool
}

type limitEvalOptions struct {
	disableSeriesFallback    bool
	disableComplexHeuristics bool
}

// LimitString computes the symbolic limit of expr as variable approaches pointExpr.
// Optional dir may be "+" or "-" for one-sided finite limits.
func LimitString(expr, variable, pointExpr string, dirOpt ...string) (string, error) {
	return limitStringInternalWithOptions(expr, variable, pointExpr, NoOpTracer{}, nil, limitEvalOptions{}, dirOpt...)
}

// LimitStringNoSeriesFallback computes a symbolic limit while disabling the
// finite-point series fallback.
func LimitStringNoSeriesFallback(expr, variable, pointExpr string, dirOpt ...string) (string, error) {
	return limitStringInternalWithOptions(expr, variable, pointExpr, NoOpTracer{}, nil, limitEvalOptions{
		disableSeriesFallback: true,
	}, dirOpt...)
}

// limitStringLaurentProbe computes a symbolic limit for Laurent valuation work
// while disabling both the finite-point series fallback and the complex
// heuristic passes that can recurse back into Laurent probing.
func limitStringLaurentProbe(expr, variable, pointExpr string, dirOpt ...string) (string, error) {
	return limitStringInternalWithOptions(expr, variable, pointExpr, NoOpTracer{}, nil, limitEvalOptions{
		disableSeriesFallback:    true,
		disableComplexHeuristics: true,
	}, dirOpt...)
}

// LimitStringWithTrace computes a symbolic limit using the same engine as LimitString
// while emitting an educational trace through the provided tracer.
func LimitStringWithTrace(expr, variable, pointExpr, dir string, tracers ...Tracer) (string, error) {
	var tracer Tracer = NoOpTracer{}
	var richTracer *RichConsoleTracer
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
		if rt, ok := tracers[0].(*RichConsoleTracer); ok {
			richTracer = rt
		}
	}
	if dir == "" {
		return limitStringInternalWithOptions(expr, variable, pointExpr, tracer, richTracer, limitEvalOptions{})
	}
	return limitStringInternalWithOptions(expr, variable, pointExpr, tracer, richTracer, limitEvalOptions{}, dir)
}

// limitStringInternalWithOptions is the limit of one expression. A function by cases goes to
// limitByCases, and so does one with max, min or heaviside when the engine has declined it. What else
// it declines is tried by limit_steps.go.
func limitStringInternalWithOptions(expr, variable, pointExpr string, tracer Tracer, richTracer *RichConsoleTracer, opts limitEvalOptions, dirOpt ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	pointExpr, err := boundWithoutCases(pointExpr)
	if err != nil {
		return "", err
	}
	expr = withoutHiddenZeros(expr)
	cases, byCases := readCases(expr)
	if !byCases {
		result, err := limitStringWhole(expr, variable, pointExpr, tracer, richTracer, opts, dirOpt...)
		if err == nil {
			return result, nil
		}
		dir, dirErr := parseLimitDirection(dirOpt...)
		if dirErr != nil {
			return "", err
		}
		if result, handled, jumpErr := limitOfJumps(expr, variable, pointExpr, dir, opts); handled {
			return result, jumpErr
		}
		if cases, byCases = stepsRoute(expr); !byCases {
			if !opts.disableComplexHeuristics {
				if result, partsErr := limitOfRealParts(expr, variable, pointExpr, dir, opts); partsErr == nil {
					return result, nil
				}
				kind, point, pointErr := parseLimitPoint(pointExpr, variable)
				if pointErr == nil && kind == limitPointFinite {
					if parsed, parseErr := parseStandaloneExpr(expr); parseErr == nil {
						if result, gruntzErr := limitByGruntzAt(parsed, point, variable, dir); gruntzErr == nil {
							if tracer != nil {
								tracer.AddStep(limitGruntzPointStep.title, limitGruntzPointStep.description, result)
							}
							return result, nil
						}
					}
				}
				if pointErr == nil && kind != limitPointFinite {
					if parsed, parseErr := parseStandaloneExpr(expr); parseErr == nil {
						// As written: the normal form of the rules may have hidden what it can read.
						if result, gruntzErr := limitByGruntz(parsed, variable, kind == limitPointNegInf); gruntzErr == nil {
							if tracer != nil {
								tracer.AddStep(limitGruntzStep.title, limitGruntzStep.description, result)
							}
							return result, nil
						}
					}
					result, growthErr := limitByGrowth(expr, variable, kind == limitPointNegInf)
					if growthErr == nil {
						return result, nil
					}
					if errors.Is(growthErr, errLimitCondition) && !(errors.Is(err, errLimitCondition) && settledByAssumptions(growthErr)) {
						err = growthErr
					}
				}
			}
			return "", err
		}
		if result, casesErr := limitByCases(cases, variable, pointExpr, dir, opts); casesErr == nil {
			return result, nil
		}
		return "", err
	}
	dir, err := parseLimitDirection(dirOpt...)
	if err != nil {
		return "", err
	}
	var result string
	withoutAssumptions([]string{variable}, func() { // the values that equations give to the parameters
		cases = substituteAssumedValues(cases)
		if !isInfiniteBound(pointExpr) {
			pointExpr = RewriteUnderAssumptions(pointExpr)
		}
		result, err = limitByCases(cases, variable, pointExpr, dir, opts)
	})
	if err == nil && richTracer != nil {
		richTracer.PrintLimitHeader(expr, variable, pointExpr, dir)
		richTracer.PrintLimitResult(expr, variable, pointExpr, dir, result)
	}
	return result, err
}

// limitStringWhole is the limit of an expression by the rules, and under assumptions by an expansion
// as well (assumption_limit.go).
func limitStringWhole(expr, variable, pointExpr string, tracer Tracer, richTracer *RichConsoleTracer, opts limitEvalOptions, dirOpt ...string) (string, error) {
	rules := func(expr, pointExpr string) (string, error) {
		return limitStringByRules(expr, variable, pointExpr, tracer, richTracer, opts, dirOpt...)
	}
	if !anyAssumptionInForce() || opts.disableComplexHeuristics {
		return rules(expr, pointExpr)
	}
	return limitUnderAssumptions(expr, variable, pointExpr, rules, dirOpt...) // assumption_limit.go
}

func limitStringByRules(expr, variable, pointExpr string, tracer Tracer, richTracer *RichConsoleTracer, opts limitEvalOptions, dirOpt ...string) (string, error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}

	if richTracer != nil {
		rawDir, _ := parseLimitDirection(dirOpt...)
		richTracer.PrintLimitHeader(expr, variable, pointExpr, rawDir)
	}

	tracer.PushSection("Parse and Normalize")
	tracer.AddStep("Expression", "", expr)
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		tracer.PopSection()
		return "", err
	}
	asWritten := parsed
	parsed = limitNormalize(parsed, variable)
	tracer.AddStep("Normalized form", "Converted the input into the internal AST used for exact limit analysis.", formatExpr(parsed))

	dir, err := parseLimitDirection(dirOpt...)
	if err != nil {
		tracer.PopSection()
		return "", err
	}
	if dir != "" {
		tracer.AddStep("Direction", "One-sided finite limit requested.", dir)
	}

	pointKind, pointAST, err := parseLimitPoint(pointExpr, variable)
	if err != nil {
		tracer.PopSection()
		return "", err
	}
	if pointKind != limitPointFinite && dir != "" {
		tracer.PopSection()
		return "", fmt.Errorf("one-sided direction is only supported for finite limits")
	}
	tracer.AddStep("Limit point", describeLimitPoint(pointKind, pointAST), "")

	if out, handled, err := limitOfBessel(asWritten, variable, pointKind, pointAST, dir); handled { // bessel_limit.go
		tracer.PopSection()
		if err == nil {
			tracer.AddStep("Bessel functions", "Expanded the Bessel functions around the point, or replaced them by their limiting forms.", out)
			if richTracer != nil {
				richTracer.PrintLimitResult(expr, variable, pointExpr, dir, out)
			}
		}
		return out, err
	}

	localSimplified := simplifyLimitWorkingASTAt(parsed, variable, limitNonRealFinitePoint(pointAST))
	if formatExpr(localSimplified) != formatExpr(parsed) {
		tracer.AddStep("Simplification", "Applied local exact-cancellation and constant-call cleanup before the limit test.", formatExpr(localSimplified))
	}
	parsed = localSimplified
	tracer.PopSection()

	traceCtx := &limitTraceContext{
		tracer:                   tracer,
		disableSeriesFallback:    opts.disableSeriesFallback,
		disableComplexHeuristics: opts.disableComplexHeuristics,
	}
	var result string
	switch pointKind {
	case limitPointPosInf, limitPointNegInf:
		tracer.PushSection("Analyze Limit at Infinity")
		// The normal form writes the argument of abs through its real and imaginary parts, so the
		// absolute value is read first.
		isNegInfinity := pointKind == limitPointNegInf
		if out, ok := limitAtInfinityOfAbs(asWritten, variable, isNegInfinity, traceCtx); ok {
			result = out
		} else {
			result, err = limitAtInfinityStringWithTrace(parsed, variable, isNegInfinity, traceCtx)
		}
		tracer.PopSection()
	default:
		tracer.PushSection("Analyze Finite Limit")
		result, err = limitWithExpansion(traceCtx, func(ctx *limitTraceContext) (string, error) {
			return limitAtFinitePointStringWithTrace(parsed, variable, pointAST, dir, 8, ctx)
		}, func() (string, limitStepText, error) {
			out, err := limitByExpansion(asWritten, pointAST, variable, dir, false)
			return out, limitExpansionStep, err
		})
		tracer.PopSection()
	}
	if err != nil {
		return "", err
	}
	if richTracer != nil {
		richTracer.PrintLimitResult(expr, variable, pointExpr, dir, result)
	}
	return result, nil
}

func parseLimitPoint(pointExpr, variable string) (limitPointKind, ast.Expr, error) {
	raw := strings.TrimSpace(strings.ToLower(pointExpr))
	switch raw {
	case "inf", "+inf", "infinity", "+infinity", "oo", "+oo", "∞", "+∞":
		return limitPointPosInf, nil, nil
	case "-inf", "-infinity", "-oo", "-∞":
		return limitPointNegInf, nil, nil
	}

	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil {
		return limitPointFinite, nil, err
	}
	pointAST = limitNormalize(pointAST, variable)
	if containsVariable(pointAST, variable) {
		return limitPointFinite, nil, fmt.Errorf("limit point must be constant with respect to %s", variable)
	}
	return limitPointFinite, pointAST, nil
}

func parseLimitDirection(dirOpt ...string) (string, error) {
	if len(dirOpt) == 0 {
		return "", nil
	}
	raw := strings.TrimSpace(strings.ToLower(dirOpt[0]))
	if raw == "" {
		return "", nil
	}
	if strings.HasPrefix(raw, "dir=") {
		raw = strings.TrimSpace(raw[len("dir="):])
	}
	raw = strings.Trim(raw, "\"'")
	switch raw {
	case "+", "plus", "right", "r":
		return "+", nil
	case "-", "minus", "left", "l":
		return "-", nil
	default:
		return "", fmt.Errorf("invalid limit direction %q (use + or -)", dirOpt[0])
	}
}

func limitAtFinitePointString(parsed ast.Expr, variable string, point ast.Expr, dir string, lhopitalBudget int) (string, error) {
	return limitAtFinitePointStringWithTrace(parsed, variable, point, dir, lhopitalBudget, nil)
}

func limitAtFinitePointStringWithTrace(parsed ast.Expr, variable string, point ast.Expr, dir string, lhopitalBudget int, traceCtx *limitTraceContext) (string, error) {
	out, _, err := limitAtFinitePointStringCert(parsed, variable, point, dir, lhopitalBudget, traceCtx)
	return out, err
}

// limitAtFinitePointStringCert is limitAtFinitePointStringWithTrace with one more
// result: sidesCertified is true when a "Does not exist" answer for a two-sided
// request is certified to mean that the right-hand and left-hand limits both
// exist in the extended reals and differ (an odd-order pole, or two one-sided
// limits that were computed and differ). That is the only "Does not exist" that
// L'Hopital's rule may carry from a quotient of derivatives back to the
// quotient itself.
func limitAtFinitePointStringCert(parsed ast.Expr, variable string, point ast.Expr, dir string, lhopitalBudget int, traceCtx *limitTraceContext) (string, bool, error) {
	// At a non-real point the variable is complex: sqrt(s^2) is sigma*s for the sign of Re s(p), not
	// |s|, and a radical that sits on the cut there declines (limit_sqrt_complex_point.go).
	nonRealPoint := limitNonRealFinitePoint(point)
	parsed = simplifyLimitWorkingASTAt(parsed, variable, nonRealPoint)
	if limitSqrtOfSquareOnCut(parsed, variable, nonRealPoint) {
		return "", false, errLimitUndetermined
	}
	// A root, logarithm, rational power or inverse function whose argument takes a value ON its cut
	// at the non-real point reaches both sides of the cut (limit_cut_classify.go).
	if nonRealPoint != nil && limitCutBlocksAtNonRealPoint(parsed, variable, nonRealPoint) {
		return "", false, errLimitUndetermined
	}

	// abs(a) and sign(a) of an argument free of the variable are numbers as x varies: carry them
	// as symbols so the routes below treat them as parameters, and put the calls back in the answer.
	if abstracted, standIns := limitAbstractConstantNonAnalyticCalls(parsed, variable, point); len(standIns) > 0 {
		out, cert, err := limitAtFinitePointStringCert(abstracted, variable, point, dir, lhopitalBudget, traceCtx)
		if err != nil {
			return out, cert, err
		}
		return limitRestoreStandIns(out, standIns), cert, nil
	}

	// A principal square root whose radicand is a non-real-valued function that sits on the cut
	// (-inf, 0] at a REAL point is read from the side of the cut the radicand approaches from, not
	// from above: direct substitution returned sqrt(i^2) = i for sqrt((x+i)^2) at 0, whose sides are
	// +i and -i (Ferratica-rzjxy, limit_cut_root_real_point.go).
	if out, cert, handled, err := limitResolveCutRootsFinitePoint(parsed, variable, point, nonRealPoint, dir, lhopitalBudget, traceCtx); handled {
		return out, cert, err
	}

	// abs and sign are not analytic where their argument vanishes, so the routes below that read
	// the VALUE at the point or differentiate (direct substitution, L'Hopital, the series
	// fallback) are not valid across them. Resolve each call on each side of the point first
	// (Ferratica-w8caq); what cannot be resolved is declined further down.
	if out, cert, handled, err := limitResolveAbsSignFinitePoint(parsed, variable, point, dir, lhopitalBudget, traceCtx); handled {
		return out, cert, err
	}

	// gamma, digamma and polygamma at a non-positive integer are poles, not values: rewrite them by
	// their recurrences before anything reads the expression at the point
	// (limit_hyperbolic_gamma.go, Ferratica-plumu).
	if nonRealPoint == nil {
		if rewritten, ok := limitRewriteGammaPoles(parsed, variable, point); ok {
			rewritten = simplifyLimitWorkingAST(limitNormalize(rewritten, variable), variable)
			traceLimitStep(traceCtx, "Gamma recurrence", "Read each Gamma-family function at the limit point: a factor Gamma(k) is (k-1)!, and at a pole Gamma(z+1) = z*Gamma(z), psi(z+1) = psi(z) + 1/z are applied until the argument is regular there.", formatExpr(rewritten))
			out, cert, err := limitAtFinitePointStringCert(rewritten, variable, point, dir, lhopitalBudget, traceCtx)
			if err != nil {
				return out, cert, err
			}
			return foldGammaAtPositiveIntegers(out, variable), cert, nil
		}
	}

	if val, ok := tryEvaluateFiniteLimitDirect(parsed, variable, point); ok {
		traceLimitStep(traceCtx, "Direct substitution", "The normalized expression is defined at the limit point.", val)
		return val, false, nil
	}

	if call, ok := parsed.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 && strings.EqualFold(call.Callee.Name, "exp") && lhopitalBudget > 0 {
		if transformed, ok := tryLimitExpComposition(call.Args[0], variable, point, dir, lhopitalBudget); ok {
			traceLimitStep(traceCtx, "Exponential composition", "Reduced exp(u(x)) to the limit of its exponent and reconstructed the result.", transformed)
			return transformed, false, nil
		}
	}

	if pow, ok := parsed.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && lhopitalBudget > 0 {
		if transformed, ok := tryLimitPowerLogTransform(pow, variable, point, dir, lhopitalBudget); ok {
			traceLimitStep(traceCtx, "Log-transform of power", "Rewrote an indeterminate power via exp(g(x)·log(f(x))).", transformed)
			return transformed, false, nil
		}
	}

	if out, ok, err := limitAtFinitePointRational(parsed, variable, point, dir); err != nil {
		return "", false, err
	} else if ok {
		traceLimitStep(traceCtx, "Rational valuation", "Used cancellation/valuation on the local rational model around the limit point.", out)
		// For a two-sided request "Does not exist" here is an odd-order pole: the
		// sides are +Infinity and -Infinity.
		return out, dir == "" && out == limitDoesNotExist, nil
	}

	// tan, sec, cot, csc, coth, csch at a simple pole: +-infinity by the sign of N(p)/D'(p), or "Does
	// not exist" two-sided. Direct substitution and the series fallback never produce a value there.
	if out, cert, ok := limitSimpleTrigPole(parsed, variable, point, dir); ok {
		traceLimitStep(traceCtx, "Simple trig pole", "The function is N/D with D(p) = 0, N(p) != 0 and D'(p) != 0, so it has a simple pole and the sign of N(p)/D'(p) fixes each side.", out)
		return out, cert, nil
	}

	// A hyperbolic function of the variable that direct substitution could not read (a pole of coth
	// or csch, or a 0/0 with sinh) is replaced by its definition through exp, on which L'Hopital
	// and the series rules work; the builder's placeholder for it is not a constant
	// (limit_hyperbolic_gamma.go, Ferratica-plumu).
	if expanded, ok := expandVariableHyperbolicCalls(parsed, variable); ok {
		expanded = limitNormalize(expanded, variable)
		traceLimitStep(traceCtx, "Exponential form", "Rewrote the hyperbolic functions through exp: sinh u = (e^u - e^-u)/2, cosh u = (e^u + e^-u)/2.", formatExpr(expanded))
		return limitAtFinitePointStringCert(expanded, variable, point, dir, lhopitalBudget, traceCtx)
	}

	// An abs/sign call that could not be resolved (its argument is not a rational function of x, or
	// the sign of its leading coefficient is undecidable) is not analytic at its zeros: decline
	// instead of differentiating through it, which is what made abs(x) at 5 run for minutes.
	if limitHasUnresolvedNonAnalyticCall(parsed) {
		return "", false, errLimitUndetermined
	}

	if lhopitalBudget > 0 {
		if div, ok := parsed.(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv {
			if apply, err := shouldApplyLHopital(div, variable, point); err != nil {
				return "", false, err
			} else if apply {
				if nonRealPoint == nil && (traceCtx == nil || !traceCtx.skipLeadingTerms) {
					if out, ok := limitByLeadingTerms(div.Left, div.Right, variable, point, dir); ok {
						traceLimitStep(traceCtx, "Leading terms", fmt.Sprintf("Numerator and denominator vanish to order %d or higher, so both were expanded at the point, and the quotient of their leading terms decides.", limitLeadingFrom), out)
						return out, dir == "" && out == limitDoesNotExist, nil
					}
				}
				numPrime, err := limitDifferentiate(ast.Format(div.Left), variable)
				denPrime := ""
				if err == nil {
					denPrime, err = limitDifferentiate(ast.Format(div.Right), variable)
				}
				if errors.Is(err, errBranchUnsafeRadical) {
					// The derivative of a radical that is not principal in the tower is not the
					// derivative of the function: decline this step, not the whole limit.
					traceLimitStep(traceCtx, "L'Hôpital declined", "A derivative would need a radical identification that holds only up to a root of unity; trying the remaining rules.", "")
				} else if err != nil {
					return "", false, err
				} else if out, cert, decided, lerr := limitLHopitalStep(numPrime, denPrime, variable, point, dir, lhopitalBudget, traceCtx); lerr != nil {
					return out, false, lerr
				} else if decided {
					return out, cert, nil
				}
			}
		}
	}

	// Oscillation / squeeze fallback for classic bounded periodic families, e.g.
	// sin(1/x) at x->0 (DNE) and x*sin(1/x) at x->0 (0).
	if out, ok := tryLimitOscillationOrSqueeze(parsed, variable, point, dir, lhopitalBudget); ok {
		traceLimitStep(traceCtx, "Oscillation / squeeze", "Detected a bounded oscillatory factor and applied the corresponding obstruction or squeeze rule.", out)
		return out, false, nil
	}

	if dir == "" && (traceCtx == nil || !traceCtx.disableComplexHeuristics) {
		if out, ok := tryComplexAnalyticQuotientLimit(parsed, variable, point, lhopitalBudget); ok {
			traceLimitStep(traceCtx, "Complex analytic quotient", "Resolved a complex removable quotient by evaluating numerator/denominator (or their derivatives) directly at the complex point before invoking series heuristics.", out)
			return out, false, nil
		}
	}

	// The series engine is shared with the public series command and runs its own towers in the
	// algebraic radical mode, so it is run only on an expression the branch-safe builder accepts as
	// written (limitSeriesFallbackIsBranchSafe).
	if (traceCtx == nil || !traceCtx.disableSeriesFallback) && limitSeriesFallbackIsBranchSafe(parsed, variable) {
		pointStr := ast.Format(point)
		// Order 0 first: the limit is read from the leading Laurent term, and the
		// cost of the Laurent coefficients grows steeply with the order (9 s at
		// order 4 against 0.6 s at order 0 for the tan-half-angle quotients that
		// L'Hopital produces from sin(x)^3). Higher orders remain the fallback.
		// An order-0 series that is empty ("0") is not taken at face value: the
		// Laurent search also reports an empty series for input it cannot expand
		// (z/conj(z)), so a limit of 0 is confirmed by the higher orders.
		orders := []int{4, 6, 8, 10, 12, 16}
		if !containsComplexNonHolomorphicStructure(parsed) {
			orders = append([]int{0}, orders...)
		}
		for _, order := range orders {
			series, err := SeriesString(ast.Format(parsed), variable, pointStr, fmt.Sprintf("%d", order))
			if err != nil {
				continue
			}
			if order == 0 && strings.TrimSpace(series) == "0" {
				continue
			}
			seriesAST, err := parseStandaloneExpr(series)
			if err != nil {
				continue
			}
			seriesAST = limitNormalize(seriesAST, variable)
			// When the engine does not certify a pole it falls back to the Taylor reading, whose
			// constant coefficient is the expression evaluated AT the point: sec(x) about pi/2 comes
			// back as "sec(pi/2)". A series that contains an undefined constant is not a series of
			// the expression, so it is not read for a limit.
			if limitTrigPoleAtPoint(seriesAST, variable, point) {
				continue
			}
			// The same for a coefficient that divides by a constant equal to 0: exp(sec(x)^2)
			// about pi/2 comes back with sec written through the half-angle tangent, 1/(t^2 - 1)^2
			// at t = 1.
			// A higher order keeps the same coefficient, so the search stops here.
			if limitSeriesHasUndefinedConstant(seriesAST, variable, point) {
				break
			}
			if out, ok, err := limitAtFinitePointRational(seriesAST, variable, point, dir); err == nil && ok {
				traceLimitStep(traceCtx, "Series expansion", fmt.Sprintf("Used a truncated series of order %d about %s.", order, pointStr), series)
				traceLimitStep(traceCtx, "Series limit", "Read the dominant term of the series to determine the limit.", out)
				return out, dir == "" && out == limitDoesNotExist, nil
			}
		}
	}

	if dir == "" && (traceCtx == nil || !traceCtx.disableComplexHeuristics) {
		if out, ok := tryComplexPathLimitNonExistence(parsed, variable, point, lhopitalBudget); ok {
			traceLimitStep(traceCtx, "Complex path obstruction", "Compared independent approach paths in the complex plane after scalar cancellation methods were exhausted.", out)
			return out, false, nil
		}
	}

	// Last resort: approach the point through x = p +- 1/s and let the growth
	// hierarchy at infinity decide, e.g. x*exp(1/x) or (x-1)*log(x-1).
	if traceCtx == nil || !(traceCtx.disableSeriesFallback && traceCtx.disableComplexHeuristics) {
		if out, ok := tryLimitViaReciprocalApproach(parsed, variable, point, dir); ok {
			traceLimitStep(traceCtx, "Reciprocal approach", "Substituted x = p +- 1/s for the one-sided approach and compared growth rates as s -> infinity.", out)
			return out, dir == "" && out == limitDoesNotExist, nil
		}
	}

	return "", false, fmt.Errorf("unable to determine limit symbolically")
}

// limitLHopitalStep runs one L'Hopital step from the derivatives of the numerator and denominator.
// decided is false when the quotient of derivatives is inconclusive and the other rules must run.
func limitLHopitalStep(numPrime, denPrime, variable string, point ast.Expr, dir string, lhopitalBudget int, traceCtx *limitTraceContext) (out string, sidesCertified bool, decided bool, err error) {
	nextExpr := "(" + numPrime + ")/(" + denPrime + ")"
	nextParsed, err := parseStandaloneExpr(nextExpr)
	if err != nil {
		return "", false, false, err
	}
	nextParsed = limitNormalize(nextParsed, variable)
	traceLimitStep(traceCtx, "L'Hôpital step", "Both numerator and denominator vanish, so the quotient is replaced by the quotient of derivatives.", nextExpr)
	next := &limitTraceContext{}
	if traceCtx != nil {
		*next = *traceCtx
	}
	next.skipLeadingTerms = true
	out, sidesCertified, err = limitAtFinitePointStringCert(nextParsed, variable, point, dir, lhopitalBudget-1, next)
	if err != nil {
		return out, false, false, err
	}
	// L'Hopital's rule is an implication (Rudin, Principles of
	// Mathematical Analysis, Thm 5.13): lim f'/g' = L (finite or
	// +-infinity) gives lim f/g = L. "Does not exist" for f'/g' says
	// nothing about f/g: x^2 sin(1/x) / sin(x) -> 0 although the
	// derivative quotient oscillates. A quotient of derivatives whose
	// two sides merely disagree still settles the one-sided limits,
	// and so the two-sided one.
	if out != limitDoesNotExist {
		traceLimitStep(traceCtx, "L'Hôpital result", "Resolved the transformed quotient.", out)
		return out, false, true, nil
	}
	if dir == "" {
		if sidesCertified {
			traceLimitStep(traceCtx, "L'Hôpital result", "The one-sided quotients of derivatives exist and differ.", out)
			return limitDoesNotExist, true, true, nil
		}
		if both, ok := limitFromOneSidedLHopital(nextParsed, variable, point, lhopitalBudget-1, traceCtx); ok {
			traceLimitStep(traceCtx, "L'Hôpital result", "The one-sided quotients of derivatives resolve.", both)
			return both, both == limitDoesNotExist, true, nil
		}
	}
	traceLimitStep(traceCtx, "L'Hôpital inconclusive", "The quotient of derivatives has no limit, which says nothing about the original quotient; trying the remaining rules.", "")
	return "", false, false, nil
}

// limitFromOneSidedLHopital decides a two-sided limit from the right-hand and
// left-hand limits of a quotient of derivatives (L'Hopital's rule holds one-sided,
// Rudin Thm 5.13), for the case where the two-sided quotient reported that it has
// no limit because its sides differ.
func limitFromOneSidedLHopital(next ast.Expr, variable string, point ast.Expr, budget int, traceCtx *limitTraceContext) (string, bool) {
	// Keep the caller's switches (no series fallback, no complex heuristics) but
	// not its tracer: the one-sided runs are bookkeeping, not part of the story.
	var quiet *limitTraceContext
	if traceCtx != nil {
		quiet = &limitTraceContext{
			tracer:                   NoOpTracer{},
			disableSeriesFallback:    traceCtx.disableSeriesFallback,
			disableComplexHeuristics: traceCtx.disableComplexHeuristics,
			skipLeadingTerms:         true,
		}
	}
	right, err := limitAtFinitePointStringWithTrace(next, variable, point, "+", budget, quiet)
	if err != nil {
		return "", false
	}
	left, err := limitAtFinitePointStringWithTrace(next, variable, point, "-", budget, quiet)
	if err != nil {
		return "", false
	}
	return combineOneSidedLimits(right, left)
}

type complexPathLimitResult struct {
	real      string
	imag      string
	diverges  bool
	resolved  bool
	pathLabel string
}

func tryComplexPathLimitNonExistence(parsed ast.Expr, variable string, point ast.Expr, budget int) (string, bool) {
	if parsed == nil || point == nil || budget <= 0 {
		return "", false
	}
	if !containsComplexLimitSensitiveStructure(parsed) && !containsComplexLiteralOrI(point) {
		return "", false
	}

	pathVar := chooseFreshAuxVar(ast.NewAdd(cloneExprAST(parsed), cloneExprAST(point)), "t")
	paths := []struct {
		label string
		expr  ast.Expr
	}{
		{
			label: "real",
			expr:  ast.NewAdd(cloneExprAST(point), ast.NewVariable(pathVar)),
		},
		{
			label: "imaginary",
			expr: ast.NewAdd(
				cloneExprAST(point),
				ast.NewMul(&ast.Symbol{Name: "i"}, ast.NewVariable(pathVar)),
			),
		},
		{
			label: "diagonal",
			expr: ast.NewAdd(
				cloneExprAST(point),
				ast.NewAdd(
					ast.NewVariable(pathVar),
					ast.NewMul(&ast.Symbol{Name: "i"}, ast.NewVariable(pathVar)),
				),
			),
		},
	}

	results := make([]complexPathLimitResult, 0, len(paths))
	for _, path := range paths {
		if result, ok := evaluateComplexPathLimit(parsed, variable, pathVar, path.label, path.expr, budget); ok {
			if result.diverges {
				return limitDoesNotExist, true
			}
			for _, prior := range results {
				if prior.diverges {
					return limitDoesNotExist, true
				}
				if prior.resolved && result.resolved && (prior.real != result.real || prior.imag != result.imag) {
					return limitDoesNotExist, true
				}
			}
			results = append(results, result)
		}
	}

	return "", false
}

func tryComplexAnalyticQuotientLimit(parsed ast.Expr, variable string, point ast.Expr, budget int) (string, bool) {
	if parsed == nil || point == nil || budget <= 0 {
		return "", false
	}
	if containsComplexNonHolomorphicStructure(parsed) {
		return "", false
	}
	div, ok := parsed.(*ast.BinaryExpr)
	// The complex evaluator folds a literal 0 factor like the field builder does
	// (x*exp(1/x) at 0 is 0*exp(1/0) = 0), so an operand that is undefined at the
	// point must be declined before it is evaluated (bead packq).
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		if limitExprUndefinedAtPoint(parsed, variable, point) {
			return "", false
		}
	} else if limitExprUndefinedAtPoint(div.Left, variable, point) || limitExprUndefinedAtPoint(div.Right, variable, point) {
		return "", false
	}
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		_, text, err := evaluateComplexExprAtASTPoint(parsed, cloneExprAST(point), variable)
		if err != nil {
			return "", false
		}
		return simplifyLimitOutputText(text, variable), true
	}

	numVal, _, err := evaluateComplexExprAtASTPoint(div.Left, cloneExprAST(point), variable)
	if err != nil {
		return "", false
	}
	denVal, _, err := evaluateComplexExprAtASTPoint(div.Right, cloneExprAST(point), variable)
	if err != nil {
		return "", false
	}
	numVal = collapseStandaloneComplexConstExpr(numVal)
	denVal = collapseStandaloneComplexConstExpr(denVal)

	denZero := complexConstExprIsZero(denVal)
	numZero := complexConstExprIsZero(numVal)
	if !denZero {
		quot, err := complexDiv(numVal, denVal)
		if err != nil {
			return "", false
		}
		return simplifyLimitOutputText(formatStandaloneComplexExpr(collapseStandaloneComplexConstExpr(quot)), variable), true
	}
	if !numZero {
		return "", false
	}

	numPrime, err := limitDifferentiate(ast.Format(div.Left), variable)
	if err != nil {
		return "", false
	}
	denPrime, err := limitDifferentiate(ast.Format(div.Right), variable)
	if err != nil {
		return "", false
	}
	nextParsed, err := parseStandaloneExpr("(" + numPrime + ")/(" + denPrime + ")")
	if err != nil {
		return "", false
	}
	nextParsed = limitNormalize(nextParsed, variable)
	return tryComplexAnalyticQuotientLimit(nextParsed, variable, point, budget-1)
}

func containsComplexNonHolomorphicStructure(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral, *ast.Symbol:
		return false
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		return containsComplexNonHolomorphicStructure(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		return containsComplexNonHolomorphicStructure(n.Left) || containsComplexNonHolomorphicStructure(n.Right)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "conj", "conjugate", "re", "im", "abs", "modulus":
			return true
		}
		for _, arg := range n.Args {
			if containsComplexNonHolomorphicStructure(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func complexConstExprIsZero(cc *complexConstExpr) bool {
	if cc == nil {
		return true
	}
	return isZeroStandaloneRealExpr(cc.Re) && isZeroStandaloneRealExpr(cc.Im)
}

func evaluateComplexPathLimit(parsed ast.Expr, variable, pointVar, label string, path ast.Expr, budget int) (complexPathLimitResult, bool) {
	substituted := substituteSymbolAST(cloneExprAST(parsed), variable, cloneExprAST(path))
	substituted = limitNormalize(substituted, pointVar)
	cc, err := evalStandaloneComplexSymbolicExpr(substituted)
	if err != nil || cc == nil {
		return complexPathLimitResult{}, false
	}

	realExpr := simplifyLimitPathComponent(cc.Re, pointVar)
	imagExpr := simplifyLimitPathComponent(cc.Im, pointVar)

	realLimit, err := limitAtFinitePointString(realExpr, pointVar, ast.NewNumberLiteral(big.NewRat(0, 1)), "+", budget-1)
	if err != nil {
		return complexPathLimitResult{}, false
	}
	imagLimit, err := limitAtFinitePointString(imagExpr, pointVar, ast.NewNumberLiteral(big.NewRat(0, 1)), "+", budget-1)
	if err != nil {
		return complexPathLimitResult{}, false
	}

	result := complexPathLimitResult{
		real:      realLimit,
		imag:      imagLimit,
		resolved:  true,
		pathLabel: label,
	}
	if realLimit == limitDoesNotExist || imagLimit == limitDoesNotExist ||
		realLimit == limitPositiveInfinity || realLimit == limitNegativeInfinity ||
		imagLimit == limitPositiveInfinity || imagLimit == limitNegativeInfinity {
		result.diverges = true
	}
	return result, true
}

func simplifyLimitPathComponent(expr ast.Expr, variable string) ast.Expr {
	normalized := simplifyLimitWorkingAST(expr, variable)
	if simplified, err := limitSimplifyString(ast.Format(normalized), variable); err == nil {
		if parsed, parseErr := parseStandaloneExpr(simplified); parseErr == nil {
			return simplifyLimitWorkingAST(parsed, variable)
		}
	}
	return normalized
}

func simplifyLimitWorkingAST(expr ast.Expr, variable string) ast.Expr {
	return simplifyLimitWorkingASTAt(expr, variable, nil)
}

// simplifyLimitWorkingASTAt is simplifyLimitWorkingAST for a limit at point: point is nil when the
// variable is real (a real or infinite limit point, or an auxiliary real variable) and the
// non-real limit point otherwise, where sqrt(s^2) takes the sign rule instead of abs
// (limit_sqrt_complex_point.go).
func simplifyLimitWorkingASTAt(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	cleaned := limitNormalize(cloneExprAST(expr), variable)
	cleaned = rewriteExactMulDivCancellationDeep(cleaned)
	cleaned = rewriteNeutralElements(cleaned)
	cleaned = simplifyKnownConstantCallsAST(cleaned)
	cleaned = rewriteExactMulDivCancellationDeep(cleaned)
	cleaned = rewriteNeutralElements(cleaned)
	cleaned = simplifyKnownConstantCallsAST(cleaned)
	// sqrt(s^2) is |s|, not s, for real s; the normalization above can also leave an abs as the
	// modulus sqrt(s^2 + 0^2). Restore abs before anything reads the radical (limit_principal_branch.go).
	return limitRewriteSqrtOfSquaresAt(rewriteNeutralElements(cleaned), variable, point)
}

func rewriteExactMulDivCancellationDeep(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return rewriteExactMulDivCancellation(rewriteNeutralElements(&ast.UnaryExpr{
			Op:   e.Op,
			Expr: rewriteExactMulDivCancellationDeep(e.Expr),
		}))
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteExactMulDivCancellationDeep(arg)
		}
		return rewriteExactMulDivCancellation(rewriteNeutralElements(ast.NewCall(e.Callee.Name, args...)))
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		rebuilt := &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteExactMulDivCancellationDeep(e.Left),
			Right: rewriteExactMulDivCancellationDeep(e.Right),
		}
		if rebuilt.Op == ast.BinaryDiv {
			if innerDiv, ok := rebuilt.Right.(*ast.BinaryExpr); ok && innerDiv != nil && innerDiv.Op == ast.BinaryDiv && isOneLiteral(innerDiv.Left) {
				return rewriteNeutralElements(ast.NewMul(rebuilt.Left, cloneExprAST(innerDiv.Right)))
			}
		}
		return rewriteExactMulDivCancellation(rewriteNeutralElements(rebuilt))
	default:
		return expr
	}
}

func containsComplexLimitSensitiveStructure(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.ComplexLiteral:
		return true
	case *ast.Symbol:
		if n == nil {
			return false
		}
		return strings.EqualFold(strings.TrimSpace(n.Name), "i")
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		return containsComplexLimitSensitiveStructure(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		return containsComplexLimitSensitiveStructure(n.Left) || containsComplexLimitSensitiveStructure(n.Right)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "conj", "conjugate", "re", "im":
			return true
		}
		for _, arg := range n.Args {
			if containsComplexLimitSensitiveStructure(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func containsComplexLiteralOrI(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.ComplexLiteral:
		return true
	case *ast.Symbol:
		if n == nil {
			return false
		}
		return strings.EqualFold(strings.TrimSpace(n.Name), "i")
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		return containsComplexLiteralOrI(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		return containsComplexLiteralOrI(n.Left) || containsComplexLiteralOrI(n.Right)
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, arg := range n.Args {
			if containsComplexLiteralOrI(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func tryLimitOscillationOrSqueeze(parsed ast.Expr, variable string, point ast.Expr, dir string, budget int) (string, bool) {
	if parsed == nil {
		return "", false
	}

	// Unary minus: preserve DNE/0, flip infinities if we ever return them.
	if u, ok := parsed.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		if out, ok := tryLimitOscillationOrSqueeze(u.Expr, variable, point, dir, budget); ok {
			switch out {
			case limitPositiveInfinity:
				return limitNegativeInfinity, true
			case limitNegativeInfinity:
				return limitPositiveInfinity, true
			default:
				return out, true
			}
		}
	}

	// Direct oscillatory periodic call.
	if call, ok := parsed.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		switch name {
		case "sin", "cos", "tan":
			if ok := argIsUnboundedAtPoint(call.Args[0], variable, point, dir, budget); ok {
				return limitDoesNotExist, true
			}
		}
	}
	// (-1)^g = exp(i*pi*g) has modulus 1 and no limit while g is unbounded.
	if g, ok := limitBoundedOscillationArg(parsed); ok && containsVariable(g, variable) {
		if argIsUnboundedAtPoint(g, variable, point, dir, budget) {
			return limitDoesNotExist, true
		}
	}

	// Squeeze: vanishing amplitude times bounded oscillation.
	//
	// Implemented for a factor sin(g), cos(g) or (-1)^g whose argument g is
	// unbounded at the limit point, so the factor is oscillatory with modulus at
	// most 1. Quotients are read as products with the reciprocal of the divisor.
	//
	// With rest = the product of the other factors:
	//   - rest -> 0: |factor * rest| <= |rest| -> 0, the squeeze theorem.
	//   - rest -> a nonzero constant c: if factor*rest had a limit L, then
	//     factor = (factor*rest)/rest would tend to L/c, but it has no limit.
	//   - rest -> +-infinity: factor*rest has no limit either, since |rest| is
	//     eventually larger than any bound while the factor keeps returning to
	//     values of modulus 1 and, for sin and cos, to 0.
	// Any other rest (a parameter that may vanish, "Does not exist") decides
	// nothing, and the limit stays undecided.
	var factors []ast.Expr
	flattenMulDivAST(parsed, &factors)
	if len(factors) >= 2 {
		oscIdx := -1
		for i, f := range factors {
			g, ok := limitBoundedOscillationArg(f)
			if !ok {
				continue
			}
			if argIsUnboundedAtPoint(g, variable, point, dir, budget) {
				oscIdx = i
				break
			}
		}

		if oscIdx >= 0 {
			rest := multiplyAllExceptIndex(factors, oscIdx)
			rest = limitNormalize(rest, variable)
			nextBudget := budget - 1
			if nextBudget < 0 {
				nextBudget = 0
			}
			restLimit, err := limitAtFinitePointString(rest, variable, point, dir, nextBudget)
			if err == nil {
				switch {
				case restLimit == "0":
					return "0", true
				case restLimit == limitPositiveInfinity, restLimit == limitNegativeInfinity,
					limitTextIsCertifiedNonzeroConstant(restLimit):
					return limitDoesNotExist, true
				}
			}
		}
	}

	return "", false
}

func argIsUnboundedAtPoint(arg ast.Expr, variable string, point ast.Expr, dir string, budget int) bool {
	if arg == nil {
		return false
	}
	if budget <= 0 {
		return false
	}
	lim, err := limitAtFinitePointString(limitNormalize(arg, variable), variable, point, dir, budget-1)
	if err != nil {
		return false
	}
	return lim == limitPositiveInfinity || lim == limitNegativeInfinity || lim == limitDoesNotExist
}

// flattenMulDivAST flattens products and quotients into a factor list, reading
// a/b as a * (1/b).
func flattenMulDivAST(expr ast.Expr, out *[]ast.Expr) {
	if out == nil {
		return
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil {
		switch b.Op {
		case ast.BinaryMul:
			flattenMulDivAST(b.Left, out)
			flattenMulDivAST(b.Right, out)
			return
		case ast.BinaryDiv:
			flattenMulDivAST(b.Left, out)
			*out = append(*out, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), b.Right))
			return
		}
	}
	*out = append(*out, expr)
}

func multiplyAllExceptIndex(factors []ast.Expr, skip int) ast.Expr {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	if skip < 0 || skip >= len(factors) {
		return one
	}

	var out ast.Expr
	for i, f := range factors {
		if i == skip {
			continue
		}
		if out == nil {
			out = f
		} else {
			out = ast.NewMul(out, f)
		}
	}
	if out == nil {
		return one
	}
	return out
}

func tryEvaluateFiniteLimitDirect(parsed ast.Expr, variable string, point ast.Expr) (string, bool) {
	if containsComplexNonHolomorphicStructure(parsed) {
		return "", false
	}
	// Substituting the point is a limit only where the expression is defined
	// there. The field builder folds a literal 0 factor or numerator before it
	// reads the other operand, so 0/sin(0)^3 and 0*exp(1/0) would "evaluate" to 0
	// (bead packq). Decline instead; the other routes decide such limits.
	if limitExprUndefinedAtPoint(parsed, variable, point) {
		return "", false
	}
	// sign(u) is continuous only where u != 0: its VALUE at a zero of u is not the limit
	// (Ferratica-w8caq).
	if limitJumpCallBlocksSubstitution(parsed, variable, point) {
		return "", false
	}
	rf, builder, ok := evaluateExprAtPointRF(parsed, variable, point)
	if !ok || rf == nil {
		return "", false
	}
	out := FinalizeOutput(rf.Simplify().String(), OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
	})
	return out, true
}

func tryLimitPowerLogTransform(pow *ast.BinaryExpr, variable string, point ast.Expr, dir string, budget int) (string, bool) {
	if pow == nil || budget <= 0 {
		return "", false
	}
	// u^g = exp(g*log(u)) holds for u > 0 only. A constant base u <= 0 has its
	// own rule, and the log transform must not be tried for it (bead packq:
	// (-1)^n was read as the constant -1).
	if base, ok := evalNumericRationalConstant(pow.Left); ok {
		if base.Sign() <= 0 {
			return tryLimitNonPositiveConstantBasePower(pow, base, variable, point, dir, budget)
		}
		if out, ok := tryLimitPositiveConstantBaseInfinitePower(pow, base, variable, point, dir, budget); ok {
			return out, true
		}
	}
	var logTerm ast.Expr = ast.NewMul(pow.Right, ast.NewLog(pow.Left))
	if expDiv, ok := pow.Right.(*ast.BinaryExpr); ok && expDiv != nil && expDiv.Op == ast.BinaryDiv {
		// Put reciprocal exponents into quotient form to expose 0/0 structures
		// for L'Hopital, e.g. (1/x)*log(1+x) -> log(1+x)/x.
		logTerm = ast.NewDiv(ast.NewMul(expDiv.Left, ast.NewLog(pow.Left)), expDiv.Right)
	}
	exponentLimit, err := limitAtFinitePointString(limitNormalize(logTerm, variable), variable, point, dir, budget-1)
	if err != nil {
		return "", false
	}
	switch exponentLimit {
	case limitDoesNotExist:
		return limitDoesNotExist, true
	case limitPositiveInfinity:
		return limitPositiveInfinity, true
	case limitNegativeInfinity:
		return "0", true
	default:
		exponentLimit = simplifyLimitOutputText(exponentLimit, variable)
		if exponentLimit == "0" {
			return "1", true
		}
		return "exp(" + exponentLimit + ")", true
	}
}

func tryLimitExpComposition(exponent ast.Expr, variable string, point ast.Expr, dir string, budget int) (string, bool) {
	if exponent == nil || budget <= 0 {
		return "", false
	}
	expLimit, err := limitAtFinitePointString(limitNormalize(exponent, variable), variable, point, dir, budget-1)
	if err != nil {
		return "", false
	}
	switch expLimit {
	case limitDoesNotExist:
		return limitDoesNotExist, true
	case limitPositiveInfinity:
		return limitPositiveInfinity, true
	case limitNegativeInfinity:
		return "0", true
	default:
		expLimit = simplifyLimitOutputText(expLimit, variable)
		if expLimit == "0" {
			return "1", true
		}
		return "exp(" + expLimit + ")", true
	}
}

func simplifyLimitOutputText(text, variable string) string {
	text = strings.TrimSpace(text)
	if text == "" || text == limitPositiveInfinity || text == limitNegativeInfinity || text == limitDoesNotExist {
		return text
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	cleaned := simplifyLimitWorkingAST(parsed, variable)
	return strings.TrimSpace(formatExpr(cleaned))
}

func shouldApplyLHopital(div *ast.BinaryExpr, variable string, point ast.Expr) (bool, error) {
	if div == nil || div.Op != ast.BinaryDiv {
		return false, nil
	}
	numZero, numOK, err := evaluateExprAtPointIsZero(div.Left, variable, point)
	if err != nil {
		return false, err
	}
	denZero, denOK, err := evaluateExprAtPointIsZero(div.Right, variable, point)
	if err != nil {
		return false, err
	}
	if !numOK || !denOK {
		return false, nil
	}
	return numZero && denZero, nil
}

func evaluateExprAtPointIsZero(parsed ast.Expr, variable string, point ast.Expr) (bool, bool, error) {
	// An expression that is undefined at the point does not "vanish" there: the
	// zero value the builder reports for 0*exp(1/0) is not a limit (bead packq).
	if limitExprUndefinedAtPoint(parsed, variable, point) {
		return false, false, nil
	}
	if val, _, ok := evaluateExprAtPointRFSimplified(parsed, variable, point); ok && val != nil {
		return val.IsZero(), true, nil
	}
	if containsComplexNonHolomorphicStructure(parsed) {
		return false, false, nil
	}
	cc, _, err := evaluateComplexExprAtASTPoint(parsed, cloneExprAST(point), variable)
	if err != nil || cc == nil {
		return false, false, nil
	}
	return complexConstExprIsZero(cc), true, nil
}

func evaluateExprAtPointRF(parsed ast.Expr, variable string, point ast.Expr) (*RationalFunc, *FieldBuilder, bool) {
	evalExpr := foldKnownZeroValues(substituteSymbolAST(cloneExprAST(parsed), variable, cloneExprAST(point)))
	rf, builder, err := limitParseRational(ast.Format(evalExpr), variable)
	if err != nil || rf == nil {
		return nil, nil, false
	}
	if containsVarInRationalFunc(rf, variable) {
		return nil, nil, false
	}
	return rf, builder, true
}

func evaluateExprAtPointRFSimplified(parsed ast.Expr, variable string, point ast.Expr) (*RationalFunc, *FieldBuilder, bool) {
	evalExpr := foldKnownZeroValues(substituteSymbolAST(cloneExprAST(parsed), variable, cloneExprAST(point)))
	evalExpr = simplifyLimitWorkingAST(evalExpr, variable)
	rf, builder, err := limitParseRational(ast.Format(evalExpr), variable)
	if err != nil || rf == nil {
		return nil, nil, false
	}
	if containsVarInRationalFunc(rf, variable) {
		return nil, nil, false
	}
	return rf, builder, true
}

func limitAtFinitePointRational(parsed ast.Expr, variable string, point ast.Expr, dir string) (string, bool, error) {
	lead, ok, err := finitePointLeadingTerm(parsed, variable, point)
	if err != nil {
		return "", false, err
	}
	if !ok {
		return "", false, nil
	}
	if lead.zero {
		return "0", true, nil
	}

	dominantExp := lead.exp
	dominantCoeff := lead.coeff
	if dominantExp > 0 {
		return "0", true, nil
	}
	if dominantExp == 0 {
		out := FinalizeOutput(dominantCoeff.String(), OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       lead.builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
		return out, true, nil
	}
	if pole, ok := classifyPoleLimit(dominantCoeff, -dominantExp, dir); ok {
		return pole, true, nil
	}
	return "", false, nil
}

// finitePointLeading is the leading Laurent term of a rational expression around a finite point:
// the expression is coeff*(x - point)^exp + (higher order terms), or identically zero.
type finitePointLeading struct {
	zero    bool
	exp     int
	coeff   *RationalFunc
	builder *FieldBuilder
}

// finitePointLeadingTerm reads the leading term of parsed at x = point from its rational model in
// the shifted variable l = x - point. ok is false when the expression is not a rational function
// of x over a constant field (so the caller must use another route); err is set when the model
// exists but its valuation cannot be read.
func finitePointLeadingTerm(parsed ast.Expr, variable string, point ast.Expr) (finitePointLeading, bool, error) {
	if point != nil && containsComplexLiteralOrI(point) {
		return finitePointLeading{}, false, nil
	}
	isRational, err := limitIsRationalCandidate(parsed, variable)
	if err != nil {
		return finitePointLeading{}, false, err
	}
	if !isRational {
		return finitePointLeading{}, false, nil
	}

	combined := ast.NewAdd(parsed, point)
	shiftVar := chooseFreshAuxVar(combined, "l")
	shifted := substituteSymbolAST(parsed, variable, ast.NewAdd(ast.NewVariable(shiftVar), point))
	shifted = simplifyLimitWorkingAST(shifted, shiftVar)
	if simplified, err := limitSimplifyString(ast.Format(shifted), shiftVar); err == nil {
		if parsedShifted, parseErr := parseStandaloneExpr(simplified); parseErr == nil {
			shifted = simplifyLimitWorkingAST(parsedShifted, shiftVar)
		}
	}
	shiftedRF, shiftedBuilder, err := limitParseRational(ast.Format(shifted), shiftVar)
	if errors.Is(err, errBranchUnsafeRadical) {
		return finitePointLeading{}, false, nil
	}
	if err != nil {
		return finitePointLeading{}, false, err
	}
	if shiftedRF == nil {
		return finitePointLeading{zero: true}, true, nil
	}
	if !seriesBuilderHasConstantDerivation(shiftedBuilder) {
		return finitePointLeading{}, false, nil
	}

	numPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Num, shiftVar)
	if err != nil {
		return finitePointLeading{}, false, err
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Den, shiftVar)
	if err != nil {
		return finitePointLeading{}, false, err
	}

	numExp, numLead, numFound := minNonZeroCoeff(seriesPolyCoeffMap(numPoly))
	denExp, denLead, denFound := minNonZeroCoeff(seriesPolyCoeffMap(denPoly))
	if !denFound || denLead == nil || denLead.IsZero() {
		return finitePointLeading{}, false, fmt.Errorf("unable to determine denominator valuation for limit")
	}
	if !numFound || numLead == nil || numLead.IsZero() {
		return finitePointLeading{zero: true}, true, nil
	}
	if !limitLeadingCoefficientsTrustworthy(shiftVar, shiftedBuilder, numLead, denLead) {
		return finitePointLeading{}, false, nil
	}
	return finitePointLeading{
		exp:     numExp - denExp,
		coeff:   numLead.Div(denLead).Simplify(),
		builder: shiftedBuilder,
	}, true, nil
}

func minNonZeroCoeff(coeffs map[int]*RationalFunc, _ int) (int, *RationalFunc, bool) {
	minExp := 0
	var minCoeff *RationalFunc
	found := false
	for exp, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if !found || exp < minExp {
			minExp = exp
			minCoeff = c.Simplify()
			found = true
		}
	}
	return minExp, minCoeff, found
}

func classifyPoleLimit(coeff *RationalFunc, poleOrder int, dir string) (string, bool) {
	if poleOrder <= 0 {
		return limitDoesNotExist, true
	}
	sign := getSignOfRationalFunc(coeff)
	if sign == 0 {
		// Unknown sign (for symbolic leading coefficient parameters).
		return "", false
	}

	if dir == "" {
		if poleOrder%2 == 1 {
			return limitDoesNotExist, true
		}
		if sign < 0 {
			return limitNegativeInfinity, true
		}
		return limitPositiveInfinity, true
	}

	sideSign := sign
	if poleOrder%2 == 1 && dir == "-" {
		sideSign = -sideSign
	}
	if sideSign < 0 {
		return limitNegativeInfinity, true
	}
	return limitPositiveInfinity, true
}

func limitAtInfinityString(parsed ast.Expr, variable string, isNegInfinity bool) (string, error) {
	return limitAtInfinityStringWithTrace(parsed, variable, isNegInfinity, nil)
}

func limitAtInfinityStringWithTrace(parsed ast.Expr, variable string, isNegInfinity bool, traceCtx *limitTraceContext) (string, error) {
	parsed = limitRewriteSqrtReciprocalAtInfinity(parsed, variable, isNegInfinity)
	// Hyperbolic functions grow or decay exponentially: work on their definitions through exp
	// (limit_hyperbolic_gamma.go, Ferratica-x6un5).
	if expanded, ok := expandVariableHyperbolicCalls(parsed, variable); ok {
		parsed = limitNormalize(expanded, variable)
		traceLimitStep(traceCtx, "Exponential form", "Rewrote the hyperbolic functions through exp: sinh u = (e^u - e^-u)/2, cosh u = (e^u + e^-u)/2.", formatExpr(parsed))
	}
	if out, ok, err := limitAtInfinityRational(parsed, variable, isNegInfinity); err != nil {
		return "", err
	} else if ok {
		traceLimitStep(traceCtx, "Rational degree comparison", "Compared numerator and denominator degrees at infinity.", out)
		return out, nil
	}

	if out, ok, err := limitAtInfinityGrowthHierarchy(parsed, variable, isNegInfinity); err != nil {
		return "", err
	} else if ok {
		traceLimitStep(traceCtx, "Growth hierarchy", "Compared rational, logarithmic, and exponential growth rates.", out)
		return out, nil
	}

	if out, ok := limitInfinityExpPolynomial(parsed, variable, isNegInfinity); ok {
		traceLimitStep(traceCtx, "Exponential dominance", "Wrote the expression as a rational function of the variable and E = exp(x/D); the highest powers of E in numerator and denominator decide, because E outgrows every power of the variable.", out)
		return out, nil
	}

	if out, ok := limitAtInfinityOfAbs(parsed, variable, isNegInfinity, traceCtx); ok {
		return out, nil
	}
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	tVar := chooseFreshAuxVar(parsed, "t")
	reciprocal := ast.NewDiv(one, ast.NewVariable(tVar))
	var replacement ast.Expr = reciprocal
	if isNegInfinity {
		replacement = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: reciprocal}
	}
	transformed := substituteSymbolAST(parsed, variable, replacement)
	transformed = simplifyLimitWorkingAST(transformed, tVar)
	traceLimitStep(traceCtx, "Infinity-to-zero transform", "Substituted x = 1/t (or -1/t) and reduced the problem to a finite limit at t = 0.", formatExpr(transformed))
	out, err := limitWithExpansion(traceCtx, func(ctx *limitTraceContext) (string, error) {
		return limitAtFinitePointStringWithTrace(transformed, tVar, ast.NewNumberLiteral(big.NewRat(0, 1)), "+", 8, ctx)
	}, func() (string, limitStepText, error) {
		out, err := limitByExpansion(parsed, nil, variable, "", isNegInfinity)
		if err == nil || errors.Is(err, errLimitNotReal) {
			return out, limitExpansionStep, err
		}
		if out, gruntzErr := limitByGruntz(parsed, variable, isNegInfinity); gruntzErr == nil { // limit_gruntz.go
			return out, limitGruntzStep, nil
		}
		return "", limitExpansionStep, err
	})
	if err == nil {
		traceLimitStep(traceCtx, "Transformed limit", "Resolved the reciprocal finite-point problem.", out)
	}
	return out, err
}

func describeLimitPoint(kind limitPointKind, point ast.Expr) string {
	switch kind {
	case limitPointPosInf:
		return limitPositiveInfinity
	case limitPointNegInf:
		return limitNegativeInfinity
	default:
		if point == nil {
			return "0"
		}
		return ast.Format(point)
	}
}

func traceLimitStep(traceCtx *limitTraceContext, title, description, formula string) {
	if traceCtx == nil || traceCtx.tracer == nil {
		return
	}
	traceCtx.tracer.AddStep(title, description, formula)
}

// limitAtInfinityGrowthHierarchy implements a small set of dominance rules for
// non-rational expressions at infinity (exp/log vs polynomial growth).
//
// This is intentionally conservative: it only returns a result when it can
// decide without heuristic numeric sampling.
func limitAtInfinityGrowthHierarchy(parsed ast.Expr, variable string, isNegInfinity bool) (string, bool, error) {
	if parsed == nil {
		return "", false, nil
	}

	// Handle simple exp/log dominance in quotients and products.
	switch e := parsed.(type) {
	case *ast.BinaryExpr:
		if e == nil {
			return "", false, nil
		}
		switch e.Op {
		case ast.BinarySub, ast.BinaryAdd:
			if out, ok := limitInfinityDifferenceOfSquareRoots(e, variable, isNegInfinity); ok {
				return out, true, nil
			}
			return "", false, nil
		case ast.BinaryDiv, ast.BinaryMul, ast.BinaryPow:
			// Orders of growth: exp(u) > powers of s > powers of log s, with
			// bounded sin/cos factors (see limitInfinityDominance).
			out, ok := limitInfinityDominance(e, variable, isNegInfinity)
			return out, ok, nil
		}
	case *ast.UnaryExpr:
		if e != nil && e.Op == ast.UnaryMinus {
			out, ok := limitInfinityDominance(e, variable, isNegInfinity)
			return out, ok, nil
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return "", false, nil
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		switch name {
		case "exp":
			expLim, err := limitAtInfinityString(limitNormalize(e.Args[0], variable), variable, isNegInfinity)
			if err != nil {
				return "", false, nil
			}
			switch expLim {
			case limitPositiveInfinity:
				return limitPositiveInfinity, true, nil
			case limitNegativeInfinity:
				return "0", true, nil
			case limitDoesNotExist:
				return limitDoesNotExist, true, nil
			case "0":
				return "1", true, nil
			default:
				return "exp(" + expLim + ")", true, nil
			}
		case "atan", "arctan":
			// arctan u = +-pi/2 - 1/u + ... for real |u| >= 1 (NIST Handbook 4.24.4; the sign is
			// that of u, by 4.23.12), so arctan(u) -> +-pi/2 as u -> +-infinity. A non-real
			// argument is left to the other rules.
			if !isProvablyRealValuedExpr(e.Args[0]) {
				return "", false, nil
			}
			argLim, err := limitAtInfinityString(limitNormalize(e.Args[0], variable), variable, isNegInfinity)
			if err != nil {
				return "", false, nil
			}
			switch argLim {
			case limitPositiveInfinity:
				return "pi/2", true, nil
			case limitNegativeInfinity:
				return "-pi/2", true, nil
			}
			return "", false, nil
		case "log":
			argLim, err := limitAtInfinityString(limitNormalize(e.Args[0], variable), variable, isNegInfinity)
			if err != nil {
				return "", false, nil
			}
			switch argLim {
			case limitPositiveInfinity:
				return limitPositiveInfinity, true, nil
			case "0":
				// log(u) -> -infinity needs u -> 0 from ABOVE; for u -> 0 from
				// below the principal log is complex and no real limit is read off.
				if u, ok := limitInfinityPowerLaw(limitNormalize(e.Args[0], variable), variable, isNegInfinity); ok && u.sign > 0 {
					return limitNegativeInfinity, true, nil
				}
				return "", false, nil
			case limitNegativeInfinity, limitDoesNotExist:
				return limitDoesNotExist, true, nil
			default:
				// The principal log is continuous at argLim except on the cut (-inf, 0), where its
				// value depends on the side the argument approaches from: log(-1+i/x) at -infinity is
				// -i*pi, not log(-1) = i*pi. Such an argument goes to the x = 1/t path, where the
				// finite-point cut resolution reads the side (Ferratica-skroc).
				if !isProvablyRealValuedExpr(e.Args[0]) && !limitCutConstantProvablyOffNegativeAxis(argLim) {
					return "", false, nil
				}
				return "log(" + argLim + ")", true, nil
			}
		}
	}

	return "", false, nil
}

func limitAtInfinityRational(parsed ast.Expr, variable string, isNegInfinity bool) (string, bool, error) {
	isRational, err := limitIsRationalCandidate(parsed, variable)
	if err != nil {
		return "", false, err
	}
	if !isRational {
		return "", false, nil
	}

	rf, builder, err := limitParseRational(ast.Format(parsed), variable)
	if errors.Is(err, errBranchUnsafeRadical) {
		return "", false, nil
	}
	if err != nil || rf == nil {
		return "", false, err
	}
	if !seriesBuilderHasConstantDerivation(builder) {
		return "", false, nil
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	if err != nil {
		return "", false, err
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if err != nil {
		return "", false, err
	}

	// The degrees are right only when neither leading coefficient is 0 (limit_hidden_zero.go).
	if limitCoefficientSeemsZero(numPoly.LeadingCoeff(), variable, builder) || limitCoefficientSeemsZero(denPoly.LeadingCoeff(), variable, builder) {
		return "", false, nil
	}

	degNum := numPoly.Degree()
	degDen := denPoly.Degree()
	if degNum < degDen {
		return "0", true, nil
	}

	lcRatio := numPoly.LeadingCoeff().Div(denPoly.LeadingCoeff()).Simplify()
	if degNum == degDen {
		out := FinalizeOutput(lcRatio.String(), OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
		return out, true, nil
	}

	sign := getSignOfRationalFunc(lcRatio)
	if sign == 0 {
		return "", false, nil
	}
	if isNegInfinity && (degNum-degDen)%2 == 1 {
		sign = -sign
	}
	if sign < 0 {
		return limitNegativeInfinity, true, nil
	}
	return limitPositiveInfinity, true, nil
}
