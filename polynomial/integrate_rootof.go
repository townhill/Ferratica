package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// integrate_rootof.go: the integration route of an integrand with a RootOf generator
// (Ferratica-mjcof, rootof_generator.go).
//
// The integrand lives in the algebraic function field Q(x)[y]/(P), and Trager's algorithm (the
// algebraic package, reached through the exact core's algebraic dispatch) integrates there. The
// route also handles exact differential pullbacks (rootof_pullback.go).
// The string cascade’s pattern and substitution routes
// are keyed on radicals and transcendental shapes, they would read the bound symbol of RootOf as a
// free parameter, and the numeric verifiers cannot evaluate RootOf. So an answer ships only when the
// PRINTED text, read back, differentiates exactly to the integrand in Q(x)[y]/(P)
// (verifyRootOfAnswerExactly); every other result is a decline (Undecided), unless the core proved
// the integral non-elementary.

// astHasRootOfCall reports whether e contains a RootOf call.
func astHasRootOfCall(e ast.Expr) bool {
	found := false
	walkRootOfAST(e, func(c *ast.CallExpr) { found = true })
	return found
}

// walkRootOfAST calls visit on every RootOf call of e.
func walkRootOfAST(e ast.Expr, visit func(*ast.CallExpr)) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		walkRootOfAST(n.Expr, visit)
	case *ast.BinaryExpr:
		walkRootOfAST(n.Left, visit)
		walkRootOfAST(n.Right, visit)
	case *ast.CallExpr:
		if isRootOfCall(n) {
			visit(n)
		}
		for _, arg := range n.Args {
			walkRootOfAST(arg, visit)
		}
	}
}

// checkRootOfBoundSymbols rejects an integrand in which the bound symbol of a RootOf also occurs
// free (outside its RootOf), or is a declared parameter: the answer would print one name for two
// different things.
func checkRootOfBoundSymbols(parsed ast.Expr, variable string, params []string) error {
	bound := make(map[string]bool)
	walkRootOfAST(parsed, func(c *ast.CallExpr) {
		if name, ok := rootOfBoundSymbol(c); ok {
			bound[name] = true
		}
	})
	free := make(map[string]bool)
	extractSymbolsRecursive(parsed, variable, free)
	for _, p := range params {
		free[p] = true
	}
	for name := range bound {
		if free[name] {
			return rootOfErrorf("the bound symbol %s of RootOf also occurs outside it (or is a declared parameter); rename the bound symbol", name)
		}
	}
	return nil
}

// integrateRootOfRequest answers an integrand that contains a RootOf call (handled = true), and
// declines every other integrand (handled = false).
func integrateRootOfRequest(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !astHasRootOfCall(parsed) {
		return nil, nil, false
	}
	if err := checkRootOfBoundSymbols(parsed, variable, opts.Params); err != nil {
		return nil, fmt.Errorf("conversion error: %w", err), true
	}
	if opts.DisplayMode == "" {
		opts.DisplayMode = AlgebraicLogDisplayExplicit
	}
	// The cooperative time limit, resolved once as integrateExprBeforeTransport does.
	opts.resolveIntegrationDeadline()
	if opts.integrationDeadlineExpired() {
		return nil, errIntegrationTimeLimit, true
	}
	var userTracer Tracer = NoOpTracer{}
	if len(tracers) > 0 && tracers[0] != nil {
		userTracer = tracers[0]
	}
	structured := NewStructuredTracer(variable)
	if answer, ver := rootOfPullback(parsed, variable, opts); ver != nil {
		const method = "RootOf differential pullback"
		structured.AddStep(method, ver.Details, answer)
		replayStructuredTraceToUserTracer(structured, userTracer, expr, variable, answer)
		trace := structuredTraceEntries(structured)
		return &IntegrationOutcome{Expr: expr, Variable: variable, Formatted: answer, Trace: trace,
			Status: IntegrationStatusSuccess, Semantics: IntegrationSemanticProvedElementary,
			Certificate: &IntegrationCertificate{Engine: "exact-core", Method: method, Verified: ver.Certifies(), Verification: ver, TraceEntries: len(trace)}}, nil, true
	}
	core, err := integrateExprExactCore(expr, variable, opts, structured)
	if err != nil {
		return nil, err, true
	}
	outcome := &IntegrationOutcome{
		Expr:        expr,
		Variable:    variable,
		ExactResult: core.Result,
		Derivation:  core.Derivation,
		Assumptions: core.Assumptions,
		Extensions:  core.Extensions,
		Certificate: &IntegrationCertificate{Engine: "exact-core", Method: core.Method},
	}
	traceRootOfGenerators(structured, parsed, variable)
	result := core.Result
	if result != nil && result.IsElementary {
		formatted := formatExactCoreForService(core, variable, opts)
		ver := verifyRootOfAnswerExactly(parsed, formatted, variable, opts.Params)
		coreAnswer := ""
		if !ver.Certifies() {
			// The core integrated the normalized integrand, whose square roots of numbers may have been
			// merged sign-blind; write them in the integrand's own (rootof_numeric_root_transport.go).
			for _, candidate := range rootOfAnswerNumericRootCandidates(formatted, parsed) {
				if opts.integrationDeadlineExpired() {
					break
				}
				if cver := verifyRootOfAnswerExactly(parsed, candidate, variable, opts.Params); cver.Certifies() {
					coreAnswer, formatted, ver = formatted, candidate, cver
					break
				}
			}
		}
		structured.PushSection("RootOf Answer Certificate")
		if coreAnswer != "" {
			structured.AddStep("Numeric square roots", "The exact core's answer, computed for the normalized integrand whose square roots of numbers "+
				"were merged, is written in the integrand's own square roots (rootof_numeric_root_transport.go).", coreAnswer)
		}
		structured.AddStep("Answer", "The printed answer, read back with the same RootOf generator.", formatted)
		appendServiceVerificationTrace(structured, ver)
		structured.PopSection()
		outcome.Certificate.Verification = ver
		outcome.Certificate.Verified = ver.Certifies()
		if ver.Certifies() {
			outcome.Formatted = formatted
			outcome.Status = IntegrationStatusSuccess
			outcome.Semantics = IntegrationSemanticProvedElementary
		} else {
			// No other check can read RootOf: an uncertified answer is not shipped.
			outcome.Formatted = UndecidedIntegralText
			outcome.Status = IntegrationStatusUnsupported
			outcome.Semantics = IntegrationSemanticUnsupported
			outcome.Certificate.Reason = "declined: the exact core's answer " + formatted +
				" was not certified by exact differentiation in the algebraic function field: " + strings.TrimSpace(ver.Details)
		}
	} else {
		// No antiderivative: classified exactly as the pipeline classifies the exact core's result, so
		// only the algebraic core's certified verdicts (NonElementaryReason) read as proofs.
		outcome.Formatted = nonElementaryIntegralSentinel
		if result != nil {
			outcome.Certificate.Reason = strings.TrimSpace(result.NonElementaryReason)
			if result.NonElementaryPart != nil {
				outcome.Residuals = append(outcome.Residuals, IntegrationResidual{
					Expr:     result.NonElementaryPart.String(),
					Variable: variable,
					Reason:   "non-elementary residual from exact core",
				})
			}
		}
		outcome.Status = classifyIntegrationOutcome(outcome)
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
	}
	outcome.Trace = structuredTraceEntries(structured)
	outcome.Certificate.TraceEntries = len(outcome.Trace)
	shown := outcome.Formatted
	if outcome.Status != IntegrationStatusSuccess {
		shown = ""
	}
	replayStructuredTraceToUserTracer(structured, userTracer, expr, variable, shown)
	return outcome, nil, true
}

// traceRootOfGenerators records each RootOf generator of the integrand: its minimal polynomial over
// Q(x), the branch it denotes, and the choices made while validating it (the factor a selector picked
// from a reducible polynomial, a content removed).
func traceRootOfGenerators(structured *StructuredTracer, parsed ast.Expr, variable string) {
	seen := make(map[string]bool)
	var gens []*rootOfGenerator
	walkRootOfAST(parsed, func(c *ast.CallExpr) {
		gen, err := parseRootOfGenerator(c, variable)
		if err != nil || seen[gen.cacheKey()] {
			return
		}
		seen[gen.cacheKey()] = true
		gens = append(gens, gen)
	})
	if len(gens) == 0 {
		return
	}
	structured.PushSection("RootOf Generator")
	for _, gen := range gens {
		y := gen.bound
		branch := "a fixed regular branch of the curve; no branch is chosen, and the answer holds on every one"
		if gen.selector != nil {
			branch = fmt.Sprintf("the branch through the unique real root of P(%s, %s) in (%s, %s), a simple root with lc_%s(P)(%s) != 0 (checked exactly by Sturm sequences)",
				gen.selector.x0.RatString(), y, gen.selector.a.RatString(), gen.selector.b.RatString(), y, gen.selector.x0.RatString())
		}
		structured.AddStep("Generator", "The algebraic function named by the call.", gen.display())
		structured.AddStep("Branch", branch, "")
		for _, note := range gen.notes {
			structured.AddStep("Choice", note, "")
		}
		if gen.isRational() {
			structured.AddStep("Minimal polynomial", "The defining polynomial has degree 1 in "+y+", so the generator is the rational function "+
				gen.rationalValue().String()+" and is substituted.", gen.minimal.format(variable, y))
			continue
		}
		structured.AddStep("Minimal polynomial", "Irreducible over Q("+variable+") (proved exactly); D"+y+" = -P_"+variable+"/P_"+y+".",
			gen.minimal.format(variable, y))
	}
	structured.PopSection()
}

// verifyRootOfAnswerExactly differentiates the printed answer in the field of its RootOf generator
// and compares it with the integrand there: both are read with ONE field builder, so the RootOf text
// of the answer and of the integrand name the same generator y of Q(x)[y]/(P), with Dy = -P_x/P_y.
// Both sides are reduced modulo the minimal polynomial before the zero test (Trager Ch.1: the
// quotient field K(x)[y]/(P)). Only a certified zero verifies; anything else is inconclusive, never a
// refutation (a field build or reduction that fails proves nothing about the answer).
//
// The builder is BRANCH-SAFE (SetBranchSafeRadicals). The default builder identifies square roots of
// numbers up to sign: with sqrt(6) and sqrt(-2) adjoined it reads sqrt(-3) as sqrt(6)/sqrt(-2), which
// is -sqrt(-3) on principal branches (Corless-Jeffrey 1996, Theorem 5, p.31). The answer
// (2/3)*x*sqrt(6)*RootOf(y^2-x,y) for sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y), the wrong sign, was then
// certified (Ferratica-10zte, Codex review of PR #444). In branch-safe mode such an
// identification fails the build, which is a decline.
func verifyRootOfAnswerExactly(integrand ast.Expr, answer, variable string, params []string) *VerificationResult {
	answerAST, errs := parser.Parse(answer)
	if len(errs) > 0 || answerAST == nil {
		return newInconclusive(fmt.Errorf("the answer does not parse"), "RootOf answer could not be read back")
	}
	builder := NewFieldBuilderWithParams(variable, params)
	builder.SetBranchSafeRadicals(true)
	answerRF, err := builder.Build(answerAST)
	if err != nil {
		return newInconclusive(err, "RootOf answer could not be built in the field of its generator")
	}
	integrandRF, err := builder.Build(cloneExprAST(integrand))
	if err != nil {
		return newInconclusive(err, "RootOf integrand could not be built in the field of the answer")
	}
	if err := builder.rootOfAlgebraicIsolationError(); err != nil {
		return newInconclusive(err, "RootOf answer mixes its generator with another algebraic generator")
	}
	builder.Field.SyncDerivationFromExtensions()
	deriv := builder.Field.DerivOp.DerivRationalFunc(answerRF)
	if deriv == nil {
		return newInconclusive(fmt.Errorf("differentiation failed"), "RootOf answer could not be differentiated")
	}
	if r, err := ReduceRationalFuncModuloField(deriv, builder.Field); err == nil && r != nil {
		deriv = r
	} else if err != nil {
		return newInconclusive(err, "D(answer) could not be reduced modulo the minimal polynomial")
	}
	if r, err := ReduceRationalFuncModuloField(integrandRF, builder.Field); err == nil && r != nil {
		integrandRF = r
	} else if err != nil {
		return newInconclusive(err, "the integrand could not be reduced modulo the minimal polynomial")
	}
	cert := CertifyZeroInField(deriv.Sub(integrandRF), builder.Field)
	if cert.Status == ZeroInFieldZero {
		field := "Q(" + variable + ")[y]/(P)"
		if constants := builder.rootOfCompanionConstantVars(); len(constants) > 0 {
			// rootOfAlgebraicIsolationError admitted them only with P absolutely irreducible.
			field = "L(" + variable + ")[y]/(P), L the number field of the answer's algebraic constants (" + strings.Join(constants, ", ") +
				"), a field because P is absolutely irreducible (Trager Ch.3 Thm 3.4, p.259),"
		}
		return newVerified("verified exactly: the printed answer, read back with the same RootOf generator y, differentiates to the integrand in " +
			field + " with Dy = -P_x/P_y (exact differentiation in the algebraic function field)")
	}
	return newInconclusive(fmt.Errorf("D(answer) - integrand is not certified zero: %s", cert.Reason),
		"RootOf answer not certified by exact differentiation")
}
