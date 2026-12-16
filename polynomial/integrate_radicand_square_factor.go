package polynomial

// A square root whose radicand is a rational function of x with a square factor, or a quotient
// (RUBI 1.3.2, batch 09):
//
//	sqrt(x^2/(-1+x^2))/(1+x^2),  sqrt(a*x^23)/sqrt(1+x^5),  1/(1+2*x/(1+x^2))^(3/2),
//	sqrt(1+x^2)/sqrt(1-x^4)  (merged by the pipeline's normalization into (1+x^2)/sqrt((1+x^2)*(1-x^4))).
//
// The exact core models such a radical as y^2 = N/D and declines (the model is not integral, memory:
// rational-radicand-models-are-not-integral), although the integral is elementary once the radicand
// is squarefree. With M = N*D and its squarefree factorization M = c * prod M_i^i (polynomial/squarefree.go,
// Yun's algorithm, Bronstein Symbolic Integration I §1.7),
//
//	sqrt(N/D) = sqrt(M)/D,   sqrt(M) = prod_i M_i^floor(i/2) * sqrt(c * prod_{i odd} M_i)        (*)
//
// hold on the clearcut region of Corless-Jeffrey 1996 (Thm 1 and Thm 5, p.30-31), and off it differ by a
// LOCALLY CONSTANT unit: the two sides have the same logarithmic derivative wherever both are analytic.
// So the integrand rewritten by (*) has an antiderivative that is an antiderivative of the original one
// region by region, and the sign is restored by the branch transport of radical_branch_transport.go
// (transportAnswerRadicalsToIntegrand: every square root of the answer that is not a radical of the
// integrand is written through the integrand's own radical, with the sign chosen by samples, exactly
// when the square class allows it: here sqrt(c*prod M_i) = (D / prod M_i^floor(i/2)) * sqrt(N/D)).
// The result is accepted ONLY by the branch-aware complex-AD check against the ORIGINAL integrand
// (or the both-sign rendered sweep for a root sum); a decline is "not handled", never a verdict.
//
// R^(k/2) with k odd is R^((k-1)/2) * sqrt(R), the integer power exact. A radicand that is already a
// squarefree polynomial is left alone: the core is right about it, and this route never runs then.
//
// Several square roots of one product chain whose radicands share a factor are first merged into one
// (radical_chain_shared_factor.go, Ferratica-7wzzl): sqrt(a*x+b*x^3+c*x^5)/x^(3/2) becomes
// sqrt(x*(a*x+b*x^3+c*x^5))/x^2, whose radicand has the square factor x^2, and the rewrite above gives
// sqrt(a+b*x^2+c*x^4)/x. The merge changes the integrand by a locally constant unit too, so the transport
// and the certificate below are unchanged.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// rsfRewrite is one radical's replacement.
type rsfRewrite struct {
	key         string // the radical node as written
	replacement ast.Expr
}

// radicandSquareFactorRewrites finds the square roots of e (sqrt(R), R^(k/2)) whose radicand is a
// non-squarefree or non-polynomial rational function of x, and their replacements by (*).
func radicandSquareFactorRewrites(e ast.Expr, variable string, params []string) []rsfRewrite {
	var out []rsfRewrite
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil {
			return
		}
		if arg, ok := nerRadicand(n); ok && containsVariable(arg, variable) && !nerIrrationalIn(arg, variable) && !lpbpHasTranscendental(arg, variable) {
			key := strings.TrimSpace(formatExpr(n))
			if !seen[key] {
				seen[key] = true
				if repl, okR := radicandSquareFactorReplacement(n, arg, variable, params); okR {
					out = append(out, rsfRewrite{key: key, replacement: repl})
				}
			}
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(e)
	return out
}

// radicandSquareFactorReplacement is (*) for one radical node with radicand R; ok=false when R is
// already a squarefree polynomial (nothing to do) or when it cannot be read.
func radicandSquareFactorReplacement(node, R ast.Expr, variable string, params []string) (ast.Expr, bool) {
	b := NewFieldBuilderWithParams(variable, params)
	rf, err := b.Build(R)
	if err != nil || rf == nil || rf.IsZero() || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	rf = rf.Simplify()
	num, err := polyMVToPolyOverFieldInVar(rf.Num, variable)
	if err != nil || num == nil {
		return nil, false
	}
	den, err := polyMVToPolyOverFieldInVar(rf.Den, variable)
	if err != nil || den == nil || den.IsZero() {
		return nil, false
	}
	denConstant := den.Degree() < 1
	m := num.Mul(den)
	factors, err := Squarefree(m)
	if err != nil || len(factors) < 2 {
		return nil, false
	}
	// factors[0] is the content, factors[i] the squarefree factor of multiplicity i.
	squareFree := true
	for i := 2; i < len(factors); i++ {
		if factors[i] != nil && factors[i].Degree() >= 1 {
			squareFree = false
		}
	}
	if squareFree && denConstant && factors[0].Degree() < 1 && isOneRationalPoly(factors[0]) {
		return nil, false // a squarefree polynomial radicand with content 1: the core's
	}
	if squareFree && denConstant && isOneRationalPoly(factors[0]) {
		return nil, false
	}
	parse := func(text string) (ast.Expr, bool) {
		x, perr := parseStandaloneExpr(text)
		return x, perr == nil && x != nil
	}
	// outside = sqrt(c) * prod M_i^floor(i/2) / D,  inside = prod_{i odd} M_i: the x-free content c leaves the
	// radical too (sqrt(a*x) = sqrt(a)*sqrt(x) up to the unit), so that a parameter does not sit in a radicand the
	// binomial routes read (sqrt(a*x)/sqrt(1+x^3), RUBI 1.3.2).
	outsideText := "1"
	insideText := "1"
	if c := strings.TrimSpace(factors[0].String()); c != "" && c != "1" {
		if cExpr, okC := parse(c); okC && !containsVariable(cExpr, variable) {
			if r, isRat := evalNumericRationalConstant(cExpr); isRat && r.Sign() > 0 {
				outsideText = "sqrt(" + c + ")"
			} else if isRat {
				insideText = c // a negative rational content stays inside: sqrt(-1) would be a new constant
			} else {
				outsideText = "sqrt(" + c + ")"
			}
		} else {
			insideText = c
		}
	}
	for i := 1; i < len(factors); i++ {
		f := factors[i]
		if f == nil || f.Degree() < 1 {
			continue
		}
		text := "(" + strings.TrimSpace(f.String()) + ")"
		if i/2 > 0 {
			outsideText += "*" + text + "^" + fmt.Sprint(i/2)
		}
		if i%2 == 1 {
			insideText = "(" + insideText + ")*" + text
		}
	}
	if !denConstant {
		outsideText = "(" + outsideText + ")/(" + strings.TrimSpace(den.String()) + ")"
	} else {
		// A constant denominator is a constant factor of M = N*D: sqrt(N/D) = sqrt(N*D)/D exactly as above.
		outsideText = "(" + outsideText + ")/(" + strings.TrimSpace(den.String()) + ")"
	}
	outside, ok1 := parse(outsideText)
	inside, ok2 := parse(insideText)
	if !ok1 || !ok2 {
		return nil, false
	}
	radical := ast.Expr(ast.NewCall("sqrt", inside))
	if !containsVariable(inside, variable) {
		// sqrt of a constant: keep it a radical of the constant (the pipeline reads it as an algebraic constant).
		radical = ast.NewCall("sqrt", inside)
	}
	repl := ast.NewMul(outside, radical)
	// R^(k/2) = R^((k-1)/2) * sqrt(R) for the power spelling.
	if base, isPow := nerIsHalfIntegerPower(node); isPow {
		r, _ := evalNumericRationalConstant(node.(*ast.BinaryExpr).Right)
		if r == nil {
			return nil, false
		}
		k := new(big.Rat).Mul(r, big.NewRat(2, 1)) // odd integer
		half := new(big.Rat).Sub(k, big.NewRat(1, 1))
		half.Quo(half, big.NewRat(2, 1)) // (k-1)/2, an integer, possibly negative
		if half.Sign() != 0 {
			repl = ast.NewMul(ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(half)), repl)
		}
	}
	return repl, true
}

// isOneRationalPoly reports a constant polynomial equal to 1.
func isOneRationalPoly(p *PolyOverField) bool {
	return p != nil && p.Degree() < 1 && p.IsOne()
}

// radicandSquareFactorFallbackOutcome is the first route of integrateExprPipeline's post-failure chain, for the
// outermost request only. Pre-core it pre-empted the routes that read the radical as written (the Laurent tail,
// the affine residue family, the conic log display), and inside a nested request it re-matched its own rewrite of
// cosh(x)*(...)/sqrt(sinh(2*x)) after the normalizer merged the radical back, recursing until the goroutine stack
// overflowed (TestReplHyperbolicMixedRadicals).
func radicandSquareFactorFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork {
		return nil, false
	}
	// The outermost request only: the image of another route (the exponential carrier's R(u, sqrt(quadratic in u)),
	// an Euler or pullback image) keeps the routes it had, so that nothing those routes answered changes, and the
	// rewrite can never feed itself. The Euler route applies radicandSquareFactorRewrites to its own image directly.
	if routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	normalized := normalizeIntegrationServiceAST(parsed, variable)
	params := extractSymbolicParams(normalized, variable)
	// Square roots whose radicands share a factor are merged first, so that the shared factor becomes a square
	// factor of one radicand (radical_chain_shared_factor.go, Ferratica-7wzzl): sqrt(x*q)/x^(3/2) ->
	// sqrt(x*(x*q))/x^2, then x*sqrt(q)/x^2 below. Never over a PROVED non-elementary verdict: the inner request
	// can answer the merged image in special functions (AppellF1 for sqrt(x*q)/x^(5/2), whose descended field has
	// the hyperelliptic infinity certificate), which is not a disproof of that verdict, as in the other
	// post-failure routes (outcomeCarriesNonElementaryCertificate).
	merged := normalized
	if !outcomeCarriesNonElementaryCertificate(failed) {
		merged = rewriteRadicalChainSharedFactor(normalized, variable)
	}
	rewrites := radicandSquareFactorRewrites(merged, variable, params)
	if len(rewrites) == 0 {
		return nil, false
	}
	rewritten := merged
	for _, rw := range rewrites {
		rewritten = ddReplace(rewritten, rw.key, rw.replacement)
	}
	rewrittenText := strings.TrimSpace(formatExpr(rewriteNeutralElements(rewritten)))
	if rewrittenText == "" || rewrittenText == strings.TrimSpace(formatExpr(normalized)) {
		return nil, false
	}
	lpbpDebugf("radicand-square-factor: %q -> %q", expr, rewrittenText)
	innerOpts := &IntegrateOptions{
		Params:          append([]string(nil), opts.Params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          opts.Verify,
		DisplayMode:     opts.DisplayMode,
		TimeLimit:       opts.TimeLimit,
	}
	// A stage of the request, not a fresh one: the parent's absolute deadline and work budget (inheritRequestLimits).
	if adjust := inheritRequestLimits(opts); adjust != nil {
		adjust(innerOpts)
	}
	sub, err := IntegrateExpr(rewrittenText, variable, innerOpts)
	if err != nil || sub == nil || outcomeHasNoAntiderivative(sub) {
		lpbpDebugf("radicand-square-factor: the rewritten integrand has no antiderivative (%v)", err)
		return nil, false
	}
	image := strings.TrimSpace(sub.Formatted)
	certify := func(candidate string) (*VerificationResult, bool) {
		ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if ver.Certifies() {
			return ver, true
		}
		if answerHasRootSum(candidate) && verifyRenderedAnswerNumeric(expr, candidate, variable) == renderedMatch {
			return newVerified("both-sign complex numeric Match of the rendered root-sum answer against the original integrand (verifyRenderedAnswerNumeric)"), true
		}
		lpbpDebugf("radicand-square-factor: candidate not certified on %q: %s (%s)", expr, candidate, ver.Details)
		return nil, false
	}
	// First, the answer's square roots written through the integrand's own radicals (sign by samples).
	answer := image
	if transported, _, ok := transportAnswerRadicalsToIntegrandDetailed(image, expr, variable); ok && strings.TrimSpace(transported) != "" {
		answer = strings.TrimSpace(transported)
	}
	// Exact display identities only, before the certificate (tidyExactDisplayText: the transport's
	// N/((2*sqrt(x)*sqrt(Q))/sqrt(R)) prints as (N*sqrt(R))/(2*sqrt(x)*sqrt(Q)); Ferratica-urqrw).
	answer = tidyExactDisplayText(normalizeRedundantSymbolParens(answer))
	ver, okV := certify(answer)
	if !okV {
		// The unit between the integrand and its rewrite is locally constant (every rewrite above changed a radical
		// by such a unit), so u = f/f~ times the antiderivative of f~ is an antiderivative of f wherever u is
		// constant, which is everywhere off the cuts; it is -1 where the principal sqrt((1+x^2)^2) is not
		// -(1+x^2), and the plain -arcsin(x) for sqrt(1+x^2)/sqrt(1-x^4) failed the certificate by exactly that
		// sign. RUBI prints the same factor (sqrt(-x^2/(1-x^2))*sqrt(-1+x^2)/x for sqrt(x^2/(-1+x^2))/(1+x^2)).
		answer = normalizeRedundantSymbolParens("((" + expr + ")/(" + rewrittenText + "))*(" + image + ")")
		if ver, okV = certify(answer); !okV {
			return nil, false
		}
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	var structured *StructuredTracer
	if opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	reason := "Square factors and the denominator taken out of the radicand by its squarefree factorization (Yun; Bronstein, Symbolic Integration I §1.7), " +
		"sqrt(N/D) = prod M_i^floor(i/2)/D * sqrt(c*prod_{i odd} M_i) up to a locally constant unit (Corless-Jeffrey 1996, Thm 1 and 5); " +
		"the rewritten integrand was integrated by the pipeline, the answer's radicals written through the integrand's own, " +
		"and the result certified by branch-aware complex AD against the original integrand. Rewritten integrand: " + rewrittenText
	tracePushBoth(structured, user, "Radicand Square Factors")
	traceAddStepBoth(structured, user, "Rewrite", "Radicand made squarefree and polynomial:", rewrittenText)
	traceAddStepBoth(structured, user, "Candidate", "Certified against the original integrand.", answer)
	appendServiceVerificationTrace(structured, ver)
	if user != nil {
		appendServiceVerificationTrace(user, ver)
	}
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-precore-theorem",
			Method:       "radicand-square-factor",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result, true
}
