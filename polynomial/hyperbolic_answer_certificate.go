package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// The certificate of the core's answer to a hyperbolic integrand (Ferratica-ouwe9).
//
// On main the core stopped with an error on many of these integrands, and a fallback answered with a
// certificate: complex AD of the printed answer, with every parameter at both signs and complex sample
// points (verifyRenderedAnswerNumeric). The core now answers them itself, and its own check leaves two
// kinds of correct answer without a certificate:
//
//   - a sum over the roots of a residue polynomial, sinh(x)^2/(a + b*sinh(2*x)), whose symbolic
//     re-verification is skipped (rootSumDisplayFormSkipReason);
//   - a function of a hyperbolic call, tan(cosh(x)) + tan(exp(x)), where the symbolic check does not
//     finish and finite differences on the real axis only agree (VerdictNumericallyConsistent).
//
// Both get the check the fallback's answers had, unless the integrand or the answer has a radical of
// the variable in it: numerics do not certify algebraic functions. Review 4 found the first case
// without that test: sqrt(x+a)/(x^2+b) + cosh(x) was labelled certified for its root sum, while
// sqrt(x+a)/(x^2+b) alone is pending review.
//
// Before either, every uncertified answer to a hyperbolic integrand, with or without radicals, is differentiated as
// printed and compared exactly (printedAnswerIsExactAntiderivative).
//
// The other integrands with a skipped root-sum answer are Ferratica-t0vw.

// certifyHyperbolicAnswer returns outcome with a verified record when the printed answer passes the exact
// check, or is one of the two answers above and passes the rendered one. In every other case, a check that
// declines or fails included, outcome is returned as it is: refuting the final answer is
// vetoRefutedFinalOutcome's part.
// Only the request itself is labelled here. A nested request keeps its label, by which routes choose
// between candidates.
func certifyHyperbolicAnswer(expr, variable string, opts *IntegrateOptions, outcome *IntegrationOutcome) *IntegrationOutcome {
	if (opts != nil && opts.nestedWork) || routeFramesOnStack(integrateExprPipelineFuncName) != 0 {
		return outcome
	}
	var record *VerificationResult
	switch {
	case hyperbolicAnswerIsUncertified(expr, variable, outcome) && printedAnswerIsExactAntiderivative(expr, outcome.Formatted, variable):
		record = newVerified("exact differentiation of the printed answer, with function calls as indeterminates and each root on its written branch")
	case hyperbolicAnswerAwaitsRenderedCheck(expr, variable, outcome) && verifyRenderedAnswerNumeric(expr, outcome.Formatted, variable) == renderedMatch:
		record = newVerified("branch-aware complex AD against the original integrand")
	default:
		return outcome
	}
	certificate := *outcome.Certificate
	certificate.Verified = record.Certifies()
	certificate.Verification = record
	certificate.Reason = ""
	certified := *outcome
	certified.Certificate = &certificate
	certified.Status = classifyIntegrationOutcome(&certified)
	certified.Semantics = classifyIntegrationOutcomeSemantics(&certified)
	return &certified
}

// hyperbolicAnswerIsUncertified reports an answer to a hyperbolic integrand that no check has certified.
func hyperbolicAnswerIsUncertified(expr, variable string, outcome *IntegrationOutcome) bool {
	return outcome != nil && outcome.Certificate != nil && !outcome.Certificate.Verified &&
		!outcomeHasNoAntiderivative(outcome) && !answerHasRootSum(outcome.Formatted) &&
		exprHasVariableHyperbolicCall(mustParseOrNil(expr), variable)
}

// printedAnswerIsExactAntiderivative reports that D(formatted) - expr is identically 0 by rational arithmetic over
// the calls and the roots as they are written (exact_root_identity.go), with the hyperbolic calls kept or written
// through exp. It decides (3/2)*cbrt(cosh(2*x)+sinh(2*x)), which numerics must not certify, and false is no verdict.
func printedAnswerIsExactAntiderivative(expr, formatted, variable string) bool {
	integrand, answer := mustParseOrNil(expr), mustParseOrNil(formatted)
	if integrand == nil || answer == nil || answerIsUndefinedEverywhere(answer) {
		return false
	}
	// The differentiator has no cube root call.
	answer = mapExprAST(answer, func(n ast.Expr) ast.Expr {
		if c, ok := n.(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 1 && strings.EqualFold(c.Callee.Name, "cbrt") {
			return ast.NewPower(c.Args[0], ast.NewNumberLiteral(big.NewRat(1, 3)))
		}
		return n
	})
	derivative, ok := hyperbolicFactorDerivative(answer, variable)
	if !ok {
		return false
	}
	difference := hyperbolicProductIdentities(ast.NewSub(simplifyDerivativePowersAST(derivative), integrand))
	reader := exactRationalReader{atoms: true}
	return reader.isZeroOverRoots(difference) || reader.isZeroOverRoots(hyperbolicProductExpForm(difference))
}

// answerIsUndefinedEverywhere reports a divisor, a base of a negative power or a log argument of answer that is 0 as a
// rational function or vanishes at 256 bits at every generic point (constantZeroVerdict): cosh(x) + 1/(x-x) and
// cosh(x) + log(sin(x)^2+cos(x)^2-1) are antiderivatives of nothing, although D(answer) - f has the numerator 0. It
// only withholds a certificate. The caps of answerDividesByHiddenZero decide which divisors are read; the pole of a
// call, csch(x-x), is not one of them.
func answerIsUndefinedEverywhere(answer ast.Expr) bool {
	if answerDividesByIdenticalZero(answer) != "" {
		return true
	}
	found := false
	seen := map[string]bool{}
	budget := hiddenZeroTotalNodes
	visitAnswerDivisors(answer, func(d ast.Expr) bool {
		if !hasSumAsFactor(d) {
			return false
		}
		nodes := afNodeCount(d)
		if nodes > hiddenZeroMaxNodes || nodes > budget {
			return false
		}
		text := formatExpr(d)
		if !seen[text] {
			seen[text] = true
			budget -= nodes
			found = constantZeroVerdict(d, nil) == afZero
		}
		return found
	})
	return found
}

// hasSumAsFactor reports a sum or difference among the factors of e: a product of calls, symbols and numbers hides no 0.
func hasSumAsFactor(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return hasSumAsFactor(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return true
		case ast.BinaryMul, ast.BinaryDiv:
			return hasSumAsFactor(n.Left) || hasSumAsFactor(n.Right)
		case ast.BinaryPow:
			return hasSumAsFactor(n.Left)
		}
	}
	return false
}

// hyperbolicAnswerAwaitsRenderedCheck reports whether outcome is one of the two answers above.
func hyperbolicAnswerAwaitsRenderedCheck(expr, variable string, outcome *IntegrationOutcome) bool {
	if outcome == nil || outcome.Certificate == nil || outcome.Certificate.Verified ||
		outcome.Certificate.Verification == nil || outcomeHasNoAntiderivative(outcome) {
		return false
	}
	integrand := mustParseOrNil(expr)
	if integrand == nil || containsRadicalOfVariable(integrand, variable) {
		return false
	}
	if !renderedAnswerFreeOfRadicals(outcome.Formatted, variable) {
		return false
	}
	switch outcome.Certificate.Verification.Kind() {
	case VerdictSkipped:
		return outcomeIsUncertifiedCoreAnswer(outcome) && exprHasVariableHyperbolicCall(integrand, variable)
	case VerdictNumericallyConsistent:
		return exprHasFunctionOfHyperbolicCall(integrand, variable)
	default:
		return false
	}
}

// renderedAnswerFreeOfRadicals reports whether a printed answer parses and has no radical of variable
// in it, inside a root sum (as the rendered check reads one, rsBuildEnvExpr) included.
func renderedAnswerFreeOfRadicals(formatted, variable string) bool {
	if !answerHasRootSum(formatted) {
		answer, errs := parser.Parse(formatted)
		return len(errs) == 0 && answer != nil && !containsRadicalOfVariable(answer, variable)
	}
	answer, blocks, err := rsBuildEnvExpr(formatted)
	if err != nil || answer == nil || containsRadicalOfVariable(answer, variable) {
		return false
	}
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
			if containsRadicalOfVariable(part, variable) {
				return false
			}
		}
	}
	return true
}
