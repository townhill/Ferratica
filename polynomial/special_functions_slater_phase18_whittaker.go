package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func buildWhittakerWGammaLikeCore(aExpr, uExpr string) string {
	kExpr := "((" + aExpr + ")-1)/2"
	mExpr := "(" + aExpr + ")/2"
	powExpr := "((" + aExpr + ")/2 - 1/2)"
	return "exp(-(" + uExpr + ")/2)*(" + uExpr + ")^(" + powExpr + ")*WhittakerW(" + kExpr + "," + mExpr + "," + uExpr + ")"
}

// tryIntegrateMonomialExpPowerWhittakerM detects
//
//	c*exp(a*x^n)
//
// and returns the equivalent WhittakerM form
//
//	c*x*exp(z/2)*z^(-(n+1)/(2n))*WhittakerM((n-1)/(2n),1/(2n),z), z=a*x^n.
//
// We keep this to the pure exponential-power family so the direct elementary
// and Kummer 1F1 paths remain the preferred output for more elementary-looking
// monomial factors.
func tryIntegrateMonomialExpPowerWhittakerM(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}

	scale := big.NewRat(1, 1)
	var monomialPow int64
	var expArg ast.Expr

	for _, factor := range factors {
		if rat, ok := extractNumericConstant(factor); ok && rat != nil {
			scale.Mul(scale, rat)
			continue
		}
		if pow, ok := extractNonnegativeVarPower(factor, variable); ok {
			monomialPow += pow
			continue
		}
		call, ok := isUnaryCallNamed(factor, "exp")
		if !ok || call == nil || len(call.Args) != 1 || expArg != nil {
			return "", false
		}
		expArg = call.Args[0]
	}
	if expArg == nil {
		return "", false
	}

	coeff, expPow, ok := matchConstTimesVarPower(expArg, variable)
	if !ok || coeff == nil || coeff.Sign() == 0 || expPow <= 0 {
		return "", false
	}
	if monomialPow != 0 {
		return "", false
	}
	if expPow == 1 {
		return "", false
	}
	// exp(-k*x^2), k > 0, has the erf primitive of DLMF 7.2.1, which the later Gaussian routes return
	// verified. The Whittaker M spelling of it has no verifier and (a*x^2)^(-3/4) puts a branch cut on the
	// real line, so it must not answer first (Ferratica-rz05c).
	if expPow == 2 && coeff.Sign() < 0 {
		return "", false
	}

	k := big.NewRat(expPow-1, 2*expPow)
	m := big.NewRat(1, 2*expPow)
	zPow := big.NewRat(-(expPow + 1), 2*expPow)
	z := formatMonomialHyperArg(coeff, variable, expPow)
	base := variable + "*exp((" + z + ")/2)*(" + z + ")^(" + formatRational(zPow) + ")*WhittakerM(" + formatRational(k) + "," + formatRational(m) + "," + z + ")"
	return applyOuterScale(scale, base), true
}

func tryWhittakerWPhase18FallbackFromHyperexpPowerObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
	if result == nil || builder == nil || builder.Field == nil || builder.Field.DerivOp == nil {
		return "", false
	}

	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	normalized := normalizeForVerification(parsed, variable)
	candidates := collectGammaIncPhase10Candidates(normalized, variable)
	if len(candidates) == 0 {
		return "", false
	}

	baseRaw := ""
	if !result.IsElementary {
		baseResult := *result
		baseResult.IsElementary = true
		baseRaw = strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
		if baseRaw == "Non-elementary integral" {
			baseRaw = ""
		}
	}

	for _, candidate := range candidates {
		gammaCore := "GammaInc(" + candidate.aExpr + ", " + candidate.uExpr + ")"
		scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, gammaCore)
		if !ok || scale == nil || scale.IsZero() || scaleField == nil {
			continue
		}

		scaleStr := formatPhase5ConstantScale(scale, scaleField)
		rawSpecialTerm := formatSpecialTermWithScale(buildWhittakerWGammaLikeCore(candidate.aExpr, candidate.uExpr), scaleStr)
		displaySpecialTerm := formatSpecialTermWithScale(gammaCore, scaleStr)
		if strings.TrimSpace(rawSpecialTerm) == "" || strings.TrimSpace(displaySpecialTerm) == "" {
			continue
		}

		candidateTerms := [][]string{{rawSpecialTerm, displaySpecialTerm}}
		if baseRaw != "" && baseRaw != "0" {
			candidateTerms = append(candidateTerms, []string{joinSignedTerms([]string{baseRaw, rawSpecialTerm}), joinSignedTerms([]string{baseRaw, displaySpecialTerm})})
		}

		for _, pair := range candidateTerms {
			rawCandidate := strings.TrimSpace(pair[0])
			formatted := strings.TrimSpace(pair[1])
			if builder != nil {
				formatted = builder.FormatWithSubstitution(formatted)
			}
			formatted = ApplyVarSubstitutions(formatted, result.VarSubstitutions)
			if formatted == "" || formatted == "0" || formatted == "Non-elementary integral" {
				continue
			}
			if containsExposedInternalVar(formatted, variable) {
				continue
			}

			ver := VerifyByDifferentiation(integrand, rawCandidate, variable)
			// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
			if ver.AcceptsUncertified() {
				return formatted, true
			}
		}
	}

	return "", false
}

// verifySlaterWhittakerByTheorem is a ROUTE-RECOMPUTATION hook (verifyByRouteRecomputation): the
// candidate equals the text of this package's own Slater Whittaker route (WhittakerM of the monomial
// exp-power family, or WhittakerW of the incomplete-gamma family), so a match shows only that the
// route reproduced itself. It is consulted after real differentiation and never certifies
// (Ferratica-m3xp8). The definitional rewrite is verifySlaterWhittakerByDefinition.
func verifySlaterWhittakerByTheorem(integrandExpr, integralExpr ast.Expr, variable string) *VerificationResult {
	if integrandExpr == nil || integralExpr == nil || variable == "" {
		return nil
	}
	if !containsWhittakerLikeCall(integralExpr) {
		return nil
	}

	for _, candidate := range []struct {
		method string
		detect func(ast.Expr, string) (string, bool)
	}{
		{method: "whittakerm-phase18-monomial-exp-power", detect: tryIntegrateMonomialExpPowerWhittakerM},
	} {
		expected, ok := candidate.detect(integrandExpr, variable)
		if !ok || strings.TrimSpace(expected) == "" {
			continue
		}
		parsedExpected, errs := parser.Parse(expected)
		if len(errs) > 0 || parsedExpected == nil {
			continue
		}
		if formatSpecialTheoremKey(parsedExpected, variable) == formatSpecialTheoremKey(integralExpr, variable) {
			return routeRecomputationRecord("the Slater WhittakerM route ("+candidate.method+")",
				"Slater §1.9, M_{k,m}(z) = exp(-z/2) z^(1/2+m) M(1/2+m-k, 1+2m, z) (DLMF 13.14.2), and DLMF 13.3.15")
		}
	}

	normalizedIntegrand := normalizeForVerification(integrandExpr, variable)
	integrandStr := formatExpr(normalizedIntegrand)
	integralKey := formatSpecialTheoremKey(integralExpr, variable)
	for _, candidate := range collectGammaIncPhase10Candidates(normalizedIntegrand, variable) {
		gammaCore := "GammaInc(" + candidate.aExpr + ", " + candidate.uExpr + ")"
		scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrandStr, variable, gammaCore)
		if !ok || scale == nil || scale.IsZero() || scaleField == nil {
			continue
		}
		expected := formatSpecialTermWithScale(buildWhittakerWGammaLikeCore(candidate.aExpr, candidate.uExpr), formatPhase5ConstantScale(scale, scaleField))
		if strings.TrimSpace(expected) == "" {
			continue
		}
		parsedExpected, errs := parser.Parse(expected)
		if len(errs) > 0 || parsedExpected == nil {
			continue
		}
		if formatSpecialTheoremKey(parsedExpected, variable) == integralKey {
			return routeRecomputationRecord("the Slater WhittakerW incomplete-gamma route",
				"Slater §1.9, W_{k,m}(z) = exp(-z/2) z^(1/2+m) U(1/2+m-k, 1+2m, z) (DLMF 13.14.3), and DLMF 13.3.22")
		}
	}
	return nil
}

// verifySlaterWhittakerByDefinition verifies a candidate that contains WhittakerM/WhittakerW calls by
// rewriting them with their definitions (DLMF 13.14.2 and 13.14.3, a rewrite that is an identity of
// functions) and verifying the REWRITTEN candidate against the integrand. The answer is exactly as
// verified as the rewritten form, so the record keeps that form's own verdict: Verified only when
// the rewritten form is. A skip or a route recomputation of the rewritten form is carried (it still
// ships, coverage unchanged, but is never labelled verified); a refuted or inconclusive one returns
// nil so that VerifyByDifferentiation judges the candidate as written (Ferratica-m3xp8).
func verifySlaterWhittakerByDefinition(integrandExpr, integralExpr ast.Expr, variable string) *VerificationResult {
	if integrandExpr == nil || integralExpr == nil || variable == "" {
		return nil
	}
	if !containsWhittakerLikeCall(integralExpr) {
		return nil
	}
	reduced := rewriteWhittakerDefinitionsAST(integralExpr)
	if reduced == nil || formatExprKey(normalizeForVerification(reduced, variable)) == formatExprKey(normalizeForVerification(integralExpr, variable)) {
		return nil
	}

	reducedStr := formatExpr(reduced)
	ver := VerifyByDifferentiation(formatExpr(integrandExpr), reducedStr, variable)
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if !ver.AcceptsUncertified() {
		return nil
	}
	if ver.Certifies() {
		return newVerified("✓ verified by Slater Whittaker reduction to confluent hypergeometric/gamma form")
	}
	carried := *ver
	carried.Details = "Slater Whittaker reduction to confluent hypergeometric/gamma form; reduced form: " + ver.Details
	return &carried
}

func containsWhittakerLikeCall(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return containsWhittakerLikeCall(e.Expr)
	case *ast.BinaryExpr:
		return containsWhittakerLikeCall(e.Left) || containsWhittakerLikeCall(e.Right)
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return false
		}
		if isWhittakerLikeName(e.Callee.Name) {
			return true
		}
		for _, arg := range e.Args {
			if containsWhittakerLikeCall(arg) {
				return true
			}
		}
	}
	return false
}

func rewriteWhittakerDefinitionsAST(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case nil:
		return nil
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteWhittakerDefinitionsAST(e.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: e.Op, Left: rewriteWhittakerDefinitionsAST(e.Left), Right: rewriteWhittakerDefinitionsAST(e.Right)}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteWhittakerDefinitionsAST(arg)
		}
		call := &ast.CallExpr{Callee: &ast.Symbol{Name: canonicalSpecialOutputFunctionName(e.Callee.Name)}, Args: args}
		switch call.Callee.Name {
		case "WhittakerM":
			if len(call.Args) == 3 {
				return rewriteWhittakerDefinitionsAST(reduceWhittakerMDefinitionAST(call.Args[0], call.Args[1], call.Args[2]))
			}
		case "WhittakerW":
			if len(call.Args) == 3 {
				if reduced := reduceWhittakerWToGammaIncAST(call.Args[0], call.Args[1], call.Args[2]); reduced != nil {
					return rewriteWhittakerDefinitionsAST(reduced)
				}
				return rewriteWhittakerDefinitionsAST(reduceWhittakerWDefinitionAST(call.Args[0], call.Args[1], call.Args[2]))
			}
		}
		return call
	default:
		return expr
	}
}
