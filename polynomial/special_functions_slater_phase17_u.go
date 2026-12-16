package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func buildTricomiUGammaLikeCore(aExpr, uExpr string) string {
	uPow := "(" + uExpr + ")^(" + aExpr + ")"
	return "exp(-(" + uExpr + "))*" + uPow + "*HypergeometricU(1,1+(" + aExpr + ")," + uExpr + ")"
}

func tryTricomiUPhase17FallbackFromHyperexpPowerObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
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
		specialTerm := formatSpecialTermWithScale(gammaCore, scaleStr)
		if strings.TrimSpace(specialTerm) == "" {
			continue
		}

		candidateTerms := [][]string{{specialTerm}}
		if baseRaw != "" && baseRaw != "0" {
			candidateTerms = append(candidateTerms, []string{baseRaw, specialTerm})
		}

		for _, terms := range candidateTerms {
			candidateRaw := joinSignedTerms(terms)
			formatted := FinalizeOutput(candidateRaw, OutputFinalizeOptions{
				Variable:                      variable,
				Builder:                       builder,
				VarSubstitutions:              result.VarSubstitutions,
				TrigArg:                       result.TrigArg,
				TrigRational:                  trigRational,
				ApplyLegacyTrigSimplification: true,
			})
			if formatted == "" || formatted == "0" || formatted == "Non-elementary integral" {
				continue
			}
			if containsExposedInternalVar(formatted, variable) {
				continue
			}

			ver := VerifyByDifferentiation(integrand, formatted, variable)
			// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
			if ver.AcceptsUncertified() {
				return formatted, true
			}
		}
	}

	return "", false
}

func verifySlaterHypergeometricUByTheorem(integrandExpr, integralExpr ast.Expr, variable string) *VerificationResult {
	if integrandExpr == nil || integralExpr == nil || variable == "" {
		return nil
	}

	normalizedIntegrand := normalizeForVerification(integrandExpr, variable)
	integrandStr := formatExpr(normalizedIntegrand)
	candidates := collectGammaIncPhase10Candidates(normalizedIntegrand, variable)
	if len(candidates) == 0 {
		return nil
	}

	integralKey := formatSpecialTheoremKey(integralExpr, variable)
	for _, candidate := range candidates {
		coreTerm := buildTricomiUGammaLikeCore(candidate.aExpr, candidate.uExpr)
		gammaCore := "GammaInc(" + candidate.aExpr + ", " + candidate.uExpr + ")"
		scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrandStr, variable, gammaCore)
		if !ok || scale == nil || scale.IsZero() || scaleField == nil {
			continue
		}
		expected := formatSpecialTermWithScale(coreTerm, formatPhase5ConstantScale(scale, scaleField))
		if strings.TrimSpace(expected) == "" {
			continue
		}
		parsedExpected, errs := parser.Parse(expected)
		if len(errs) > 0 || parsedExpected == nil {
			continue
		}
		expectedKey := formatSpecialTheoremKey(parsedExpected, variable)
		if expectedKey != integralKey {
			continue
		}
		// The key match compares the candidate with the text of this package's own Tricomi U route, so it
		// is a route recomputation, not a derivative check (Ferratica-m3xp8).
		return routeRecomputationRecord("the Slater Tricomi U incomplete-gamma route",
			"Slater Chapter 3.1 and DLMF 13.3.22, d/dz U(a,b,z) = -a U(a+1,b+1,z)")
	}

	return nil
}

func sameOneAST(expr ast.Expr) bool {
	r, ok := expr.(*ast.NumberLiteral)
	return ok && r != nil && r.Value != nil && r.Value.Cmp(big.NewRat(1, 1)) == 0
}

func reduceTricomiUToGammaIncAST(a, b, z ast.Expr) ast.Expr {
	if !sameOneAST(a) {
		return nil
	}
	alpha, ok := stripLeadingConstAddAST(b, big.NewRat(1, 1))
	if !ok {
		return nil
	}
	return ast.NewMul(
		ast.NewCall("exp", cloneExprAST(z)),
		ast.NewMul(
			ast.NewPower(cloneExprAST(z), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(alpha)}),
			ast.NewCall("GammaInc", cloneExprAST(alpha), cloneExprAST(z)),
		),
	)
}

func formatSpecialTheoremKey(expr ast.Expr, variable string) string {
	if expr == nil {
		return ""
	}
	normalized := normalizeForVerification(expr, variable)
	simplified := simplifyOutputAST(normalized, variable)
	return formatExprKey(simplified)
}
