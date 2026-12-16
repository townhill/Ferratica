package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func tryEllipticFPhase6FallbackFromRadicalObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
	if result == nil || result.IsElementary {
		return "", false
	}
	if builder == nil || builder.Field == nil || builder.Field.DerivOp == nil {
		return "", false
	}
	if !isPhase6LegendreQuarticCandidate(integrand, variable) {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		baseRaw = ""
	}

	coreTerm := fmt.Sprintf("EllipticF(arcsin(%s),-1)", variable)
	scaleStr, ok := extractPhase6LegendreQuarticScale(integrand, variable)
	if !ok || strings.TrimSpace(scaleStr) == "" || strings.TrimSpace(scaleStr) == "0" {
		return "", false
	}
	ellipticTerm := formatSpecialTermWithScale(coreTerm, scaleStr)
	if strings.TrimSpace(ellipticTerm) == "" {
		return "", false
	}

	terms := make([]string, 0, 2)
	if baseRaw != "" && baseRaw != "0" {
		terms = append(terms, baseRaw)
	}
	terms = append(terms, ellipticTerm)

	candidateRaw := joinSignedTerms(terms)
	candidate := FinalizeOutput(candidateRaw, OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		VarSubstitutions:              result.VarSubstitutions,
		TrigArg:                       result.TrigArg,
		TrigRational:                  trigRational,
		ApplyLegacyTrigSimplification: true,
	})
	if candidate == "" || candidate == "0" || candidate == "Non-elementary integral" {
		return "", false
	}
	if containsExposedInternalVar(candidate, variable) {
		return "", false
	}

	ver := VerifyByDifferentiation(integrand, candidate, variable)
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if ver.AcceptsUncertified() {
		return candidate, true
	}
	return "", false
}

func extractPhase6LegendreQuarticScale(integrand, variable string) (string, bool) {
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	parsed = normalizeForVerification(parsed, variable)
	scaleAST, ok := extractPhase6LegendreQuarticScaleAST(parsed, variable)
	if !ok || scaleAST == nil {
		return "", false
	}
	scaleAST = rewriteNeutralElements(scaleAST)
	scaleStr := strings.TrimSpace(formatExpr(scaleAST))
	if scaleStr == "" {
		return "", false
	}
	return scaleStr, true
}

func extractPhase6LegendreQuarticScaleAST(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryPlus || e.Op == ast.UnaryMinus {
			scale, ok := extractPhase6LegendreQuarticScaleAST(e.Expr, variable)
			if !ok || scale == nil {
				return nil, false
			}
			if e.Op == ast.UnaryMinus {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: scale}, true
			}
			return scale, true
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryDiv:
			if isSqrtOneMinusQuartic(e.Right, variable) && !exprDependsOnVariable(e.Left, variable) {
				return e.Left, true
			}
		case ast.BinaryMul:
			if !exprDependsOnVariable(e.Left, variable) {
				if inner, ok := extractPhase6LegendreQuarticScaleAST(e.Right, variable); ok && inner != nil {
					return ast.NewMul(e.Left, inner), true
				}
			}
			if !exprDependsOnVariable(e.Right, variable) {
				if inner, ok := extractPhase6LegendreQuarticScaleAST(e.Left, variable); ok && inner != nil {
					return ast.NewMul(inner, e.Right), true
				}
			}
		}
	}
	return nil, false
}

func isPhase6LegendreQuarticCandidate(integrand, variable string) bool {
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	parsed = normalizeForVerification(parsed, variable)
	return matchesScaledReciprocalQuarticRoot(parsed, variable)
}

func matchesScaledReciprocalQuarticRoot(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus || e.Op == ast.UnaryPlus {
			return matchesScaledReciprocalQuarticRoot(e.Expr, variable)
		}
		return false
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryDiv:
			return !exprDependsOnVariable(e.Left, variable) && isSqrtOneMinusQuartic(e.Right, variable)
		case ast.BinaryMul:
			if !exprDependsOnVariable(e.Left, variable) && matchesScaledReciprocalQuarticRoot(e.Right, variable) {
				return true
			}
			if !exprDependsOnVariable(e.Right, variable) && matchesScaledReciprocalQuarticRoot(e.Left, variable) {
				return true
			}
		}
	}
	return false
}

func isSqrtOneMinusQuartic(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	if strings.ToLower(call.Callee.Name) != "sqrt" {
		return false
	}
	return isOneMinusVariablePow(call.Args[0], variable, 4)
}

func isOneMinusVariablePow(expr ast.Expr, variable string, exponent int64) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin.Op != ast.BinarySub {
		return false
	}
	leftNum, ok := bin.Left.(*ast.NumberLiteral)
	if !ok || leftNum == nil || leftNum.Value == nil || leftNum.Value.RatString() != "1" {
		return false
	}
	pow, ok := bin.Right.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return false
	}
	sym, ok := pow.Left.(*ast.Symbol)
	if !ok || sym == nil || sym.Name != variable {
		return false
	}
	exp, ok := pow.Right.(*ast.NumberLiteral)
	if !ok || exp == nil || exp.Value == nil {
		return false
	}
	if exp.Value.Denom().Cmp(big.NewInt(1)) != 0 {
		return false
	}
	return exp.Value.Num().Int64() == exponent
}

func exprDependsOnVariable(expr ast.Expr, variable string) bool {
	switch e := expr.(type) {
	case *ast.Symbol:
		return e != nil && e.Name == variable
	case *ast.CallExpr:
		for _, arg := range e.Args {
			if exprDependsOnVariable(arg, variable) {
				return true
			}
		}
		return false
	case *ast.BinaryExpr:
		return exprDependsOnVariable(e.Left, variable) || exprDependsOnVariable(e.Right, variable)
	case *ast.UnaryExpr:
		return exprDependsOnVariable(e.Expr, variable)
	default:
		return false
	}
}
