package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxIncompleteBetaPhase12Candidates = 8

type incompleteBetaPhase12Candidate struct {
	aExpr string
	bExpr string
	uExpr string
	key   string
}

func tryIncompleteBetaPhase12FallbackFromPowerObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
	if result == nil {
		return "", false
	}
	if builder == nil || builder.Field == nil || builder.Field.DerivOp == nil {
		return "", false
	}

	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	normalized := normalizeForVerification(parsed, variable)
	candidates := collectIncompleteBetaPhase12Candidates(normalized, variable)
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
		coreTerm := fmt.Sprintf("IncompleteBeta(%s, %s, %s)", candidate.aExpr, candidate.bExpr, candidate.uExpr)
		scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, coreTerm)
		if !ok || scale == nil || scale.IsZero() || scaleField == nil {
			continue
		}

		scaleStr := formatPhase5ConstantScale(scale, scaleField)
		specialTerm := formatSpecialTermWithScale(coreTerm, scaleStr)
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

func collectIncompleteBetaPhase12Candidates(expr ast.Expr, variable string) []incompleteBetaPhase12Candidate {
	if expr == nil {
		return nil
	}

	factors := make([]ast.Expr, 0, 8)
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		factors = append(factors, expr)
	}

	bases := collectIncompleteBetaCandidateBases(factors, variable)
	if len(bases) == 0 {
		return nil
	}

	out := make([]incompleteBetaPhase12Candidate, 0, len(bases))
	seen := make(map[string]bool)
	for _, u := range bases {
		uKey := ast.FormatS(u)
		uExp, okU := collectExponentForBaseInProduct(factors, u)
		if !okU {
			continue
		}
		oneMinusU := ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), u)
		vExp, okV := collectExponentForBaseInProduct(factors, oneMinusU)
		if !okV {
			continue
		}

		aExpr := exponentPlusOne(uExp)
		bExpr := exponentPlusOne(vExp)
		if !isConstantWrtVar(aExpr, variable) || !isConstantWrtVar(bExpr, variable) {
			continue
		}

		key := ast.FormatS(aExpr) + "|" + ast.FormatS(bExpr) + "|" + uKey
		if seen[key] {
			continue
		}
		seen[key] = true
		out = append(out, incompleteBetaPhase12Candidate{
			aExpr: formatExpr(aExpr),
			bExpr: formatExpr(bExpr),
			uExpr: formatExpr(u),
			key:   key,
		})
		if len(out) >= maxIncompleteBetaPhase12Candidates {
			break
		}
	}

	return out
}

func collectIncompleteBetaCandidateBases(factors []ast.Expr, variable string) []ast.Expr {
	out := make([]ast.Expr, 0, 8)
	seen := make(map[string]bool)
	appendBase := func(base ast.Expr) {
		if base == nil || !exprDependsOnVariable(base, variable) {
			return
		}
		key := ast.FormatS(base)
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, base)
	}

	appendBase(&ast.Symbol{Name: variable})
	for _, factor := range factors {
		switch f := factor.(type) {
		case *ast.BinaryExpr:
			if f == nil {
				continue
			}
			if f.Op == ast.BinaryPow {
				appendBase(f.Left)
				continue
			}
			appendBase(f)
		default:
			appendBase(factor)
		}
	}

	return out
}
