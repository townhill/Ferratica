package polynomial

import (
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// IntegrationResultToAST converts an elementary IntegrationResult into a symbolic AST.
// Returns (nil, false) when conversion cannot be completed safely.
func IntegrationResultToAST(result *IntegrationResult, variable string) (ast.Expr, bool) {
	if result == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}
	if !result.IsElementary {
		return nil, false
	}

	var terms []ast.Expr
	addTerm := func(term string) bool {
		if term == "" || term == "0" {
			return true
		}
		expr, errs := parser.Parse(term)
		if len(errs) > 0 || expr == nil {
			return false
		}
		terms = append(terms, expr)
		return true
	}

	if result.RationalPartNum != nil && !result.RationalPartNum.IsZero() {
		num, den := simplifyRationalPartForDisplay(result.RationalPartNum, result.RationalPartDen)
		if !addTerm(formatRationalPart(num, den)) {
			return nil, false
		}
	}

	if len(result.RealLogParts) > 0 || len(result.ArctanParts) > 0 {
		realLogParts := combineRealLogPartsForDisplay(result.RealLogParts)
		for _, rl := range realLogParts {
			if rl == nil || rl.IsArctan {
				continue
			}
			if !addTerm(formatRealLogTerm(rl, variable)) {
				return nil, false
			}
		}
		for _, ap := range result.ArctanParts {
			if ap == nil || ap.Arg == nil || ap.Arg.IsZero() || ap.Arg.IsOne() {
				continue
			}
			if !addTerm(formatArctanTerm(ap)) {
				return nil, false
			}
		}
	}

	if len(result.RealLogParts) == 0 && len(result.LogParts) > 0 {
		if realTerms := RecognizeArctanFromLogs(result.LogParts, variable); len(realTerms) > 0 {
			hasArctan := false
			for _, rt := range realTerms {
				if rt != nil && rt.IsArctan {
					hasArctan = true
					break
				}
			}
			if hasArctan {
				for _, rt := range realTerms {
					if rt == nil {
						continue
					}
					if rt.IsArctan {
						if !addTerm(formatArctanTerm(rt)) {
							return nil, false
						}
						continue
					}
					if !addTerm(formatRealLogTerm(rt, variable)) {
						return nil, false
					}
				}
			}
		}
	}

	logPartsForDisplay := simplifyAndCombineLogPartsForDisplay(result.LogParts, variable)
	for _, lp := range logPartsForDisplay {
		if len(result.RealLogParts) > 0 && lp.CoeffPoly != nil && lp.CoeffPoly.Degree() <= 0 {
			continue
		}

		if special := tryFormatX2OverX4Plus1LogLinear(lp, variable); special != "" {
			if !addTerm(special) {
				return nil, false
			}
			continue
		}
		if special := tryFormatSqrtTanLogLinear(lp, variable); special != "" {
			if !addTerm(special) {
				return nil, false
			}
			continue
		}
		if special := tryFormatInvSqrtTanLogLinear(lp); special != "" {
			if !addTerm(special) {
				return nil, false
			}
			continue
		}
		if special := tryFormatSqrtTanLog(lp); special != "" {
			if !addTerm(special) {
				return nil, false
			}
			continue
		}
		if special := tryFormatSqrtCotLog(lp); special != "" {
			if !addTerm(special) {
				return nil, false
			}
			continue
		}
		if !addTerm(formatLogPartSimple(lp, variable)) {
			return nil, false
		}
	}

	for _, elp := range result.ExpLogParts {
		logStr := formatLogPartSimple(elp.LogPart, variable)
		if logStr == "" || logStr == "0" {
			continue
		}
		expStr := elp.ExpVar
		if elp.ExpPower != 1 {
			expStr = expStr + "^" + formatExpr(ast.NewNumberLiteral(big.NewRat(int64(elp.ExpPower), 1)))
		}
		if needsParens(logStr) {
			logStr = "(" + logStr + ")"
		}
		if !addTerm(expStr + "*" + logStr) {
			return nil, false
		}
	}

	if len(terms) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}

	sum := terms[0]
	for i := 1; i < len(terms); i++ {
		sum = ast.NewAdd(sum, terms[i])
	}
	return sum, true
}

func formatIntegrationResultViaAST(result *IntegrationResult, variable string) (string, bool) {
	plain := FormatIntegrationResult(result, variable)
	if !shouldUseASTResultFormatting(plain, variable) {
		return "", false
	}

	expr, ok := IntegrationResultToAST(result, variable)
	if !ok || expr == nil {
		return "", false
	}
	simplified := simplifyOutputAST(expr, variable)
	return formatExpr(simplified), true
}

func shouldUseASTResultFormatting(formatted, variable string) bool {
	if formatted == "" || formatted == "0" || formatted == "Non-elementary integral" {
		return false
	}
	return containsExposedInternalVar(formatted, variable)
}

func shouldUseASTResultConversion() bool {
	v, ok := os.LookupEnv("BL_OUTPUT_AST_RESULT")
	if !ok {
		return false
	}
	switch strings.ToLower(strings.TrimSpace(v)) {
	case "1", "true", "yes", "on":
		return true
	default:
		return false
	}
}
