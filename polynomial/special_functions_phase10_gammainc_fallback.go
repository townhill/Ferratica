package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxGammaIncPhase10Candidates = 8

type gammaIncPhase10Candidate struct {
	aExpr string
	uExpr string
	key   string
}

func tryIntegrateGammaIncPhase10Direct(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	integrand := formatExpr(expr)
	normalized := normalizeForVerification(expr, variable)
	candidates := collectGammaIncPhase10Candidates(normalized, variable)
	if len(candidates) == 0 {
		return "", false
	}

	for _, candidate := range candidates {
		coreTerm := "GammaInc(" + candidate.aExpr + ", " + candidate.uExpr + ")"
		scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, coreTerm)
		if !ok || scale == nil || scale.IsZero() || scaleField == nil {
			continue
		}
		scaleStr := formatPhase5ConstantScale(scale, scaleField)
		specialTerm := formatSpecialTermWithScale(coreTerm, scaleStr)
		if strings.TrimSpace(specialTerm) == "" {
			continue
		}

		formatted := FinalizeOutput(specialTerm, OutputFinalizeOptions{
			Variable:                      variable,
			ApplyLegacyTrigSimplification: true,
		})
		if formatted == "" || formatted == "Non-elementary integral" || containsExposedInternalVar(formatted, variable) {
			continue
		}
		ver := VerifyByDifferentiation(integrand, formatted, variable)
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if ver.AcceptsUncertified() {
			return formatted, true
		}
	}

	return "", false
}

func tryGammaIncPhase10FallbackFromHyperexpPowerObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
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
		coreTerm := "GammaInc(" + candidate.aExpr + ", " + candidate.uExpr + ")"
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

func collectGammaIncPhase10Candidates(expr ast.Expr, variable string) []gammaIncPhase10Candidate {
	if expr == nil {
		return nil
	}

	factors := make([]ast.Expr, 0, 8)
	collectMulReciprocalFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		factors = append(factors, expr)
	}

	type expArg struct {
		expr ast.Expr
		key  string
	}
	expNegArgs := make([]expArg, 0, 4)
	for _, factor := range factors {
		if u, ok := matchExpNegativeArg(factor); ok && exprDependsOnVariable(u, variable) {
			key := ast.FormatS(u)
			already := false
			for _, existing := range expNegArgs {
				if existing.key == key {
					already = true
					break
				}
			}
			if !already {
				expNegArgs = append(expNegArgs, expArg{expr: u, key: key})
			}
		}
	}
	if len(expNegArgs) == 0 {
		return nil
	}

	out := make([]gammaIncPhase10Candidate, 0, len(expNegArgs))
	seen := make(map[string]bool)
	appendCandidate := func(aExpr ast.Expr, uExpr ast.Expr) bool {
		if aExpr == nil || uExpr == nil || !isConstantWrtVar(aExpr, variable) {
			return false
		}
		if aRat, ok := evalNumericRationalConstant(aExpr); ok && aRat.IsInt() {
			return false
		}
		key := ast.FormatS(aExpr) + "|" + ast.FormatS(uExpr)
		if seen[key] {
			return false
		}
		seen[key] = true
		out = append(out, gammaIncPhase10Candidate{
			aExpr: formatExpr(aExpr),
			uExpr: formatExpr(uExpr),
			key:   key,
		})
		return len(out) >= maxGammaIncPhase10Candidates
	}
	for _, item := range expNegArgs {
		exponent, ok := collectExponentForBaseInProduct(factors, item.expr)
		if !ok {
			if base, powerExp, ok := matchGammaIncPhase10PoweredArg(item.expr, variable); ok {
				if baseExp, ok := collectExponentForBaseInProduct(factors, base); ok {
					aExpr := ast.NewDiv(exponentPlusOne(baseExp), cloneExprAST(powerExp))
					if appendCandidate(aExpr, item.expr) {
						break
					}
				}
			}
			continue
		}
		aExpr := exponentPlusOne(exponent)
		if appendCandidate(aExpr, item.expr) {
			break
		}

		if base, powerExp, ok := matchGammaIncPhase10PoweredArg(item.expr, variable); ok {
			if baseExp, ok := collectExponentForBaseInProduct(factors, base); ok {
				aExpr := ast.NewDiv(exponentPlusOne(baseExp), cloneExprAST(powerExp))
				if appendCandidate(aExpr, item.expr) {
					break
				}
			}
		}
	}

	return out
}

func matchGammaIncPhase10PoweredArg(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || pow.Left == nil || pow.Right == nil {
		return nil, nil, false
	}
	expRat, ok := evalNumericRationalConstant(pow.Right)
	if !ok || expRat == nil || expRat.Sign() <= 0 {
		return nil, nil, false
	}
	if !exprDependsOnVariable(pow.Left, variable) {
		return nil, nil, false
	}
	return pow.Left, cloneExprAST(pow.Right), true
}

func matchExpNegativeArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "exp" {
		return nil, false
	}
	unary, ok := call.Args[0].(*ast.UnaryExpr)
	if !ok || unary == nil || unary.Op != ast.UnaryMinus || unary.Expr == nil {
		return nil, false
	}
	return unary.Expr, true
}

func collectExponentForBaseInProduct(factors []ast.Expr, base ast.Expr) (ast.Expr, bool) {
	baseKey := ast.FormatS(base)
	var exponent ast.Expr
	found := false

	addExp := func(next ast.Expr) {
		if !found {
			exponent = next
			found = true
			return
		}
		exponent = ast.NewAdd(exponent, next)
	}

	for _, factor := range factors {
		switch f := factor.(type) {
		case *ast.BinaryExpr:
			switch f.Op {
			case ast.BinaryPow:
				if ast.FormatS(f.Left) == baseKey {
					addExp(f.Right)
				}
			case ast.BinaryDiv:
				if isOneLiteral(f.Left) {
					switch den := f.Right.(type) {
					case *ast.BinaryExpr:
						if den.Op == ast.BinaryPow && ast.FormatS(den.Left) == baseKey {
							addExp(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: den.Right})
						}
					case *ast.CallExpr:
						if radicalExp, ok := matchUnaryRadicalAsPower(den, baseKey); ok {
							addExp(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: radicalExp})
						}
					default:
						if ast.FormatS(f.Right) == baseKey {
							addExp(ast.NewNumberLiteral(big.NewRat(-1, 1)))
						}
					}
				}
			}
		case *ast.CallExpr:
			if radicalExp, ok := matchUnaryRadicalAsPower(f, baseKey); ok {
				addExp(radicalExp)
				continue
			}
			if coeff, ok := matchExpLogPowerFactor(f, baseKey); ok {
				addExp(coeff)
			}
		default:
			if ast.FormatS(factor) == baseKey {
				addExp(ast.NewNumberLiteral(big.NewRat(1, 1)))
				continue
			}
			if coeff, ok := matchExpLogPowerFactor(factor, baseKey); ok {
				addExp(coeff)
			}
		}
	}

	if !found {
		return nil, false
	}
	return exponent, true
}

func collectMulReciprocalFactorsSimple(expr ast.Expr, out *[]ast.Expr) {
	if expr == nil {
		return
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil {
		switch bin.Op {
		case ast.BinaryMul:
			collectMulReciprocalFactorsSimple(bin.Left, out)
			collectMulReciprocalFactorsSimple(bin.Right, out)
			return
		case ast.BinaryDiv:
			collectMulReciprocalFactorsSimple(bin.Left, out)
			collectDenominatorReciprocalFactorsSimple(bin.Right, out)
			return
		}
	}
	*out = append(*out, expr)
}

func collectDenominatorReciprocalFactorsSimple(expr ast.Expr, out *[]ast.Expr) {
	if expr == nil {
		return
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		collectDenominatorReciprocalFactorsSimple(bin.Left, out)
		collectDenominatorReciprocalFactorsSimple(bin.Right, out)
		return
	}
	*out = append(*out, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), expr))
}

func matchUnaryRadicalAsPower(call *ast.CallExpr, baseKey string) (ast.Expr, bool) {
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if ast.FormatS(call.Args[0]) != baseKey {
		return nil, false
	}
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "sqrt":
		return ast.NewNumberLiteral(big.NewRat(1, 2)), true
	case "cbrt":
		return ast.NewNumberLiteral(big.NewRat(1, 3)), true
	default:
		return nil, false
	}
}

func matchExpLogPowerFactor(expr ast.Expr, baseKey string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "exp" {
		return nil, false
	}

	arg := call.Args[0]
	if isLogOfBase(arg, baseKey) {
		return ast.NewNumberLiteral(big.NewRat(1, 1)), true
	}
	if unary, ok := arg.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus && isLogOfBase(unary.Expr, baseKey) {
		return ast.NewNumberLiteral(big.NewRat(-1, 1)), true
	}
	if bin, ok := arg.(*ast.BinaryExpr); ok && bin != nil {
		switch bin.Op {
		case ast.BinaryMul:
			if isLogOfBase(bin.Left, baseKey) {
				return bin.Right, true
			}
			if isLogOfBase(bin.Right, baseKey) {
				return bin.Left, true
			}
		case ast.BinaryDiv:
			if isLogOfBase(bin.Left, baseKey) {
				return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), bin.Right), true
			}
		}
	}

	return nil, false
}

func isLogOfBase(expr ast.Expr, baseKey string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "log" && name != "ln" {
		return false
	}
	return ast.FormatS(call.Args[0]) == baseKey
}

func exponentPlusOne(exp ast.Expr) ast.Expr {
	if expRat, ok := evalNumericRationalConstant(exp); ok {
		return ast.NewNumberLiteral(new(big.Rat).Add(expRat, big.NewRat(1, 1)))
	}
	if bin, ok := exp.(*ast.BinaryExpr); ok && bin != nil {
		if bin.Op == ast.BinarySub && isOneLiteral(bin.Right) {
			return bin.Left
		}
	}
	return ast.NewAdd(exp, ast.NewNumberLiteral(big.NewRat(1, 1)))
}
