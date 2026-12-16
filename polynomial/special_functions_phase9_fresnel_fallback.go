package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxFresnelPhase9Candidates = 8

type fresnelPhase9Candidate struct {
	funcName string
	baseKey  string
	baseExpr string
	argExpr  string
	key      string
}

func tryIntegrateFresnelPrimitive(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}

	funcName := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if funcName != "fresnelc" && funcName != "fresnels" {
		return "", false
	}

	arg := normalizeStandaloneExpr(cloneExprAST(call.Args[0]), variable)
	if arg == nil || !exprDependsOnVariable(arg, variable) {
		return "", false
	}

	argDeriv, err := differentiateStandaloneRealAST(arg, variable)
	if err != nil || argDeriv == nil {
		return "", false
	}
	argDeriv = normalizeStandaloneExpr(rewriteNeutralElements(argDeriv), variable)
	if exprDependsOnVariable(argDeriv, variable) {
		return "", false
	}

	params := extractSymbolicParams(expr, variable)
	builder := NewFieldBuilderWithParams(variable, params)
	argDerivRF, err := builder.Build(normalizeForVerification(cloneExprAST(argDeriv), variable))
	if err != nil || argDerivRF == nil || argDerivRF.Simplify().IsZero() {
		return "", false
	}

	phase := ast.NewMul(
		ast.NewDiv(&ast.Symbol{Name: "pi"}, ast.NewNumberLiteral(big.NewRat(2, 1))),
		ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1))),
	)
	leading := ast.NewMul(cloneExprAST(arg), ast.NewCall(call.Callee.Name, cloneExprAST(arg)))

	var numerator ast.Expr
	switch funcName {
	case "fresnelc":
		numerator = ast.NewSub(leading, ast.NewDiv(ast.NewCall("sin", phase), &ast.Symbol{Name: "pi"}))
	case "fresnels":
		numerator = ast.NewAdd(leading, ast.NewDiv(ast.NewCall("cos", phase), &ast.Symbol{Name: "pi"}))
	default:
		return "", false
	}

	resultExpr := numerator
	if !argDerivRF.IsOne() {
		resultExpr = ast.NewDiv(resultExpr, cloneExprAST(argDeriv))
	}
	cleaned := normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(resultExpr)), variable)
	return ast.Format(cleaned), true
}

func tryFresnelPhase9FallbackFromTrigSquareObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
	if result == nil || result.IsElementary {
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
	candidates := collectFresnelPhase9Candidates(normalized, variable)
	if len(candidates) == 0 {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		return "", false
	}

	for _, candidate := range candidates {
		coeff, coeffField, ok := extractFresnelTrigSquareMultiplier(normalized, candidate, variable)
		if !ok || coeff == nil || coeff.IsZero() || coeffField == nil {
			continue
		}
		coeffScaleStr := formatPhase5ConstantScale(coeff, coeffField)

		dBase, dBaseField, ok := inferConstantDerivativeForExpr(candidate.baseExpr, variable)
		if !ok || dBase == nil || dBase.IsZero() || dBaseField == nil {
			continue
		}

		combinedScale := divideScaleByDerivative(coeffScaleStr, dBase, dBaseField)
		if strings.TrimSpace(combinedScale) == "" {
			continue
		}

		coreBaseTerm := candidate.funcName + "(" + candidate.argExpr + ")"
		// Standard Fresnel definitions require the canonical prefactor sqrt(pi/2).
		// Keep it in the core term so inferred residual scaling remains simple.
		coreTerm := formatSpecialTermWithScale(coreBaseTerm, "sqrt(pi/2)")
		specialTerm := formatSpecialTermWithScale(coreTerm, combinedScale)
		if strings.TrimSpace(specialTerm) == "" {
			continue
		}

		terms := make([]string, 0, 2)
		if baseRaw != "" && baseRaw != "0" {
			terms = append(terms, baseRaw)
		}
		terms = append(terms, specialTerm)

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

	return "", false
}

func verifyFresnelByTheorem(integrandExpr, integralExpr ast.Expr, variable string) *VerificationResult {
	call, constFactors, ok := extractFresnelIntegralForm(integralExpr, variable)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil
	}
	baseArg, ok := extractStandardFresnelBase(call.Args[0])
	if !ok || baseArg == nil {
		return nil
	}
	baseDeriv, err := differentiateStandaloneRealAST(baseArg, variable)
	if err != nil || baseDeriv == nil {
		return nil
	}

	funcName := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	var trigCall ast.Expr
	switch funcName {
	case "fresnels":
		trigCall = ast.NewCall("sin", ast.NewPower(cloneExprAST(baseArg), ast.NewNumberLiteral(big.NewRat(2, 1))))
	case "fresnelc":
		trigCall = ast.NewCall("cos", ast.NewPower(cloneExprAST(baseArg), ast.NewNumberLiteral(big.NewRat(2, 1))))
	default:
		return nil
	}

	normalizedPrefactor := ast.NewCall("sqrt", ast.NewDiv(&ast.Symbol{Name: "pi"}, ast.NewNumberLiteral(big.NewRat(2, 1))))
	var scaleExpr ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	if len(constFactors) > 0 {
		scaleExpr = ast.NewDiv(buildMulFromFactors(constFactors), normalizedPrefactor)
	}

	expectedFactors := []ast.Expr{scaleExpr, trigCall, baseDeriv}
	expected := buildMulFromFactors(expectedFactors)
	if expected == nil {
		return nil
	}

	paramSet := make(map[string]bool)
	for _, param := range extractSymbolicParams(integrandExpr, variable) {
		paramSet[param] = true
	}
	for _, param := range extractSymbolicParams(expected, variable) {
		paramSet[param] = true
	}
	params := make([]string, 0, len(paramSet))
	for param := range paramSet {
		params = append(params, param)
	}

	builder := NewFieldBuilderWithParams(variable, params)
	builder.NormalizePiToPiHalf = true
	actualRF, err := builder.Build(normalizeForVerification(integrandExpr, variable))
	if err != nil || actualRF == nil {
		return nil
	}
	expectedRF, err := builder.Build(normalizeForVerification(expected, variable))
	if err != nil || expectedRF == nil {
		return nil
	}

	actualRF = builder.simplifyDependentRadicals(actualRF).Simplify()
	expectedRF = builder.simplifyDependentRadicals(expectedRF).Simplify()
	builder.Field.SyncDerivationFromExtensions()
	if IsZeroInField(actualRF.Sub(expectedRF), builder.Field) {
		return newVerified("✓ verified: matched Fresnel derivative theorem")
	}
	return nil
}

func extractStandardFresnelBase(arg ast.Expr) (ast.Expr, bool) {
	switch n := arg.(type) {
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryMul {
			return nil, false
		}
		if isSqrtTwoOverPiFactor(n.Left) {
			return n.Right, true
		}
		if isSqrtTwoOverPiFactor(n.Right) {
			return n.Left, true
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryPlus {
			return extractStandardFresnelBase(n.Expr)
		}
	}
	return nil, false
}

func isSqrtTwoOverPiFactor(expr ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(strings.TrimSpace(call.Callee.Name), "sqrt") {
		return false
	}
	div, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return false
	}
	left, ok := div.Left.(*ast.NumberLiteral)
	if !ok || left == nil || left.Value == nil || left.Value.Cmp(big.NewRat(2, 1)) != 0 {
		return false
	}
	right, ok := div.Right.(*ast.Symbol)
	return ok && right != nil && right.Name == "pi"
}

func extractFresnelIntegralForm(expr ast.Expr, variable string) (*ast.CallExpr, []ast.Expr, bool) {
	factors := flattenMulFactors(expr)
	if len(factors) == 0 {
		return nil, nil, false
	}

	var fresnelCall *ast.CallExpr
	constFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		call, ok := factor.(*ast.CallExpr)
		if ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
			name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
			if name == "fresnels" || name == "fresnelc" {
				if fresnelCall != nil {
					return nil, nil, false
				}
				fresnelCall = call
				continue
			}
		}
		if !isConstantWrtVar(factor, variable) {
			return nil, nil, false
		}
		constFactors = append(constFactors, factor)
	}
	if fresnelCall == nil {
		return nil, nil, false
	}
	return fresnelCall, constFactors, true
}

func collectFresnelPhase9Candidates(expr ast.Expr, variable string) []fresnelPhase9Candidate {
	out := make([]fresnelPhase9Candidate, 0, 4)
	seen := make(map[string]bool)

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxFresnelPhase9Candidates {
			return
		}

		switch n := node.(type) {
		case *ast.UnaryExpr:
			visit(n.Expr)
		case *ast.BinaryExpr:
			visit(n.Left)
			visit(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
				funcName := ""
				switch name {
				case "sin":
					funcName = "FresnelS"
				case "cos":
					funcName = "FresnelC"
				}
				if funcName != "" {
					if fresnelArg, ok := extractFresnelSquareBase(n.Args[0], variable); ok {
						scaledArgExpr := formatStandardFresnelArgExpr(fresnelArg)
						if strings.TrimSpace(scaledArgExpr) != "" {
							key := funcName + "|" + scaledArgExpr
							if !seen[key] {
								seen[key] = true
								out = append(out, fresnelPhase9Candidate{
									funcName: funcName,
									baseKey:  ast.FormatS(fresnelArg),
									baseExpr: formatExpr(fresnelArg),
									argExpr:  scaledArgExpr,
									key:      key,
								})
							}
						}
					}
				}
			}
			for _, arg := range n.Args {
				visit(arg)
			}
		}
	}

	visit(expr)
	return out
}

func extractFresnelSquareBase(expr ast.Expr, variable string) (ast.Expr, bool) {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus {
			return extractFresnelSquareBase(n.Expr, variable)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryPow:
			if isFresnelSquareExponent(n.Right) && exprDependsOnVariable(n.Left, variable) {
				return n.Left, true
			}
		case ast.BinaryMul:
			if ast.FormatS(n.Left) == ast.FormatS(n.Right) && exprDependsOnVariable(n.Left, variable) {
				return n.Left, true
			}
		}
	}
	return nil, false
}

func isFresnelSquareExponent(expr ast.Expr) bool {
	lit, ok := expr.(*ast.NumberLiteral)
	if !ok || lit == nil || lit.Value == nil {
		return false
	}
	return lit.Value.Cmp(big.NewRat(2, 1)) == 0
}

func formatStandardFresnelArgExpr(base ast.Expr) string {
	if base == nil {
		return ""
	}
	// Standard Fresnel normalization:
	// d/dx FresnelS(u) = sin(pi*u^2/2)u', d/dx FresnelC(u) = cos(pi*u^2/2)u'
	// Hence sin(v^2), cos(v^2) map to Fresnel*(sqrt(2/pi)*v) with a scalar factor.
	scaled := ast.NewMul(
		ast.NewCall("sqrt", ast.NewDiv(ast.NewNumberLiteral(big.NewRat(2, 1)), &ast.Symbol{Name: "pi"})),
		base,
	)
	return formatExpr(scaled)
}

func inferConstantDerivativeForExpr(expr, variable string) (*RationalFunc, *DifferentialField, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, nil, false
	}

	paramSet := make(map[string]bool)
	for _, p := range extractSymbolicParams(parsed, variable) {
		paramSet[p] = true
	}
	params := make([]string, 0, len(paramSet))
	for p := range paramSet {
		params = append(params, p)
	}

	fieldBuilder := NewFieldBuilderWithParams(variable, params)
	fieldBuilder.NormalizePiToPiHalf = true

	baseRF, err := fieldBuilder.Build(normalizeForVerification(parsed, variable))
	if err != nil || baseRF == nil {
		return nil, nil, false
	}

	fieldBuilder.Field.SyncDerivationFromExtensions()
	dBase := fieldBuilder.Field.DerivOp.DerivRationalFunc(baseRF)
	if dBase == nil {
		return nil, nil, false
	}
	dBase = dBase.Simplify()
	if dBase.IsZero() || !fieldBuilder.Field.IsInConstantField(dBase) {
		return nil, nil, false
	}
	return dBase, fieldBuilder.Field, true
}

func extractFresnelTrigSquareMultiplier(normalized ast.Expr, candidate fresnelPhase9Candidate, variable string) (*RationalFunc, *DifferentialField, bool) {
	coeffExpr, ok := splitConstantTimesFresnelTrig(normalized, candidate, variable)
	if !ok || coeffExpr == nil {
		return nil, nil, false
	}

	paramSet := make(map[string]bool)
	for _, p := range extractSymbolicParams(coeffExpr, variable) {
		paramSet[p] = true
	}
	params := make([]string, 0, len(paramSet))
	for p := range paramSet {
		params = append(params, p)
	}

	fieldBuilder := NewFieldBuilderWithParams(variable, params)
	fieldBuilder.NormalizePiToPiHalf = true
	coeffRF, err := fieldBuilder.Build(normalizeForVerification(coeffExpr, variable))
	if err != nil || coeffRF == nil {
		return nil, nil, false
	}
	coeffRF = coeffRF.Simplify()
	if coeffRF.IsZero() || !fieldBuilder.Field.IsInConstantField(coeffRF) {
		return nil, nil, false
	}
	return coeffRF, fieldBuilder.Field, true
}

func splitConstantTimesFresnelTrig(node ast.Expr, candidate fresnelPhase9Candidate, variable string) (ast.Expr, bool) {
	if node == nil {
		return nil, false
	}
	if isFresnelTrigCallForCandidate(node, candidate, variable) {
		return ast.NewNumberLiteral(big.NewRat(1, 1)), true
	}

	switch n := node.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus {
			coeff, ok := splitConstantTimesFresnelTrig(n.Expr, candidate, variable)
			if !ok || coeff == nil {
				return nil, false
			}
			if n.Op == ast.UnaryMinus {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: coeff}, true
			}
			return coeff, true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			if coeffLeft, ok := splitConstantTimesFresnelTrig(n.Left, candidate, variable); ok && !exprDependsOnVariable(n.Right, variable) {
				return ast.NewMul(coeffLeft, n.Right), true
			}
			if coeffRight, ok := splitConstantTimesFresnelTrig(n.Right, candidate, variable); ok && !exprDependsOnVariable(n.Left, variable) {
				return ast.NewMul(n.Left, coeffRight), true
			}
		}
	}

	return nil, false
}

func isFresnelTrigCallForCandidate(node ast.Expr, candidate fresnelPhase9Candidate, variable string) bool {
	call, ok := node.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch candidate.funcName {
	case "FresnelS":
		if name != "sin" {
			return false
		}
	case "FresnelC":
		if name != "cos" {
			return false
		}
	default:
		return false
	}

	base, ok := extractFresnelSquareBase(call.Args[0], variable)
	if !ok || base == nil {
		return false
	}
	return ast.FormatS(base) == candidate.baseKey
}

func divideScaleByDerivative(scaleStr string, dBase *RationalFunc, dBaseField *DifferentialField) string {
	scaleStr = strings.TrimSpace(scaleStr)
	if scaleStr == "" || dBase == nil || dBaseField == nil {
		return ""
	}
	one := NewRationalOne()
	minusOne := NewRationalConst(big.NewRat(-1, 1))
	if IsZeroInField(dBase.Sub(one).Simplify(), dBaseField) {
		return scaleStr
	}
	if IsZeroInField(dBase.Sub(minusOne).Simplify(), dBaseField) {
		switch scaleStr {
		case "1":
			return "-1"
		case "-1":
			return "1"
		default:
			return "-(" + scaleStr + ")"
		}
	}
	dBaseStr := dBase.String()
	switch scaleStr {
	case "1":
		return "1/(" + dBaseStr + ")"
	case "-1":
		return "-1/(" + dBaseStr + ")"
	default:
		return "(" + scaleStr + ")/(" + dBaseStr + ")"
	}
}

func tryIntegrateTrigLinearOverSqrtLinear(expr ast.Expr, variable string) (string, bool) {
	factors := flattenMulFactors(expr)
	if len(factors) == 0 {
		return "", false
	}

	var trigCall *ast.CallExpr
	var sqrtPow *ast.BinaryExpr
	constFactors := make([]ast.Expr, 0)

	for _, factor := range factors {
		if factor == nil {
			continue
		}
		if call, ok := factor.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
			name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
			if name == "sin" || name == "cos" {
				if trigCall != nil {
					return "", false
				}
				trigCall = call
				continue
			}
		}
		if bin, ok := factor.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryPow {
			if exp, ok := evalNumericRationalConstant(bin.Right); ok && exp != nil {
				if exp.Cmp(big.NewRat(-1, 2)) == 0 {
					if sqrtPow != nil {
						return "", false
					}
					sqrtPow = bin
					continue
				}
			}
		}
		if exprDependsOnVariable(factor, variable) {
			return "", false
		}
		constFactors = append(constFactors, factor)
	}

	if trigCall == nil || sqrtPow == nil {
		return "", false
	}

	trigArg := trigCall.Args[0]
	trigName := strings.ToLower(strings.TrimSpace(trigCall.Callee.Name))

	b, a, ok1 := matchLinearArg(trigArg, variable)
	if !ok1 {
		return "", false
	}

	sqrtArg := sqrtPow.Left
	d, c, ok2 := matchLinearArg(sqrtArg, variable)
	if !ok2 {
		return "", false
	}

	if d.Sign() == 0 {
		return "", false
	}

	if a.Sign() <= 0 || c.Sign() <= 0 {
		return "", false
	}

	twoAOverC := new(big.Rat).Mul(big.NewRat(2, 1), a)
	twoAOverC.Quo(twoAOverC, c)
	twoAOverCStr := formatRational(twoAOverC)

	fresnelArgStr := "sqrt(" + twoAOverCStr + "/pi)*sqrt(" + formatExpr(sqrtArg) + ")"

	adOverC := new(big.Rat).Mul(a, d)
	adOverC.Quo(adOverC, c)
	phi := new(big.Rat).Sub(b, adOverC)

	var cosPhiStr, sinPhiStr string
	var cosSign, sinSign int
	cosSign = 1
	sinSign = 1

	if phi.Sign() == 0 {
		cosPhiStr = "1"
		sinPhiStr = "0"
	} else {
		absPhi := new(big.Rat).Abs(phi)
		absPhiStr := formatRational(absPhi)
		cosPhiStr = "cos(" + absPhiStr + ")"
		if phi.Sign() < 0 {
			sinPhiStr = "sin(" + absPhiStr + ")"
			sinSign = -1
		} else {
			sinPhiStr = "sin(" + absPhiStr + ")"
			sinSign = 1
		}
	}

	ac := new(big.Rat).Mul(a, c)
	twoOverAC := new(big.Rat).Quo(big.NewRat(2, 1), ac)
	twoOverACStr := formatRational(twoOverAC)
	prefactorStr := "sqrt(" + twoOverACStr + "*pi)"

	var finalStr string
	if trigName == "sin" {
		t1 := formatSortedTerm([]string{cosPhiStr, "FresnelS(" + fresnelArgStr + ")", prefactorStr}, cosSign)
		t2 := formatSortedTerm([]string{sinPhiStr, "FresnelC(" + fresnelArgStr + ")", prefactorStr}, sinSign)
		finalStr = combineTerms(t1, t2)
	} else {
		t1 := formatSortedTerm([]string{cosPhiStr, "FresnelC(" + fresnelArgStr + ")", prefactorStr}, cosSign)
		t2 := formatSortedTerm([]string{sinPhiStr, "FresnelS(" + fresnelArgStr + ")", prefactorStr}, -sinSign)
		finalStr = combineTerms(t1, t2)
	}

	if len(constFactors) > 0 {
		constStr := ast.Format(buildMulFromFactors(constFactors))
		finalStr = "(" + finalStr + ")*(" + constStr + ")"
	}

	finalStr = strings.ReplaceAll(finalStr, " ", "")
	return finalStr, true
}

func matchLinearArg(expr ast.Expr, variable string) (a, b *big.Rat, ok bool) {
	if expr == nil {
		return nil, nil, false
	}
	if isSymbolNamed(expr, variable) {
		return big.NewRat(0, 1), big.NewRat(1, 1), true
	}
	if constTerm, coeffTerm, exponent, matched := matchAffineConstPlusConstTimesVarPower(expr, variable); matched {
		if exponent.Cmp(big.NewRat(1, 1)) == 0 {
			return constTerm, coeffTerm, true
		}
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		if c, ok := evalNumericRationalConstant(bin.Left); ok {
			if isSymbolNamed(bin.Right, variable) {
				return big.NewRat(0, 1), c, true
			}
		}
		if c, ok := evalNumericRationalConstant(bin.Right); ok {
			if isSymbolNamed(bin.Left, variable) {
				return big.NewRat(0, 1), c, true
			}
		}
	}
	if un, ok := expr.(*ast.UnaryExpr); ok && un != nil && un.Op == ast.UnaryMinus {
		if isSymbolNamed(un.Expr, variable) {
			return big.NewRat(0, 1), big.NewRat(-1, 1), true
		}
		if bin, ok := un.Expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
			if c, ok := evalNumericRationalConstant(bin.Left); ok {
				if isSymbolNamed(bin.Right, variable) {
					return big.NewRat(0, 1), new(big.Rat).Neg(c), true
				}
			}
			if c, ok := evalNumericRationalConstant(bin.Right); ok {
				if isSymbolNamed(bin.Left, variable) {
					return big.NewRat(0, 1), new(big.Rat).Neg(c), true
				}
			}
		}
	}
	return nil, nil, false
}

func formatSortedTerm(factors []string, sign int) string {
	nonOne := make([]string, 0)
	for _, f := range factors {
		if f != "1" && f != "0" && f != "" {
			nonOne = append(nonOne, f)
		}
	}
	if len(nonOne) == 0 {
		if sign < 0 {
			return "-1"
		}
		return "1"
	}
	sort.Slice(nonOne, func(i, j int) bool {
		return strings.ToLower(nonOne[i]) < strings.ToLower(nonOne[j])
	})
	joined := strings.Join(nonOne, "*")
	if sign < 0 {
		return "-" + joined
	}
	return joined
}

func combineTerms(t1, t2 string) string {
	if t1 == "0" || t1 == "" {
		return t2
	}
	if t2 == "0" || t2 == "" {
		return t1
	}
	if strings.HasPrefix(t2, "-") {
		return t1 + t2
	}
	return t1 + "+" + t2
}
