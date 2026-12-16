package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxSiCiPhase5Candidates = 8

type siCiPhase5Candidate struct {
	coreExpr string
	direct   bool
	key      string
}

func tryIntegrateSiCiPrimitive(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}

	funcName := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if funcName != "si" && funcName != "ci" {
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

	leading := ast.NewMul(cloneExprAST(arg), ast.NewCall(call.Callee.Name, cloneExprAST(arg)))
	var numerator ast.Expr
	switch funcName {
	case "si":
		numerator = ast.NewAdd(leading, ast.NewCall("cos", cloneExprAST(arg)))
	case "ci":
		numerator = ast.NewSub(leading, ast.NewCall("sin", cloneExprAST(arg)))
	default:
		return "", false
	}

	resultExpr := numerator
	if !isOneAST(argDeriv) {
		resultExpr = ast.NewDiv(resultExpr, cloneExprAST(argDeriv))
	}
	cleaned := normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(resultExpr)), variable)
	return ast.Format(cleaned), true
}

func isOneAST(expr ast.Expr) bool {
	num, ok := expr.(*ast.NumberLiteral)
	return ok && num != nil && num.Value != nil && num.Value.Cmp(big.NewRat(1, 1)) == 0
}

func trySiCiPhase5FallbackFromTrigObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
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
	if !hasSiCiPhase5DirectTrigger(normalized, variable) {
		return "", false
	}
	candidates := collectSiCiPhase5Candidates(normalized, variable)
	if len(candidates) == 0 {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		baseRaw = ""
	}

	for _, candidate := range candidates {
		specialTerm := candidate.coreExpr
		if !candidate.direct {
			scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, candidate.coreExpr)
			if !ok || scale == nil || scale.IsZero() || scaleField == nil {
				continue
			}
			scaleStr := formatPhase5ConstantScale(scale, scaleField)
			coreTerm := candidate.coreExpr
			if strings.ContainsAny(coreTerm, "+-") && !strings.HasPrefix(coreTerm, "(") {
				coreTerm = "(" + coreTerm + ")"
			}
			specialTerm = formatSpecialTermWithScale(coreTerm, scaleStr)
		}
		if strings.TrimSpace(specialTerm) == "" {
			continue
		}

		rawCandidates := []string{specialTerm}
		if baseRaw != "" && baseRaw != "0" {
			rawCandidates = append(rawCandidates, joinSignedTerms([]string{baseRaw, specialTerm}))
		}

		for _, candidateRaw := range rawCandidates {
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

func tryIntegrateSiCiPhase5Direct(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	integrand := formatExpr(expr)
	normalized := normalizeForVerification(expr, variable)
	if !hasSiCiPhase5DirectTrigger(normalized, variable) {
		return "", false
	}
	candidates := collectSiCiPhase5Candidates(normalized, variable)
	if len(candidates) == 0 {
		return "", false
	}

	for _, candidate := range candidates {
		specialTerm := candidate.coreExpr
		if !candidate.direct {
			scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, candidate.coreExpr)
			if !ok || scale == nil || scale.IsZero() || scaleField == nil {
				continue
			}
			scaleStr := formatPhase5ConstantScale(scale, scaleField)
			coreTerm := candidate.coreExpr
			if strings.ContainsAny(coreTerm, "+-") && !strings.HasPrefix(coreTerm, "(") {
				coreTerm = "(" + coreTerm + ")"
			}
			specialTerm = formatSpecialTermWithScale(coreTerm, scaleStr)
		}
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

func hasSiCiPhase5DirectTrigger(expr ast.Expr, variable string) bool {
	switch n := expr.(type) {
	case nil:
		return false
	case *ast.UnaryExpr:
		return hasSiCiPhase5DirectTrigger(n.Expr, variable)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryDiv {
			if _, _, ok := buildShiftedSiCiPhase5Core(n, variable); ok {
				return true
			}
			return containsSinOrCosCall(n.Left)
		}
		return hasSiCiPhase5DirectTrigger(n.Left, variable) || hasSiCiPhase5DirectTrigger(n.Right, variable)
	default:
		return false
	}
}

func containsSinOrCosCall(expr ast.Expr) bool {
	switch n := expr.(type) {
	case nil:
		return false
	case *ast.UnaryExpr:
		return containsSinOrCosCall(n.Expr)
	case *ast.BinaryExpr:
		return containsSinOrCosCall(n.Left) || containsSinOrCosCall(n.Right)
	case *ast.CallExpr:
		if n.Callee != nil {
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			if name == "sin" || name == "cos" {
				return true
			}
		}
		for _, arg := range n.Args {
			if containsSinOrCosCall(arg) {
				return true
			}
		}
	}
	return false
}

func tryIntegrateLogTimesTrigSiCi(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	coeff, trigName, trigArg, baseArg, offset, ok := matchLogTimesAffineTrig(expr, variable)
	if !ok || coeff == nil || coeff.Sign() == 0 {
		return "", false
	}

	coeffStr := formatRational(coeff)
	argStr := formatExpr(trigArg)
	baseArgStr := formatExpr(baseArg)
	offsetStr := formatRational(offset)
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}
	affineScaleStr := formatRational(affine.Scale)

	var numerator string
	switch trigName {
	case "sin":
		ibpTerm := "(-log(" + variable + ")*cos(" + argStr + "))"
		specialNumerator := "Ci(" + baseArgStr + ")"
		if offset.Sign() != 0 {
			specialNumerator = joinSignedTerms([]string{
				"cos(" + offsetStr + ")*Ci(" + baseArgStr + ")",
				"(-sin(" + offsetStr + "))*Si(" + baseArgStr + ")",
			})
		}
		numerator = joinSignedTerms([]string{ibpTerm, specialNumerator})
	case "cos":
		ibpTerm := "log(" + variable + ")*sin(" + argStr + ")"
		specialNumerator := "-Si(" + baseArgStr + ")"
		if offset.Sign() != 0 {
			specialNumerator = joinSignedTerms([]string{
				"(-cos(" + offsetStr + "))*Si(" + baseArgStr + ")",
				"(-sin(" + offsetStr + "))*Ci(" + baseArgStr + ")",
			})
		}
		numerator = joinSignedTerms([]string{ibpTerm, specialNumerator})
	default:
		return "", false
	}

	if strings.TrimSpace(numerator) == "" {
		return "", false
	}

	core := "(" + numerator + ")/(" + affineScaleStr + ")"
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return core, true
	}
	return formatSpecialTermWithScale("("+core+")", coeffStr), true
}

func matchLogTimesAffineTrig(expr ast.Expr, variable string) (*big.Rat, string, ast.Expr, ast.Expr, *big.Rat, bool) {
	coeff, factors := splitNumericCoeffFactors(expr)
	if len(factors) != 2 {
		return nil, "", nil, nil, nil, false
	}

	var trigCall *ast.CallExpr
	var trigName string
	var sawLog bool
	for _, factor := range factors {
		if isLogOfBaseVar(factor, variable) {
			sawLog = true
			continue
		}
		call, name, ok := asSinOrCosCall(factor)
		if !ok {
			return nil, "", nil, nil, nil, false
		}
		trigCall = call
		trigName = name
	}
	if !sawLog || trigCall == nil || len(trigCall.Args) != 1 {
		return nil, "", nil, nil, nil, false
	}

	argStr := formatExpr(trigCall.Args[0])
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return nil, "", nil, nil, nil, false
	}

	baseArg := ast.Expr(&ast.Symbol{Name: variable})
	scale := new(big.Rat).Set(affine.Scale)
	if scale.Cmp(big.NewRat(1, 1)) != 0 {
		baseArg = &ast.BinaryExpr{
			Op:    ast.BinaryMul,
			Left:  &ast.NumberLiteral{Value: new(big.Rat).Set(scale)},
			Right: &ast.Symbol{Name: variable},
		}
	}

	return new(big.Rat).Set(coeff), trigName, trigCall.Args[0], baseArg, affineOffsetOrZero(affine), true
}

func isLogOfBaseVar(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	return strings.EqualFold(strings.TrimSpace(call.Callee.Name), "log") && isSymbolNamed(call.Args[0], variable)
}

func collectSiCiPhase5Candidates(expr ast.Expr, variable string) []siCiPhase5Candidate {
	out := make([]siCiPhase5Candidate, 0, 4)
	seen := make(map[string]bool)

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxSiCiPhase5Candidates {
			return
		}

		switch n := node.(type) {
		case *ast.UnaryExpr:
			visit(n.Expr)
		case *ast.BinaryExpr:
			if coreExpr, key, ok := buildShiftedSiCiPhase5Core(n, variable); ok && !seen[key] {
				seen[key] = true
				out = append(out, siCiPhase5Candidate{
					coreExpr: coreExpr,
					direct:   true,
					key:      key,
				})
			}
			visit(n.Left)
			visit(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
				funcName := ""
				switch name {
				case "sin":
					funcName = "Si"
				case "cos":
					funcName = "Ci"
				}
				if funcName != "" {
					arg := n.Args[0]
					argSExpr := ast.FormatS(arg)
					key := funcName + "|" + argSExpr
					if !seen[key] {
						seen[key] = true
						out = append(out, siCiPhase5Candidate{
							coreExpr: funcName + "(" + formatExpr(arg) + ")",
							direct:   false,
							key:      key,
						})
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

func buildShiftedSiCiPhase5Core(expr ast.Expr, variable string) (string, string, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", "", false
	}

	call, trigName, ok := asSinOrCosCall(div.Left)
	if !ok || call == nil || len(call.Args) != 1 {
		return "", "", false
	}

	argExpr := strings.TrimSpace(formatExpr(call.Args[0]))
	denExpr := strings.TrimSpace(formatExpr(div.Right))
	if argExpr == "" || denExpr == "" {
		return "", "", false
	}

	if isSymbolNamed(call.Args[0], variable) {
		if offsetExpr, offsetSign, ok := extractBaseVarShiftExpr(div.Right, variable); ok {
			shiftStr := offsetExpr
			if offsetSign > 0 {
				shiftStr = negatePhase5ConstExpr(offsetExpr)
			}
			switch trigName {
			case "sin":
				core := joinSignedTerms([]string{
					"cos(" + shiftStr + ")*Si(" + denExpr + ")",
					"sin(" + shiftStr + ")*Ci(" + denExpr + ")",
				})
				return core, "shift-base|sin|" + denExpr, true
			case "cos":
				core := joinSignedTerms([]string{
					"cos(" + shiftStr + ")*Ci(" + denExpr + ")",
					"(-sin(" + shiftStr + "))*Si(" + denExpr + ")",
				})
				return core, "shift-base|cos|" + denExpr, true
			}
		}
	}

	argAffine, ok := detectAffineTrigArg(argExpr, variable)
	if !ok || argAffine == nil || argAffine.Scale == nil || argAffine.Scale.Sign() == 0 {
		return "", "", false
	}
	denAffine, ok := detectAffineTrigArg(denExpr, variable)
	if !ok || denAffine == nil || denAffine.Scale == nil || denAffine.Scale.Sign() == 0 {
		return "", "", false
	}
	if argAffine.Scale.Cmp(denAffine.Scale) != 0 {
		return "", "", false
	}

	shift := new(big.Rat).Sub(affineOffsetOrZero(argAffine), affineOffsetOrZero(denAffine))
	if shift.Sign() == 0 {
		return "", "", false
	}

	shiftStr := formatRational(shift)
	switch trigName {
	case "sin":
		core := joinSignedTerms([]string{
			"cos(" + shiftStr + ")*Si(" + denExpr + ")",
			"sin(" + shiftStr + ")*Ci(" + denExpr + ")",
		})
		return core, "shift|sin|" + argExpr + "|" + denExpr, true
	case "cos":
		core := joinSignedTerms([]string{
			"cos(" + shiftStr + ")*Ci(" + denExpr + ")",
			"(-sin(" + shiftStr + "))*Si(" + denExpr + ")",
		})
		return core, "shift|cos|" + argExpr + "|" + denExpr, true
	default:
		return "", "", false
	}
}

func extractBaseVarShiftExpr(expr ast.Expr, variable string) (string, int, bool) {
	if expr == nil || variable == "" {
		return "", 0, false
	}
	if isSymbolNamed(expr, variable) {
		return "", 0, false
	}
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return "", 0, false
	}
	switch b.Op {
	case ast.BinaryAdd:
		if isSymbolNamed(b.Left, variable) && !exprContainsSymbol(b.Right, variable) {
			return formatExpr(b.Right), 1, true
		}
		if isSymbolNamed(b.Right, variable) && !exprContainsSymbol(b.Left, variable) {
			return formatExpr(b.Left), 1, true
		}
	case ast.BinarySub:
		if isSymbolNamed(b.Left, variable) && !exprContainsSymbol(b.Right, variable) {
			return formatExpr(b.Right), -1, true
		}
	}
	return "", 0, false
}

func negatePhase5ConstExpr(expr string) string {
	expr = strings.TrimSpace(expr)
	switch expr {
	case "", "0":
		return "0"
	}
	if strings.HasPrefix(expr, "-(") && strings.HasSuffix(expr, ")") {
		return strings.TrimSuffix(strings.TrimPrefix(expr, "-("), ")")
	}
	if strings.HasPrefix(expr, "-") {
		return strings.TrimPrefix(expr, "-")
	}
	return "-(" + expr + ")"
}

func asSinOrCosCall(expr ast.Expr) (*ast.CallExpr, string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "sin" && name != "cos" {
		return nil, "", false
	}
	return call, name, true
}

func inferSiCiPhase5ConstantScale(integrand, variable, coreTerm string) (*RationalFunc, *DifferentialField, bool) {
	parsedIntegrand, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsedIntegrand == nil {
		return nil, nil, false
	}
	parsedCore, errs := parser.Parse(coreTerm)
	if len(errs) > 0 || parsedCore == nil {
		return nil, nil, false
	}

	paramSet := make(map[string]bool)
	for _, p := range extractSymbolicParams(parsedIntegrand, variable) {
		paramSet[p] = true
	}
	for _, p := range extractSymbolicParams(parsedCore, variable) {
		paramSet[p] = true
	}
	params := make([]string, 0, len(paramSet))
	for p := range paramSet {
		params = append(params, p)
	}

	fieldBuilder := NewFieldBuilderWithParams(variable, params)
	fieldBuilder.NormalizePiToPiHalf = true

	integrandRF, err := fieldBuilder.Build(normalizeForVerification(parsedIntegrand, variable))
	if err != nil || integrandRF == nil {
		return nil, nil, false
	}
	integrandRF = integrandRF.Simplify()

	coreRF, err := fieldBuilder.Build(normalizeForVerification(parsedCore, variable))
	if err != nil || coreRF == nil {
		return nil, nil, false
	}
	coreRF = coreRF.Simplify()

	fieldBuilder.Field.SyncDerivationFromExtensions()
	derivCore := fieldBuilder.Field.DerivOp.DerivRationalFunc(coreRF)
	if derivCore == nil {
		return nil, nil, false
	}
	derivCore = derivCore.Simplify()
	if normalizedDeriv, ok := rebuildNormalizedVerificationRF(fieldBuilder, derivCore, variable); ok && normalizedDeriv != nil {
		derivCore = normalizedDeriv.Simplify()
	}
	scale, ok := specialDerivativeScale(integrandRF, derivCore, fieldBuilder.Field)
	return scale, fieldBuilder.Field, ok
}

// A candidate with differential g can represent f up to a constant precisely
// when g != 0 and D(f/g) = 0. Over algebraic constants a nonzero value of
// this derivative at a regular exact specialization already disproves the
// identity. A vanishing value still requires the full field test.
//
// The scale must also be NONZERO in the field. f = 0 in the field gives the
// constant scale 0, and scale*special is then an answer whose derivative is 0,
// not f. Over an algebraic tower such an f need not be written as 0: the li
// fallback was handed the core's residual f - D(G), zero modulo y1^2 = 1 - c^2*x^2
// but written with y1^2 in it. Scale.IsZero() is a syntactic test and passed it,
// and the fallback printed R(x)*li(u) with R zero modulo the relation
// (Ferratica-vw8l4). The zero test is therefore made in the field.
func specialDerivativeScale(f, g *RationalFunc, field *DifferentialField) (*RationalFunc, bool) {
	if f == nil || g == nil || IsZeroInField(g, field) {
		return nil, false
	}
	scale := f.Div(g)
	if !IsConstantUnderFieldDerivation(scale, field) {
		return nil, false
	}
	if IsZeroInField(scale, field) {
		return nil, false
	}
	return scale, true
}

func rebuildNormalizedVerificationRF(builder *FieldBuilder, rf *RationalFunc, variable string) (*RationalFunc, bool) {
	if builder == nil || rf == nil {
		return nil, false
	}
	exprStr := builder.FormatWithSubstitution(rf.String())
	parsed, errs := parser.Parse(exprStr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	parsed = normalizeForVerification(parsed, variable)
	if tooLarge, _ := verificationASTFieldBuildTooLarge(parsed, variable); tooLarge {
		return nil, false
	}
	if verificationExistingTowerRebuildTooLarge(builder.Field, astNodeCount(parsed)) {
		return nil, false
	}
	rebuilt, err := builder.Build(parsed)
	if err != nil || rebuilt == nil {
		return nil, false
	}
	return rebuilt.Simplify(), true
}

func verificationExistingTowerRebuildTooLarge(field *DifferentialField, nodes int) bool {
	if field == nil || nodes <= 0 {
		return false
	}
	degree, primitiveCalls := 1, 0
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		if ext.Type == ExtensionAlgebraic {
			d := 2
			if ext.MinimalPoly != nil && ext.MinimalPoly.Degree() > 1 {
				d = ext.MinimalPoly.Degree()
			}
			degree = verificationSaturatingMul(degree, d, verificationFieldBuildWorkMax+1)
			continue
		}
		switch ext.Type {
		case ExtensionLog, ExtensionPrimitive, ExtensionArctan, ExtensionArcsin,
			ExtensionArccos, ExtensionArcsec, ExtensionArccsc, ExtensionArccot:
			primitiveCalls++
		}
	}
	work := verificationSaturatingMul(nodes, degree, verificationFieldBuildWorkMax+1)
	work = verificationSaturatingMul(work, primitiveCalls+1, verificationFieldBuildWorkMax+1)
	return degree > 1 && work > verificationFieldBuildWorkMax
}

func formatPhase5ConstantScale(scale *RationalFunc, field *DifferentialField) string {
	if scale == nil {
		return ""
	}
	scale = scale.Simplify()
	one := NewRationalOne()
	minusOne := NewRationalConst(big.NewRat(-1, 1))

	if IsZeroInField(scale.Sub(one).Simplify(), field) {
		return "1"
	}
	if IsZeroInField(scale.Sub(minusOne).Simplify(), field) {
		return "-1"
	}
	return scale.String()
}
