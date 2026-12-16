package polynomial

import (
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxLiPhase15Candidates = 8

func tryLiPhase15FallbackFromLogIntegralObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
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
	candidates := collectLiPhase15Candidates(normalized, variable)
	if len(candidates) == 0 {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		baseRaw = ""
	}

	// Work in the input tower. D(li(u)) = Du/log(u) needs no generator
	// for li(u) itself. The target and the rational-part residual are the
	// same for every candidate.
	f, err := builder.Build(normalized)
	if err != nil || f == nil {
		return "", false
	}
	var residual *RationalFunc
	if result.RationalPartNum != nil && !result.RationalPartNum.IsZero() {
		den := result.RationalPartDen
		if den == nil {
			den = NewPolyOverFieldConst(rationalOne)
		}
		if g, err := polyOverFieldFracToRationalFuncMultivariate(result.RationalPartNum, den); err == nil && g != nil {
			if dg := builder.Field.DerivOp.DerivRationalFunc(g); dg != nil && !IsZeroInField(dg, builder.Field) {
				residual = f.Sub(dg)
			}
		}
	}
	for _, coreExpr := range candidates {
		parsedCore, err := parseStandaloneExpr(coreExpr)
		call, ok := parsedCore.(*ast.CallExpr)
		if err != nil || !ok || len(call.Args) != 1 {
			continue
		}
		u, err := builder.Build(call.Args[0])
		if err != nil {
			continue
		}
		duLi, err := builder.liDerivative(call.Args[0], u)
		if err != nil {
			continue
		}
		// specialDerivativeScale proves scale constant and nonzero in the field. Where the scale came
		// from decides the antiderivative (Ferratica-vw8l4): scale*D(li(u)) = f gives
		// scale*li(u) alone, while scale*D(li(u)) = f - D(G) gives G + scale*li(u) and never the li
		// term alone. Offering the other form as a second candidate only shipped a wrong answer when
		// its verification was skipped.
		scale, ok := specialDerivativeScale(f, duLi, builder.Field)
		fromResidual := false
		if !ok {
			scale, ok = specialDerivativeScale(residual, duLi, builder.Field)
			fromResidual = ok
			if ok && (baseRaw == "" || baseRaw == "0") {
				// G has no printed form to add the li term to.
				ok = false
			}
			if !ok {
				if isLiPhase15BaseVariableCandidate(coreExpr, variable) {
					if mixed, ok := tryLiPhase15FallbackWithElementaryResidual(integrand, variable, coreExpr, builder, result, trigRational, parsed, f, duLi); ok {
						return mixed, true
					}
				}
				continue
			}
		}

		scaleStr := builder.FormatWithSubstitution(formatPhase5ConstantScale(scale, builder.Field))
		coreTerm := coreExpr
		if strings.ContainsAny(coreTerm, "+-") && !strings.HasPrefix(coreTerm, "(") {
			coreTerm = "(" + coreTerm + ")"
		}
		specialTerm := formatSpecialTermWithScale(coreTerm, scaleStr)
		if strings.TrimSpace(specialTerm) == "" {
			continue
		}

		rawCandidates := []string{specialTerm}
		if fromResidual {
			rawCandidates = []string{joinSignedTerms([]string{baseRaw, specialTerm})}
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

		if isLiPhase15BaseVariableCandidate(coreExpr, variable) {
			if mixed, ok := tryLiPhase15FallbackWithElementaryResidual(integrand, variable, coreExpr, builder, result, trigRational, parsed, f, duLi); ok {
				return mixed, true
			}
		}
	}

	return "", false
}

func isLiPhase15BaseVariableCandidate(coreTerm, variable string) bool {
	parsed, errs := parser.Parse(strings.TrimSpace(coreTerm))
	if len(errs) > 0 || parsed == nil {
		return false
	}
	call, ok := parsed.(*ast.CallExpr)
	return ok && isLogIntegralCall(call) && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable)
}

func isLogIntegralCall(call *ast.CallExpr) bool {
	if call == nil || call.Callee == nil {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	return name == "li"
}

func tryLiPhase15FallbackWithElementaryResidual(integrand, variable, coreTerm string, builder *FieldBuilder, result *IntegrationResult, trigRational string, parsedIntegrand ast.Expr, f, dCore *RationalFunc) (string, bool) {
	residual := f.Sub(dCore)

	terms := []string{coreTerm}
	if !IsZeroInField(residual, builder.Field) {
		residualAST := rationalFuncToStandaloneAST(residual, builder, variable)
		residualText := strings.TrimSpace(formatExpr(residualAST))
		if residualText == "" || residualText == "0" {
			return "", false
		}
		residualParsed, residualErrs := parser.Parse(residualText)
		if len(residualErrs) > 0 || residualParsed == nil {
			return "", false
		}
		// Residual recursion is a reduction step, not an unrestricted second
		// integration attempt. Requiring a strict decrease in symbolic function
		// applications gives a well-founded measure on the recursion: every nested
		// Li residual has smaller nonnegative complexity, so this path terminates.
		// It also rejects unrelated candidates such as li(x) inside
		// asin(log(x))*log(asin(x)), whose subtraction retains all original calls
		// and adds 1/log(x).
		if !liPhase15ResidualMakesStructuralProgress(parsedIntegrand, residualParsed) {
			return "", false
		}
		residualAnti, err := integrateStringSentinel(residualText, variable)
		if err != nil {
			return "", false
		}
		residualAnti = strings.TrimSpace(residualAnti)
		if residualAnti == "" || residualAnti == "Non-elementary integral" || containsExposedInternalVar(residualAnti, variable) {
			return "", false
		}
		terms = append(terms, residualAnti)
	}

	formatted := FinalizeOutput(joinSignedTerms(terms), OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		VarSubstitutions:              result.VarSubstitutions,
		TrigArg:                       result.TrigArg,
		TrigRational:                  trigRational,
		ApplyLegacyTrigSimplification: true,
	})
	if formatted == "" || formatted == "0" || formatted == "Non-elementary integral" || containsExposedInternalVar(formatted, variable) {
		return "", false
	}
	ver := VerifyByDifferentiation(integrand, formatted, variable)
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if !ver.AcceptsUncertified() {
		return "", false
	}
	return formatted, true
}

func liPhase15ResidualMakesStructuralProgress(integrand, residual ast.Expr) bool {
	return countSymbolicFunctionCalls(residual) < countSymbolicFunctionCalls(integrand)
}

func countSymbolicFunctionCalls(expr ast.Expr) int {
	if expr == nil {
		return 0
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return countSymbolicFunctionCalls(n.Expr)
	case *ast.BinaryExpr:
		return countSymbolicFunctionCalls(n.Left) + countSymbolicFunctionCalls(n.Right)
	case *ast.CallExpr:
		count := 1
		for _, arg := range n.Args {
			count += countSymbolicFunctionCalls(arg)
		}
		return count
	default:
		return 0
	}
}

func collectLiPhase15Candidates(expr ast.Expr, variable string) []string {
	out := make([]string, 0, 4)
	seen := make(map[string]bool)

	add := func(core string) {
		core = strings.TrimSpace(core)
		if core == "" || seen[core] || len(out) >= maxLiPhase15Candidates {
			return
		}
		seen[core] = true
		out = append(out, core)
	}

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxLiPhase15Candidates {
			return
		}

		if core, ok := liPhase15DivisionCandidate(node, variable); ok {
			add(core)
		}

		switch n := node.(type) {
		case *ast.UnaryExpr:
			visit(n.Expr)
		case *ast.BinaryExpr:
			visit(n.Left)
			visit(n.Right)
		case *ast.CallExpr:
			if isLogCall(n) {
				arg := n.Args[0]
				add("li(" + formatExpr(arg) + ")")
				if base, exp, ok := extractPositiveIntegerPower(arg); ok && exp > 1 {
					add("li(" + formatExpr(base) + ")")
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

func liPhase15DivisionCandidate(expr ast.Expr, variable string) (string, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", false
	}
	logCall, ok := div.Right.(*ast.CallExpr)
	if !ok || !isLogCall(logCall) {
		return "", false
	}
	if len(logCall.Args) != 1 {
		return "", false
	}
	if !isSymbolNamed(logCall.Args[0], variable) {
		return "", false
	}

	power, ok := monomialBaseVarPower(div.Left, variable)
	if !ok || power < 1 {
		return "", false
	}
	return "li(" + variable + "^" + strconv.Itoa(power+1) + ")", true
}

func isLogCall(call *ast.CallExpr) bool {
	return call != nil && call.Callee != nil && len(call.Args) == 1 &&
		strings.EqualFold(strings.TrimSpace(call.Callee.Name), "log")
}

func extractPositiveIntegerPower(expr ast.Expr) (ast.Expr, int, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, 0, false
	}
	n, ok := integerLiteralValue(pow.Right)
	if !ok || n <= 0 {
		return nil, 0, false
	}
	return pow.Left, n, true
}

func integerLiteralValue(expr ast.Expr) (int, bool) {
	num, ok := expr.(*ast.NumberLiteral)
	if !ok || num == nil || num.Value == nil || !num.Value.IsInt() {
		return 0, false
	}
	if !num.Value.Num().IsInt64() {
		return 0, false
	}
	return int(num.Value.Num().Int64()), true
}

func monomialBaseVarPower(expr ast.Expr, variable string) (int, bool) {
	switch n := expr.(type) {
	case *ast.Symbol:
		if n != nil && n.Name == variable {
			return 1, true
		}
	case *ast.UnaryExpr:
		return monomialBaseVarPower(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryPow:
			if !isSymbolNamed(n.Left, variable) {
				return 0, false
			}
			power, ok := integerLiteralValue(n.Right)
			if !ok || power < 1 {
				return 0, false
			}
			return power, true
		case ast.BinaryMul:
			if !exprContainsSymbol(n.Left, variable) {
				return monomialBaseVarPower(n.Right, variable)
			}
			if !exprContainsSymbol(n.Right, variable) {
				return monomialBaseVarPower(n.Left, variable)
			}
		}
	}
	return 0, false
}
