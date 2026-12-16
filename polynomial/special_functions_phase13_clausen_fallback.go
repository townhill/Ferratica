package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxClausenPhase13Candidates = 8

type clausenPhase13Candidate struct {
	argExpr     string
	constFactor string
	key         string
}

// tryIntegrateClausenPhase13Direct is a narrow early fast path for top-level
// log-sine family integrands. It bypasses the full tower construction and
// non-elementary search when the integrand already matches a direct Clausen
// antiderivative shape.
func tryIntegrateClausenPhase13Direct(parsed ast.Expr, originalExpr, variable string) (string, bool) {
	candidate, ok := extractDirectClausenPhase13Integrand(parsed, variable)
	if !ok {
		return "", false
	}
	argAST, errs := parser.Parse(candidate.argExpr)
	if len(errs) > 0 || argAST == nil {
		return "", false
	}
	_, slopeStr, slopeRat, ok := matchAffineSlope(argAST, variable, nil)
	if !ok || slopeStr == "" {
		return "", false
	}
	coreTerm := buildClausenPhase13CoreTerm(candidate)
	scaleStr := combineOuterAndSlope("1", big.NewRat(1, 1), slopeStr, slopeRat, 1)
	if displayCore := buildClausenPhase13DisplayCoreTerm(candidate); displayCore != coreTerm {
		display := formatSpecialTermWithScale("("+displayCore+")", scaleStr)
		display = normalizeKeptPatternResult(display)
		if display != "" && display != "0" && display != "Non-elementary integral" {
			return display, true
		}
	}
	specialTerm := formatSpecialTermWithScale("("+coreTerm+")", scaleStr)
	if strings.TrimSpace(specialTerm) == "" {
		return "", false
	}

	formatted := FinalizeOutput(specialTerm, OutputFinalizeOptions{
		Variable:                      variable,
		ApplyLegacyTrigSimplification: true,
	})
	if formatted == "" || formatted == "0" || formatted == "Non-elementary integral" {
		return "", false
	}
	return formatted, true
}

// tryClausenPhase13FallbackFromLogSineObstruction handles non-elementary
// logarithmic-trigonometric obstructions of the log-sine family via:
//
//	d/dx[(-1/2)Cl_2(2u) - u*log(2)] = u' * log(sin(u)).
func tryClausenPhase13FallbackFromLogSineObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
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
	candidates := collectClausenPhase13Candidates(parsed, variable)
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
		coreTerm := buildClausenPhase13CoreTerm(candidate)

		directTermSets := [][]string{{"(" + coreTerm + ")"}}
		if baseRaw != "" && baseRaw != "0" {
			directTermSets = append(directTermSets, []string{baseRaw, "(" + coreTerm + ")"})
		}
		for _, terms := range directTermSets {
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
				if display := formatDirectClausenPhase13Display(candidate, "1", variable); display != "" {
					return display, true
				}
				return formatted, true
			}
		}

		scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, coreTerm)
		if !ok || scale == nil || scale.IsZero() || scaleField == nil {
			continue
		}
		scaleStr := formatPhase5ConstantScale(scale, scaleField)
		specialTerm := formatSpecialTermWithScale("("+coreTerm+")", scaleStr)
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
				if display := formatDirectClausenPhase13Display(candidate, scaleStr, variable); display != "" {
					return display, true
				}
				return formatted, true
			}
		}
	}

	return "", false
}

func buildClausenPhase13CoreTerm(candidate clausenPhase13Candidate) string {
	core := "(-1/2)*Cl_2(2*(" + candidate.argExpr + "))-(" + candidate.argExpr + ")*log(2)"
	if strings.TrimSpace(candidate.constFactor) != "" && strings.TrimSpace(candidate.constFactor) != "1" {
		core += "+(" + candidate.argExpr + ")*log(" + candidate.constFactor + ")"
	}
	return core
}

func buildClausenPhase13DisplayCoreTerm(candidate clausenPhase13Candidate) string {
	arg := "(" + candidate.argExpr + ")"
	switch strings.TrimSpace(candidate.constFactor) {
	case "sqrt(2)":
		return joinSignedTerms([]string{
			"(-1/2)*Cl_2(2*" + arg + ")",
			"(-1/2)*" + arg + "*log(2)",
		})
	case "2":
		return "(-1/2)*Cl_2(2*" + arg + ")"
	default:
		return buildClausenPhase13CoreTerm(candidate)
	}
}

func formatDirectClausenPhase13Display(candidate clausenPhase13Candidate, scaleStr, variable string) string {
	displayCore := buildClausenPhase13DisplayCoreTerm(candidate)
	if displayCore == buildClausenPhase13CoreTerm(candidate) {
		return ""
	}
	display := formatSpecialTermWithScale("("+displayCore+")", scaleStr)
	display = FinalizeOutput(display, OutputFinalizeOptions{
		Variable:                      variable,
		ApplyLegacyTrigSimplification: true,
	})
	if display == "" || display == "0" || display == "Non-elementary integral" {
		return ""
	}
	return display
}

func collectClausenPhase13Candidates(expr ast.Expr, variable string) []clausenPhase13Candidate {
	out := make([]clausenPhase13Candidate, 0, 4)
	seen := make(map[string]bool)

	addCandidate := func(c clausenPhase13Candidate) {
		if c.argExpr == "" {
			return
		}
		key := c.key
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, c)
	}

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxClausenPhase13Candidates {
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
				if (name == "log" || name == "ln") && n.Args[0] != nil {
					if candidate, ok := extractPhase13LogSineCandidate(n.Args[0], variable); ok {
						addCandidate(candidate)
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

func extractDirectClausenPhase13Integrand(expr ast.Expr, variable string) (clausenPhase13Candidate, bool) {
	if expr == nil {
		return clausenPhase13Candidate{}, false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryPlus {
			return extractDirectClausenPhase13Integrand(e.Expr, variable)
		}
		return clausenPhase13Candidate{}, false
	case *ast.CallExpr:
		if e.Callee == nil || len(e.Args) != 1 {
			return clausenPhase13Candidate{}, false
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		if name != "log" && name != "ln" {
			return clausenPhase13Candidate{}, false
		}
		return extractPhase13LogSineCandidate(e.Args[0], variable)
	default:
		return clausenPhase13Candidate{}, false
	}
}

func extractPhase13LogSineCandidate(expr ast.Expr, variable string) (clausenPhase13Candidate, bool) {
	if expr == nil {
		return clausenPhase13Candidate{}, false
	}

	constFactor := ""
	inner := expr
	if extractedConst, remainder, ok := extractConstantFactor(expr, variable, nil); ok && remainder != nil {
		extractedConst = strings.TrimSpace(extractedConst)
		if extractedConst != "" && extractedConst != "1" && !strings.HasPrefix(extractedConst, "-") {
			constFactor = extractedConst
			inner = remainder
		}
	}

	if sinArg, ok := extractPhase13LogSineArg(inner); ok {
		return newClausenPhase13Candidate(sinArg, constFactor, variable)
	}

	if shiftedArg, shiftedFactor, ok := extractPhase13SinPlusCosShift(inner); ok {
		return newClausenPhase13Candidate(shiftedArg, combineClausenPhase13ConstantFactors(constFactor, shiftedFactor), variable)
	}

	return clausenPhase13Candidate{}, false
}

func newClausenPhase13Candidate(arg ast.Expr, constFactor, variable string) (clausenPhase13Candidate, bool) {
	if arg == nil || !exprDependsOnVariable(arg, variable) {
		return clausenPhase13Candidate{}, false
	}
	argExpr := formatExpr(arg)
	key := ast.FormatS(arg)
	constFactor = strings.TrimSpace(constFactor)
	if constFactor != "" && constFactor != "1" {
		key += "|" + constFactor
	}
	return clausenPhase13Candidate{
		argExpr:     argExpr,
		constFactor: constFactor,
		key:         key,
	}, true
}

func combineClausenPhase13ConstantFactors(left, right string) string {
	left = strings.TrimSpace(left)
	right = strings.TrimSpace(right)
	switch {
	case left == "" || left == "1":
		return right
	case right == "" || right == "1":
		return left
	default:
		return "(" + left + ")*(" + right + ")"
	}
}

func extractPhase13SinPlusCosShift(expr ast.Expr) (ast.Expr, string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return nil, "", false
	}

	leftName, leftArg, okLeft := extractPhase13TrigArg(bin.Left)
	rightName, rightArg, okRight := extractPhase13TrigArg(bin.Right)
	if !okLeft || !okRight {
		return nil, "", false
	}

	leftRightMatch := leftName == "sin" && rightName == "cos"
	rightLeftMatch := leftName == "cos" && rightName == "sin"
	if !leftRightMatch && !rightLeftMatch {
		return nil, "", false
	}
	if ast.FormatS(leftArg) != ast.FormatS(rightArg) {
		return nil, "", false
	}

	quarterPi := ast.NewDiv(ast.NewVariable("pi"), ast.NewNumberLiteral(big.NewRat(4, 1)))
	return ast.NewAdd(leftArg, quarterPi), "sqrt(2)", true
}

func extractPhase13TrigArg(expr ast.Expr) (string, ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryPlus {
			return extractPhase13TrigArg(e.Expr)
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return "", nil, false
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		if name != "sin" && name != "cos" {
			return "", nil, false
		}
		return name, e.Args[0], true
	}
	return "", nil, false
}

func extractPhase13LogSineArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch name {
	case "sin":
		return call.Args[0], true
	case "cos":
		halfPi := ast.NewDiv(ast.NewVariable("pi"), ast.NewNumberLiteral(big.NewRat(2, 1)))
		return ast.NewSub(halfPi, call.Args[0]), true
	default:
		return nil, false
	}
}

func rewritePhase13ClausenLogForms(expr ast.Expr, variable string) ast.Expr {
	switch e := expr.(type) {
	case nil:
		return nil
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewritePhase13ClausenLogForms(e.Expr, variable)}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewritePhase13ClausenLogForms(e.Left, variable),
			Right: rewritePhase13ClausenLogForms(e.Right, variable),
		}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewritePhase13ClausenLogForms(arg, variable)
		}
		rebuilt := &ast.CallExpr{Callee: e.Callee, Args: args}
		if rebuilt.Callee == nil || len(rebuilt.Args) != 1 {
			return rebuilt
		}
		name := strings.ToLower(strings.TrimSpace(rebuilt.Callee.Name))
		if name != "log" && name != "ln" {
			return rebuilt
		}
		if rewritten, ok := rewritePhase13LogArgAsSum(rebuilt.Args[0], variable); ok {
			return rewritten
		}
		return rebuilt
	default:
		return expr
	}
}

func rewritePhase13LogArgAsSum(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}

	constFactor := ""
	inner := expr
	if extractedConst, remainder, ok := extractConstantFactor(expr, variable, nil); ok && remainder != nil {
		extractedConst = strings.TrimSpace(extractedConst)
		if extractedConst != "" && extractedConst != "1" && !strings.HasPrefix(extractedConst, "-") {
			constFactor = extractedConst
			inner = remainder
		}
	}

	if sinArg, ok := extractPhase13LogSineArg(inner); ok {
		if constFactor == "" || constFactor == "1" {
			return nil, false
		}
		constExpr, ok := parsePhase13ConstExpr(constFactor)
		if !ok {
			return nil, false
		}
		return ast.NewAdd(ast.NewLog(constExpr), ast.NewLog(ast.NewCall("sin", sinArg))), true
	}

	if shiftedArg, shiftedFactor, ok := extractPhase13SinPlusCosShift(inner); ok {
		combinedConst := combineClausenPhase13ConstantFactors(constFactor, shiftedFactor)
		constExpr, ok := parsePhase13ConstExpr(combinedConst)
		if !ok {
			return nil, false
		}
		return ast.NewAdd(ast.NewLog(constExpr), ast.NewLog(ast.NewCall("sin", shiftedArg))), true
	}

	return nil, false
}

func parsePhase13ConstExpr(expr string) (ast.Expr, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return parsed, true
}
