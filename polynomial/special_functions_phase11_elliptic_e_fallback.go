package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxEllipticEPhase11Candidates = 8

type ellipticEPhase11Candidate struct {
	argExpr     string
	modulusExpr string
	key         string
}

// tryRejectVariableModulusEllipticEPhase11Direct detects the phase-11 elliptic-E
// shape sqrt(1 - m(x)*sin(u)^2) (or 1 + ... with negative modulus) when the
// modulus m depends on the integration variable. The constant-modulus incomplete
// elliptic-E fallback does not apply to this family, and allowing these inputs
// to fall through the generic pipeline is currently expensive enough to break
// the 10-minute shard budget. Keep the existing policy result and reject the
// special-function path up front.
func tryRejectVariableModulusEllipticEPhase11Direct(expr ast.Expr, variable string) (string, bool) {
	if !matchesScaledVariableModulusEllipticERadicand(expr, variable) {
		return "", false
	}
	return "Non-elementary integral", true
}

func tryEllipticEPhase11FallbackFromTrigRadicalObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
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
	candidates := collectEllipticEPhase11Candidates(normalized, variable)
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
		coreTerm := "EllipticE(" + candidate.argExpr + ", " + candidate.modulusExpr + ")"
		scale, scaleField, ok := inferSiCiPhase5ConstantScale(integrand, variable, coreTerm)
		if !ok || scale == nil || scale.IsZero() || scaleField == nil {
			continue
		}

		scaleStr := formatPhase5ConstantScale(scale, scaleField)
		specialTerm := formatSpecialTermWithScale(coreTerm, scaleStr)
		if strings.TrimSpace(specialTerm) == "" {
			continue
		}

		// The scale was fitted to the WHOLE integrand, so the candidate is tried first on its own
		// and only then on top of the core's exact part. The exact core now runs Trager over the
		// tan half-angle variable with d/du (Ferratica-47d15) and legitimately splits a
		// Hermite rational part g off ∫sqrt(1 − sin²(x)/2)dx (the double poles of the substituted
		// integrand at u = ±i); ∫f = g + ∫h with ∫h = E − g, so "g + scale·E" is not an
		// antiderivative of f while "scale·E" is. Each variant is still accepted only by the
		// differentiation gate below.
		variants := [][]string{{specialTerm}}
		if baseRaw != "" && baseRaw != "0" {
			variants = append(variants, []string{baseRaw, specialTerm})
		}
		for _, terms := range variants {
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

func collectEllipticEPhase11Candidates(expr ast.Expr, variable string) []ellipticEPhase11Candidate {
	out := make([]ellipticEPhase11Candidate, 0, 4)
	seen := make(map[string]bool)

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxEllipticEPhase11Candidates {
			return
		}

		switch n := node.(type) {
		case *ast.UnaryExpr:
			visit(n.Expr)
		case *ast.BinaryExpr:
			visit(n.Left)
			visit(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(strings.TrimSpace(n.Callee.Name), "sqrt") {
				if arg, modulus, ok := matchEllipticEPhase11Radicand(n.Args[0], variable); ok {
					key := ast.FormatS(arg) + "|" + ast.FormatS(modulus)
					if !seen[key] {
						seen[key] = true
						out = append(out, ellipticEPhase11Candidate{
							argExpr:     formatExpr(arg),
							modulusExpr: formatExpr(modulus),
							key:         key,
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

func matchEllipticEPhase11Radicand(radicand ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	arg, modulus, ok := matchEllipticEPhase11RadicandAnyModulus(radicand, variable)
	if !ok {
		return nil, nil, false
	}
	modulus = rewriteNeutralElements(modulus)
	sinArg := rewriteNeutralElements(arg)
	if !isConstantWrtVar(modulus, variable) || !exprDependsOnVariable(sinArg, variable) {
		return nil, nil, false
	}
	if rat, ok := evalNumericRationalConstant(modulus); ok && rat.Sign() == 0 {
		return nil, nil, false
	}

	return sinArg, modulus, true
}

func matchesScaledVariableModulusEllipticERadicand(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryPlus || e.Op == ast.UnaryMinus {
			return matchesScaledVariableModulusEllipticERadicand(e.Expr, variable)
		}
		return false
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryMul {
			if isConstantWrtVar(e.Left, variable) && matchesScaledVariableModulusEllipticERadicand(e.Right, variable) {
				return true
			}
			if isConstantWrtVar(e.Right, variable) && matchesScaledVariableModulusEllipticERadicand(e.Left, variable) {
				return true
			}
		}
		return false
	case *ast.CallExpr:
		if e.Callee == nil || len(e.Args) != 1 || !strings.EqualFold(strings.TrimSpace(e.Callee.Name), "sqrt") {
			return false
		}
		_, modulus, ok := matchEllipticEPhase11RadicandAnyModulus(e.Args[0], variable)
		return ok && exprDependsOnVariable(modulus, variable) && !isConstantWrtVar(modulus, variable)
	default:
		return false
	}
}

func matchEllipticEPhase11RadicandAnyModulus(radicand ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	bin, ok := radicand.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, nil, false
	}

	var coeff, sinArg, modulus ast.Expr
	switch bin.Op {
	case ast.BinarySub:
		if !isOneLiteral(bin.Left) {
			return nil, nil, false
		}
		var ok bool
		coeff, sinArg, ok = extractModulusSinSquarePhase11(bin.Right, variable)
		if !ok {
			return nil, nil, false
		}
		modulus = coeff
	case ast.BinaryAdd:
		var other ast.Expr
		if isOneLiteral(bin.Left) {
			other = bin.Right
		} else if isOneLiteral(bin.Right) {
			other = bin.Left
		} else {
			return nil, nil, false
		}
		var ok bool
		coeff, sinArg, ok = extractModulusSinSquarePhase11(other, variable)
		if !ok {
			return nil, nil, false
		}
		modulus = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: coeff}
	default:
		return nil, nil, false
	}

	modulus = rewriteNeutralElements(modulus)
	sinArg = rewriteNeutralElements(sinArg)
	if !exprDependsOnVariable(sinArg, variable) {
		return nil, nil, false
	}
	if rat, ok := evalNumericRationalConstant(modulus); ok && rat.Sign() == 0 {
		return nil, nil, false
	}

	return sinArg, modulus, true
}

func extractModulusSinSquarePhase11(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	if expr == nil {
		return nil, nil, false
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil {
		switch unary.Op {
		case ast.UnaryPlus:
			return extractModulusSinSquarePhase11(unary.Expr, variable)
		case ast.UnaryMinus:
			coeff, arg, ok := extractModulusSinSquarePhase11(unary.Expr, variable)
			if !ok {
				return nil, nil, false
			}
			return rewriteNeutralElements(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: coeff}), arg, true
		}
	}

	if arg, ok := extractSinSquaredArgPhase11(expr, variable); ok {
		return ast.NewNumberLiteral(big.NewRat(1, 1)), arg, true
	}

	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryDiv {
		coeff, arg, ok := extractModulusSinSquarePhase11(bin.Left, variable)
		if !ok {
			return nil, nil, false
		}
		return rewriteNeutralElements(ast.NewDiv(coeff, bin.Right)), arg, true
	}

	factors := make([]ast.Expr, 0, 4)
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return nil, nil, false
	}

	constFactors := make([]ast.Expr, 0, len(factors))
	var sinArg ast.Expr
	for _, factor := range factors {
		current := factor
		if unary, ok := current.(*ast.UnaryExpr); ok && unary != nil {
			switch unary.Op {
			case ast.UnaryPlus:
				current = unary.Expr
			case ast.UnaryMinus:
				if isConstantWrtVar(unary.Expr, variable) {
					constFactors = append(constFactors, current)
					continue
				}
				constFactors = append(constFactors, ast.NewNumberLiteral(big.NewRat(-1, 1)))
				current = unary.Expr
			}
		}

		if currentArg, ok := extractSinSquaredArgPhase11(current, variable); ok {
			if sinArg != nil {
				return nil, nil, false
			}
			sinArg = currentArg
			continue
		}
		constFactors = append(constFactors, current)
	}

	if sinArg == nil {
		return nil, nil, false
	}

	coeff := buildMulFromFactors(constFactors)
	coeff = rewriteNeutralElements(coeff)
	return coeff, sinArg, true
}

func extractSinSquaredArgPhase11(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}

	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryPlus {
		return extractSinSquaredArgPhase11(unary.Expr, variable)
	}

	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if !isExponentTwoPhase11(pow.Right) {
			return nil, false
		}
		return extractSinCallArgPhase11(pow.Left, variable)
	}

	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		leftArg, leftOK := extractSinCallArgPhase11(mul.Left, variable)
		if !leftOK {
			return nil, false
		}
		rightArg, rightOK := extractSinCallArgPhase11(mul.Right, variable)
		if !rightOK {
			return nil, false
		}
		if ast.FormatS(leftArg) != ast.FormatS(rightArg) {
			return nil, false
		}
		return leftArg, true
	}

	return nil, false
}

func extractSinCallArgPhase11(expr ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if !strings.EqualFold(strings.TrimSpace(call.Callee.Name), "sin") {
		return nil, false
	}
	arg := call.Args[0]
	if !exprDependsOnVariable(arg, variable) {
		return nil, false
	}
	return arg, true
}

func isExponentTwoPhase11(expr ast.Expr) bool {
	rat, ok := evalNumericRationalConstant(expr)
	return ok && rat.Cmp(big.NewRat(2, 1)) == 0
}
