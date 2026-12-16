package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const maxLi2Phase7Candidates = 8

type li2Phase7Candidate struct {
	argExpr string
	key     string
	expr    ast.Expr
}

type li2Phase7ScaledCandidate struct {
	term string
	key  string
}

func tryLi2Phase7FallbackFromLogObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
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
	candidates := collectLi2Phase7Candidates(normalized, variable)
	logArgCandidates := collectLi2Phase7LogArgumentCandidates(normalized, variable)
	if len(candidates) == 0 && len(logArgCandidates) == 0 {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		baseRaw = ""
	}

	scaled := make([]li2Phase7ScaledCandidate, 0, len(candidates))
	// The differentials of these candidates involve only u, Du and a
	// logarithm. Build them together with the targets in one private tower;
	// there is no need to adjoin a dilogarithm in order to differentiate it.
	newTower := func() *FieldBuilder {
		b := NewFieldBuilderWithParams(variable, extractSymbolicParams(normalized, variable))
		b.NormalizePiToPiHalf = true
		return b
	}
	fb := newTower()
	// If the complete expression could not be represented, the individual
	// logarithmic terms may still admit a representation. They are then built
	// in a fresh tower: a failed build may have adjoined only some of its
	// generators, and nothing below may depend on that partial state.
	f, err := fb.Build(normalized)
	if err != nil || f == nil {
		f = nil
		fb = newTower()
	}
	var terms []*RationalFunc
	if len(candidates) > 0 {
		for _, term := range collectLi2Phase7InferenceTerms(normalized) {
			if term == normalized || !lpMentionsLog(term, variable) {
				continue
			}
			if t, err := fb.Build(term); err == nil && t != nil {
				terms = append(terms, t)
			}
		}
	}
	for _, candidate := range candidates {
		u, err := fb.Build(candidate.expr)
		if err != nil {
			continue
		}
		kernel, err := fb.li2Derivative(candidate.expr, u)
		if err != nil {
			continue
		}
		scale, ok := specialDerivativeScale(f, kernel, fb.Field)
		if !ok || scale.IsZero() {
			// Additive families can have several distinct dilogarithms. Combine
			// the coefficients of this kernel in the SAME constant field.
			scale = rationalZero
			for _, term := range terms {
				if c, ok := specialDerivativeScale(term, kernel, fb.Field); ok {
					scale = scale.Add(c)
				}
			}
		}
		// The summed scale can cancel to zero modulo the tower's relations while its terms are each
		// nonzero, and a zero scale prints an answer whose derivative is 0 (Ferratica-vw8l4).
		if scale == nil || IsZeroInField(scale, fb.Field) {
			continue
		}
		coreTerm := "Li_2(" + candidate.argExpr + ")"
		scaleStr := fb.FormatWithSubstitution(formatPhase5ConstantScale(scale, fb.Field))
		scaled = append(scaled, li2Phase7ScaledCandidate{term: formatSpecialTermWithScale(coreTerm, scaleStr), key: candidate.key})
	}

	for _, candidate := range logArgCandidates {
		scaled = append(scaled, li2LogShiftCandidates(fb, f, candidate)...)
	}

	if len(scaled) == 0 {
		return "", false
	}

	for _, candidate := range scaled {
		terms := make([]string, 0, 2)
		if baseRaw != "" && baseRaw != "0" {
			terms = append(terms, baseRaw)
		}
		terms = append(terms, candidate.term)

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

	for i := 0; i < len(scaled); i++ {
		for j := i + 1; j < len(scaled); j++ {
			if scaled[i].key == scaled[j].key {
				continue
			}
			terms := make([]string, 0, 3)
			if baseRaw != "" && baseRaw != "0" {
				terms = append(terms, baseRaw)
			}
			terms = append(terms, scaled[i].term, scaled[j].term)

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

func collectLi2Phase7Candidates(expr ast.Expr, variable string) []li2Phase7Candidate {
	out := make([]li2Phase7Candidate, 0, 4)
	seen := make(map[string]bool)
	addCandidate := func(u ast.Expr) {
		if u == nil || !exprDependsOnVariable(u, variable) {
			return
		}
		key := ast.FormatS(u)
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, li2Phase7Candidate{
			argExpr: formatExpr(u),
			key:     key,
			expr:    u,
		})
	}

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxLi2Phase7Candidates {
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
				if name == "log" || name == "ln" {
					if u, ok := extractLi2CandidateArg(n.Args[0]); ok && exprDependsOnVariable(u, variable) {
						addCandidate(u)
					}
					if div, ok := n.Args[0].(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv {
						if u, ok := extractLi2CandidateArg(div.Left); ok {
							addCandidate(u)
						}
						if u, ok := extractLi2CandidateArg(div.Right); ok {
							addCandidate(u)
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

// Baddoura, Integration in Finite Terms with Elementary Functions and
// Dilogarithms, p.9 (iii): D(Li_2(u)) = -Du log(1-u)/u. In both product-rule
// candidates the second log cancels, leaving Du log(u)/(1 ± u). Neither
// that log nor the dilogarithm needs to be adjoined to the input field.
func li2LogShiftCandidates(fb *FieldBuilder, f *RationalFunc, candidate li2Phase7Candidate) []li2Phase7ScaledCandidate {
	if f == nil {
		return nil
	}
	var scaled []li2Phase7ScaledCandidate
	arg := candidate.argExpr
	u, err := fb.Build(candidate.expr)
	if err != nil {
		return nil
	}
	logU, err := fb.Build(ast.NewCall("log", candidate.expr))
	if err != nil {
		return nil
	}
	numerator := fb.Field.DerivOp.DerivRationalFunc(u).Mul(logU)
	for _, family := range []struct {
		key, core string
		den       *RationalFunc
	}{
		{"log-over-one-plus:", "log((" + arg + "))*log(1+(" + arg + "))+Li_2(-(" + arg + "))", rationalOne.Add(u)},
		{"log-over-one-minus:", "-log((" + arg + "))*log(1-(" + arg + "))-Li_2((" + arg + "))", rationalOne.Sub(u)},
	} {
		if IsZeroInField(family.den, fb.Field) {
			continue
		}
		scale, ok := specialDerivativeScale(f, numerator.Div(family.den), fb.Field)
		if !ok || scale.IsZero() {
			continue
		}
		scaleStr := fb.FormatWithSubstitution(formatPhase5ConstantScale(scale, fb.Field))
		scaled = append(scaled, li2Phase7ScaledCandidate{term: formatSpecialTermWithScale("("+family.core+")", scaleStr), key: family.key + candidate.key})
	}
	return scaled
}

func collectLi2Phase7LogArgumentCandidates(expr ast.Expr, variable string) []li2Phase7Candidate {
	out := make([]li2Phase7Candidate, 0, 4)
	seen := make(map[string]bool)

	addCandidate := func(u ast.Expr) {
		if u == nil || !exprDependsOnVariable(u, variable) {
			return
		}
		key := ast.FormatS(u)
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, li2Phase7Candidate{
			argExpr: formatExpr(u),
			key:     key,
			expr:    u,
		})
	}

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil || len(out) >= maxLi2Phase7Candidates {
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
					addCandidate(n.Args[0])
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

func collectLi2Phase7InferenceTerms(expr ast.Expr) []ast.Expr {
	baseTerms := collectAddTerms(expr)
	if len(baseTerms) == 0 {
		return nil
	}
	out := make([]ast.Expr, 0, len(baseTerms)*2)
	for _, term := range baseTerms {
		divExpanded := expandLi2Phase7DivOverAddTerm(term)
		if len(divExpanded) == 0 {
			divExpanded = []ast.Expr{term}
		}
		for _, divTerm := range divExpanded {
			expanded := expandLi2Phase7LogQuotientTerm(divTerm)
			if len(expanded) == 0 {
				out = append(out, divTerm)
				continue
			}
			out = append(out, expanded...)
		}
	}
	return out
}

func expandLi2Phase7DivOverAddTerm(term ast.Expr) []ast.Expr {
	bin, ok := term.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil
	}
	add, ok := bin.Left.(*ast.BinaryExpr)
	if !ok || add == nil {
		return nil
	}
	switch add.Op {
	case ast.BinaryAdd:
		return []ast.Expr{
			ast.NewDiv(add.Left, bin.Right),
			ast.NewDiv(add.Right, bin.Right),
		}
	case ast.BinarySub:
		return []ast.Expr{
			ast.NewDiv(add.Left, bin.Right),
			negateLi2Phase7Expr(ast.NewDiv(add.Right, bin.Right)),
		}
	default:
		return nil
	}
}

func expandLi2Phase7LogQuotientTerm(term ast.Expr) []ast.Expr {
	if term == nil {
		return nil
	}
	if lhs, rhs, ok := splitLi2Phase7LogQuotientCall(term); ok {
		return []ast.Expr{ast.NewLog(lhs), negateLi2Phase7Expr(ast.NewLog(rhs))}
	}

	un, ok := term.(*ast.UnaryExpr)
	if ok && un != nil && un.Op == ast.UnaryMinus {
		expanded := expandLi2Phase7LogQuotientTerm(un.Expr)
		if len(expanded) == 0 {
			return nil
		}
		out := make([]ast.Expr, 0, len(expanded))
		for _, e := range expanded {
			out = append(out, negateLi2Phase7Expr(e))
		}
		return out
	}

	bin, ok := term.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil
	}

	switch bin.Op {
	case ast.BinaryMul:
		if lhs, rhs, ok := splitLi2Phase7LogQuotientCall(bin.Left); ok {
			return []ast.Expr{
				ast.NewMul(bin.Right, ast.NewLog(lhs)),
				negateLi2Phase7Expr(ast.NewMul(bin.Right, ast.NewLog(rhs))),
			}
		}
		if lhs, rhs, ok := splitLi2Phase7LogQuotientCall(bin.Right); ok {
			return []ast.Expr{
				ast.NewMul(bin.Left, ast.NewLog(lhs)),
				negateLi2Phase7Expr(ast.NewMul(bin.Left, ast.NewLog(rhs))),
			}
		}
	case ast.BinaryDiv:
		if lhs, rhs, ok := splitLi2Phase7LogQuotientCall(bin.Left); ok {
			return []ast.Expr{
				ast.NewDiv(ast.NewLog(lhs), bin.Right),
				negateLi2Phase7Expr(ast.NewDiv(ast.NewLog(rhs), bin.Right)),
			}
		}
		if mul, ok := bin.Left.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
			if lhs, rhs, ok := splitLi2Phase7LogQuotientCall(mul.Left); ok {
				return []ast.Expr{
					ast.NewDiv(ast.NewMul(mul.Right, ast.NewLog(lhs)), bin.Right),
					negateLi2Phase7Expr(ast.NewDiv(ast.NewMul(mul.Right, ast.NewLog(rhs)), bin.Right)),
				}
			}
			if lhs, rhs, ok := splitLi2Phase7LogQuotientCall(mul.Right); ok {
				return []ast.Expr{
					ast.NewDiv(ast.NewMul(mul.Left, ast.NewLog(lhs)), bin.Right),
					negateLi2Phase7Expr(ast.NewDiv(ast.NewMul(mul.Left, ast.NewLog(rhs)), bin.Right)),
				}
			}
		}
	}

	return nil
}

func splitLi2Phase7LogQuotientCall(expr ast.Expr) (ast.Expr, ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "log" && name != "ln" {
		return nil, nil, false
	}
	div, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return nil, nil, false
	}
	return div.Left, div.Right, true
}

func negateLi2Phase7Expr(expr ast.Expr) ast.Expr {
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: expr}
}

func extractLi2CandidateArg(arg ast.Expr) (ast.Expr, bool) {
	bin, ok := arg.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, false
	}

	switch bin.Op {
	case ast.BinarySub:
		if isLi2UnitLiteral(bin.Left) {
			return bin.Right, true
		}
	case ast.BinaryAdd:
		if isLi2UnitLiteral(bin.Left) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: bin.Right}, true
		}
		if isLi2UnitLiteral(bin.Right) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: bin.Left}, true
		}
	}

	return nil, false
}

func isLi2UnitLiteral(expr ast.Expr) bool {
	num, ok := expr.(*ast.NumberLiteral)
	return ok && num != nil && num.Value != nil && num.Value.RatString() == "1"
}
