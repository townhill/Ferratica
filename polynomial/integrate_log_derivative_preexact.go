package polynomial

import (
	"strings"

	"ferratica/ast"
)

// tryIntegrateExactLogDerivative implements the elementary logarithmic
// derivative theorem used throughout Liouville/Risch integration:
//
//	D(g) / g = D(log(g)).
//
// It is deliberately structural but not edge-case-specific: the only accepted
// inputs are quotients whose numerator is symbolically proved equal to the
// derivative of the denominator. This catches complex-constant coefficient
// fields such as Q(i) before heavier algebraic tower integration is attempted.
func tryIntegrateExactLogDerivative(expr ast.Expr, variable string) (string, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv || div.Left == nil || div.Right == nil {
		return "", false
	}

	denText := strings.TrimSpace(ast.Format(div.Right))
	if denText == "" || denText == "0" {
		return "", false
	}
	if isBranchSensitiveLogProductDenominator(div.Right) {
		return "", false
	}
	denDerivAST, err := differentiateStandaloneRealAST(div.Right, variable)
	if err != nil || denDerivAST == nil {
		return "", false
	}
	denDerivAST = normalizeStandaloneExpr(rewriteNeutralElements(denDerivAST), variable)
	denDeriv := ast.Format(denDerivAST)

	numText := strings.TrimSpace(ast.Format(div.Left))
	if numText == strings.TrimSpace(denDeriv) {
		return "log(" + denText + ")", true
	}
	if !cheapLogDerivativeCouldMatch(div.Left, denDerivAST, variable) {
		return "", false
	}
	diff, err := SimplifyString("(("+numText+")-("+denDeriv+"))", variable)
	if err != nil || strings.TrimSpace(diff) != "0" {
		if out, ok := tryIntegrateProportionalExactLogDerivative(div.Left, div.Right, denDerivAST, denText, variable); ok {
			return out, true
		}
		return "", false
	}

	// SimplifyString reporting "0" is a string simplifier's verdict, not a proof (it applies
	// rewrites that are only branch- or domain-valid). The hypothesis N = D(Den) is therefore
	// re-established in the differential field, with the multiplier certified constant, exactly as
	// the proportional route below does for N = c*D(Den) (Ferratica-23vv review).
	if out, ok := tryIntegrateProportionalExactLogDerivative(div.Left, div.Right, denDerivAST, denText, variable); ok {
		return out, true
	}
	return "", false
}

// tryIntegrateProportionalExactLogDerivative implements the parameter-field form of
// the logarithmic-derivative theorem:
//
//	N/D = c*D(Den)/Den, D(c)=0  =>  ∫N/Den dx = c*log(Den).
//
// This is the exact dlog shortcut needed before Rothstein-Trager residue display: otherwise
// parametric examples such as (3*x^2+2)/(a+s*(x^3+2*x)) route through a RootSum even though the
// numerator is (1/s) times the denominator derivative.
func tryIntegrateProportionalExactLogDerivative(numAST, denAST, denDerivAST ast.Expr, denText, variable string) (string, bool) {
	if numAST == nil || denAST == nil || denDerivAST == nil || variable == "" {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	if builder == nil {
		return "", false
	}
	numRF, err := builder.BuildNormalized(numAST)
	if err != nil || numRF == nil {
		return "", false
	}
	denDerivRF, err := builder.BuildNormalized(denDerivAST)
	if err != nil || denDerivRF == nil || denDerivRF.IsZero() {
		return "", false
	}
	c, err := numRF.DivSafe(denDerivRF)
	if err != nil || c == nil || c.IsZero() {
		return "", false
	}
	c = c.Simplify()
	if !isCertifiedConstantForExactLogDerivative(c, builder.Field) {
		return "", false
	}
	if residual := c.Mul(denDerivRF).Sub(numRF).Simplify(); !IsZeroInField(residual, builder.Field) {
		return "", false
	}
	c = simplifyExactLogDerivativeCoeffForDisplay(c)
	return formatExactLogDerivativeWithCoeff(c, denText, builder), true
}

func isCertifiedConstantForExactLogDerivative(c *RationalFunc, field *DifferentialField) bool {
	if c == nil || c.IsZero() {
		return true
	}
	if field == nil || field.DerivOp == nil {
		return c.IsConstant()
	}
	if hasUnresolvedDependentVariable(c, field) {
		return false
	}
	if rationalFuncIsManifestConstantInField(c, field) {
		return true
	}
	if rationalFuncConstantProofTooExpensiveInField(c, field) {
		return false
	}

	cr := c
	if reduced, err := ReduceRationalFuncModuloField(c, field); err == nil && reduced != nil {
		cr = reduced
	}
	dc := field.DerivOp.DerivRationalFunc(cr)
	if dc == nil {
		return false
	}
	if dc.IsZero() {
		return true
	}
	if reduced, err := ReduceRationalFuncModuloField(dc, field); err == nil && reduced != nil {
		dc = reduced
	}
	return IsZeroInField(dc.Simplify(), field)
}

func rationalFuncIsManifestConstantInField(r *RationalFunc, field *DifferentialField) bool {
	if r == nil || r.IsZero() {
		return true
	}
	if field == nil {
		return r.IsConstant()
	}
	for _, v := range collectRationalFuncVariables(r) {
		if v == "" {
			continue
		}
		if v == field.BaseVar {
			return false
		}
		if ext := field.GetExtension(v); ext != nil {
			if ext.Deriv != nil && !ext.Deriv.IsZero() {
				return false
			}
			if rationalFuncContainsVariable(ext.Operand, field.BaseVar) ||
				polyOverFieldContainsVariable(ext.MinimalPoly, field.BaseVar) {
				return false
			}
			continue
		}
		if field.DerivOp != nil {
			if d, ok := field.DerivOp.VarDeriv[v]; ok {
				if d != nil && !d.IsZero() {
					return false
				}
				continue
			}
			if field.DerivOp.ConstantVars != nil && field.DerivOp.ConstantVars[v] {
				continue
			}
		}
		if strings.Contains(v, "(") || strings.Contains(v, ")") {
			return false
		}
	}
	return true
}

func rationalFuncUsesVariableDependentAlgebraicInField(r *RationalFunc, field *DifferentialField) bool {
	if r == nil || field == nil {
		return false
	}
	for _, v := range collectRationalFuncVariables(r) {
		ext := field.GetExtension(v)
		if ext == nil || ext.Type != ExtensionAlgebraic {
			continue
		}
		if ext.Deriv != nil && !ext.Deriv.IsZero() {
			return true
		}
		if rationalFuncContainsVariable(ext.Operand, field.BaseVar) ||
			polyOverFieldContainsVariable(ext.MinimalPoly, field.BaseVar) {
			return true
		}
	}
	return false
}

func rationalFuncReductionTooExpensiveInField(r *RationalFunc, field *DifferentialField) bool {
	if r == nil {
		return false
	}
	terms := rationalFuncTermCount(r)
	if terms > 160 {
		return true
	}
	if field == nil {
		return false
	}
	algebraicReducers := 0
	if field.HasAlgebraicConstants() {
		algebraicReducers += len(field.ConstField.AlgebraicConstants)
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic {
			algebraicReducers++
		}
	}
	return algebraicReducers > 2 && terms > 48
}

func rationalFuncConstantProofTooExpensiveInField(r *RationalFunc, field *DifferentialField) bool {
	if r == nil || field == nil {
		return false
	}
	if rationalFuncReductionTooExpensiveInField(r, field) {
		return true
	}
	if !rationalFuncUsesVariableDependentAlgebraicInField(r, field) {
		return false
	}
	_, _, tooLarge := compositumRadicalModelTooLarge(field)
	return tooLarge
}

func rationalFuncTermCount(r *RationalFunc) int {
	if r == nil {
		return 0
	}
	return countPolyMVTerms(r.Num) + countPolyMVTerms(r.Den)
}

func rationalFuncContainsVariable(r *RationalFunc, variable string) bool {
	if r == nil || variable == "" {
		return false
	}
	for _, v := range collectRationalFuncVariables(r) {
		if v == variable {
			return true
		}
	}
	return false
}

func polyOverFieldContainsVariable(p *PolyOverField, variable string) bool {
	if p == nil || variable == "" {
		return false
	}
	if rationalFuncContainsVariable(p.Const, variable) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if rationalFuncContainsVariable(t.Coeff, variable) {
			return true
		}
	}
	return false
}

func hasUnresolvedDependentVariable(r *RationalFunc, field *DifferentialField) bool {
	if r == nil || field == nil {
		return false
	}
	return rationalFuncHasUnresolvedDependentVariable(r, field, make(map[string]bool))
}

func rationalFuncHasUnresolvedDependentVariable(r *RationalFunc, field *DifferentialField, seen map[string]bool) bool {
	if r == nil || field == nil {
		return false
	}
	for _, v := range collectRationalFuncVariables(r) {
		if v == "" {
			continue
		}
		if v == field.BaseVar {
			continue
		}
		if field.Contains(v) {
			if fieldVariableDependsOnUnresolvedDependentVariable(v, field, seen) {
				return true
			}
			continue
		}
		if field.DerivOp != nil {
			if field.DerivOp.ConstantVars != nil && field.DerivOp.ConstantVars[v] {
				continue
			}
			if _, ok := field.DerivOp.VarDeriv[v]; ok {
				continue
			}
		}
		// Plain symbols such as a,s are parameter constants in this builder.
		// Variables that still look like function calls, e.g. tanh(x), are
		// unresolved dependent functions introduced by hyperbolic preprocessing;
		// accepting them would turn u'/(1+u^2) into a false logarithmic derivative.
		if strings.Contains(v, "(") || strings.Contains(v, ")") {
			return true
		}
	}
	return false
}

func fieldVariableDependsOnUnresolvedDependentVariable(v string, field *DifferentialField, seen map[string]bool) bool {
	if v == "" || field == nil {
		return false
	}
	if seen[v] {
		return false
	}
	seen[v] = true
	ext := field.GetExtension(v)
	if ext == nil {
		return false
	}
	if rationalFuncHasUnresolvedDependentVariable(ext.Operand, field, seen) {
		return true
	}
	if rationalFuncHasUnresolvedDependentVariable(ext.Deriv, field, seen) {
		return true
	}
	return polyOverFieldHasUnresolvedDependentVariable(ext.MinimalPoly, field, seen)
}

func polyOverFieldHasUnresolvedDependentVariable(p *PolyOverField, field *DifferentialField, seen map[string]bool) bool {
	if p == nil || field == nil {
		return false
	}
	if rationalFuncHasUnresolvedDependentVariable(p.Const, field, seen) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if rationalFuncHasUnresolvedDependentVariable(t.Coeff, field, seen) {
			return true
		}
	}
	return false
}

func collectRationalFuncVariables(r *RationalFunc) []string {
	if r == nil {
		return nil
	}
	seen := make(map[string]bool)
	for _, v := range collectPolyVariables(r.Num) {
		seen[v] = true
	}
	for _, v := range collectPolyVariables(r.Den) {
		seen[v] = true
	}
	out := make([]string, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	return out
}

func simplifyExactLogDerivativeCoeffForDisplay(c *RationalFunc) *RationalFunc {
	if c == nil || c.IsZero() || c.Num == nil || c.Den == nil {
		return c
	}
	if q, err := PolyMVExactDiv(c.Den, c.Num); err == nil && q != nil && !q.IsZero() {
		return NewRationalFunc(polyOne, q).Simplify()
	}
	if q, err := PolyMVExactDiv(c.Num, c.Den); err == nil && q != nil && !q.IsZero() {
		return NewRationalFunc(q, polyOne).Simplify()
	}
	return c
}

func formatExactLogDerivativeWithCoeff(c *RationalFunc, denText string, builder *FieldBuilder) string {
	if c == nil || denText == "" {
		return ""
	}
	if builder != nil {
		denText = builder.FormatWithSubstitution(denText)
	}
	logExpr := "log(" + denText + ")"
	if c.IsOne() {
		return logExpr
	}
	if c.Neg().IsOne() {
		return "-" + logExpr
	}
	cStr := strings.TrimSpace(c.String())
	if cStr == "" {
		return ""
	}
	if builder != nil {
		cStr = strings.TrimSpace(builder.FormatWithSubstitution(cStr))
		if cStr == "" {
			return ""
		}
	}
	return "(" + cStr + ")*" + logExpr
}

func cheapLogDerivativeCouldMatch(num, denDeriv ast.Expr, variable string) bool {
	if num == nil || denDeriv == nil {
		return false
	}
	if _, ok := num.(*ast.NumberLiteral); ok && !isASTNumericLiteral(denDeriv) {
		return false
	}
	if !containsVariable(num, variable) && containsVariable(denDeriv, variable) {
		return false
	}
	return true
}

func isASTNumericLiteral(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.UnaryExpr:
		return e != nil && isASTNumericLiteral(e.Expr)
	default:
		return false
	}
}

func isBranchSensitiveLogProductDenominator(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		return e != nil && (e.Op == ast.BinaryMul || e.Op == ast.BinaryDiv)
	case *ast.UnaryExpr:
		return e != nil && isBranchSensitiveLogProductDenominator(e.Expr)
	default:
		return false
	}
}
