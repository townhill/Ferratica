package polynomial

import "strings"

func fieldHasExtensionType(field *DifferentialField, typ ExtensionType) bool {
	if field == nil {
		return false
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == typ {
			return true
		}
	}
	return false
}

// fieldHasNestedCircularTrigTower reports whether the field contains a
// circular-trig tan extension whose operand depends on an earlier tan
// extension variable. In that situation the optional Parallel-Risch Step C
// candidate pass tends to differentiate through a composed circular-trig tower
// (for example sin(cos(tan(x)))) and can trigger enormous simplification work.
// Simple tan-over-log or tan-over-algebraic cases should remain eligible for
// the heuristic because they often yield valid elementary antiderivatives.
func fieldHasNestedCircularTrigTower(field *DifferentialField) bool {
	if field == nil {
		return false
	}

	priorTanVars := make([]string, 0, len(field.Extensions))
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		if ext.Type == ExtensionTan && ext.Operand != nil {
			for _, prev := range priorTanVars {
				if prev != "" && containsVarInRationalFunc(ext.Operand, prev) {
					return true
				}
			}
			if ext.Var != "" {
				priorTanVars = append(priorTanVars, ext.Var)
			}
		}
	}
	return false
}

// fieldAlgebraicVarMaxExp returns the maximum exponent for varName to keep
// monomials reduced in the quotient field defined by the algebraic extension:
// if varName satisfies a degree-n minimal polynomial, then any element can be
// represented with exponent < n.
func fieldAlgebraicVarMaxExp(field *DifferentialField, varName string) (int, bool) {
	if field == nil || varName == "" {
		return 0, false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		name := ext.Var
		if name == "" {
			name = ext.MinimalPoly.Var
		}
		if name != varName {
			continue
		}
		mod := normalizePolyOverFieldInput(ext.MinimalPoly)
		if mod == nil || mod.IsZero() {
			return 0, false
		}
		deg := mod.Degree()
		if deg <= 0 {
			return 0, false
		}
		return deg - 1, true
	}
	return 0, false
}

// rationalFuncContainsUnprocessedCallVar reports whether r contains placeholder variables like
// "sech(x)" or "cosh(x)" which are represented as variable names containing '(' before
// preprocessing rewrites them into exp/tan towers.
func rationalFuncContainsUnprocessedCallVar(r *RationalFunc) bool {
	if r == nil {
		return false
	}
	for _, v := range collectPolyVariables(r.Num) {
		if strings.Contains(v, "(") {
			return true
		}
	}
	for _, v := range collectPolyVariables(r.Den) {
		if strings.Contains(v, "(") {
			return true
		}
	}
	return false
}

// rationalFuncContainsUnsupportedCallVar reports whether r contains placeholder variables like
// "foo(x)" that we don't know how to rewrite into the field tower. Hyperbolic placeholders
// (sinh/cosh/tanh/coth/sech/csch) are supported via the exp-rewrite path.
func rationalFuncContainsUnsupportedCallVar(r *RationalFunc) bool {
	if r == nil {
		return false
	}
	for _, v := range collectPolyVariables(r.Num) {
		if !callVarSupported(v) {
			return true
		}
	}
	for _, v := range collectPolyVariables(r.Den) {
		if !callVarSupported(v) {
			return true
		}
	}
	return false
}

func rationalFuncHasSupportedCallVar(r *RationalFunc) bool {
	if r == nil {
		return false
	}
	for _, v := range collectPolyVariables(r.Num) {
		if strings.Contains(v, "(") && callVarSupported(v) {
			return true
		}
	}
	for _, v := range collectPolyVariables(r.Den) {
		if strings.Contains(v, "(") && callVarSupported(v) {
			return true
		}
	}
	return false
}

func callVarSupported(v string) bool {
	if !strings.Contains(v, "(") {
		return true
	}
	_, _, ok := parseHyperbolicVarString(v)
	return ok
}
