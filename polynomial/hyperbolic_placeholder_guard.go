package polynomial

import (
	"fmt"
	"sort"

	"ferratica/parser"
)

// Hyperbolic placeholders (Ferratica-ouwe9).
//
// A hyperbolic call of the base variable, cosh(k*x), is built as an indeterminate with derivative 0
// (buildSymbolicHyperbolic). RewriteHyperbolicToExponential gives it its meaning by writing it
// through E = exp(g*x). Until then the derivation of the field is not the request's. D(cosh(x)) = 0
// there, and every generator defined over the symbol has a wrong derivative too: y^2 = x^3 + cosh(x)
// has D(y) = 3*x^2/(2*y).
//
// The rewrite does not reach every such symbol (Ferratica-z8gxg). It looks for them in the
// integrand only, so 1/sqrt(x^2+cosh(x)) is not rewritten at all, and it refuses a field it cannot
// make consistent or cannot certify (rewriteHyperbolicFieldInPlace, certifyRewrittenTower). These
// rules keep a field that still holds such a symbol from deciding anything:
//
//   - Integrate declines in it (hyperbolicPlaceholderDecline). A differentiation there is not a
//     differentiation of the request's integrand, and "no elementary integral" over a field where
//     cosh(x) is a constant says nothing about the request either. Both used to be returned: the
//     derivative of 2*sinh(x)*sqrt(x^3+cosh(x)) was "proved non-elementary" once a proof route
//     could run there, 1/((x^2+1)*sqrt(x^3+cosh(x))) was proved non-elementary with cosh(x) read as
//     a parameter, and x*FresnelS(cosh(x)) was answered (1/2)*x^2*FresnelS(cosh(x)), verified.
//   - The searches that differentiate in a field without going through Integrate have the rule
//     too. Both parallel Risch searches accept v when D(v) = f: the tower search declines for such
//     an f (tryParallelRischHeuristic; sqrt(cosh(x))*x was answered (1/2)*x^2*sqrt(cosh(x))), and
//     the candidate search skips such a candidate (tryParallelRischFromASTCandidatesInBuilder;
//     exp(x)*sqrt(cosh(x)) was answered with itself). The chain-rule route takes a coefficient with derivative 0 for a
//     constant (matchDerivativeWithFieldCoeff): cosh(x)*sin(pi*x^2/2)*FresnelS(x) was answered
//     (1/2)*cosh(x)*FresnelS(x)^2.
//   - An element written over such a symbol is not a constant of the request, whatever its
//     derivative in the field (IsConstantInField, DifferentialField.IsInConstantField). A builder
//     mints a constant symbol for an argument IsConstantInField calls constant, and that symbol
//     hides the placeholder from every later test: x*LambertW(cosh(x)) became cW1*x and was
//     answered (1/2)*x^2*LambertW(cosh(x)), verified. The builders that test the derivative of
//     their argument directly are not covered by this rule; they get the argument with its
//     hyperbolic calls written through exp instead (the special functions from buildCall,
//     buildsItsOwnHyperbolicArguments; the tangent generator in ensureTanExtension). The radical
//     builders still take the placeholder, in sight of the first rule.
//   - The table of simple hyperbolic integrands (IntegrateHyperbolic: sinh(x), coth(x), sech(x), ...)
//     answers before the rewrite and before the decline, in the same symbols. Its answer is a
//     formula, not a computation in the field, and integrateExprExactCore records that the field
//     did not check it; it is checked afterwards from its rendered form.
//
// IsConstantWithDerivation and the bare derivative test (DifferentialField.derivativeVanishes) are
// unchanged: they say what the derivation of the field does, and are right in a field without a
// placeholder.
//
// A call whose argument is free of the base variable, cosh(a), is a constant and none of this
// applies to it.

// placeholderFieldNotCheckedDetail opens the verification record of an answer that comes from a
// field with a hyperbolic placeholder (the table's answers): no differentiation in that field is a
// check of it.
const placeholderFieldNotCheckedDetail = "not checked in the integrator's field"

// survivingHyperbolicPlaceholder returns a hyperbolic placeholder found in num, in den or in the
// definition of an extension of field, the first in name order, and "" when there is none.
func survivingHyperbolicPlaceholder(num, den *PolyOverField, field *DifferentialField) string {
	if field == nil {
		return ""
	}
	vars := map[string]bool{}
	addPolyOverFieldVariables(num, vars)
	addPolyOverFieldVariables(den, vars)
	for _, ext := range field.Extensions {
		addExtensionDefinitionVariables(ext, vars)
	}
	names := hyperbolicPlaceholdersAmong(vars, field)
	if len(names) == 0 {
		return ""
	}
	return names[0]
}

// hyperbolicPlaceholderError is the decline of Integrate in a field that still holds a hyperbolic
// placeholder after its hyperbolic phase. It is an undecided outcome, never a verdict:
// errors.Is(err, ErrRischDEUndecided) holds.
type hyperbolicPlaceholderError struct {
	Symbol string // the placeholder, as it is named in the field: cosh(x)
}

func (e *hyperbolicPlaceholderError) Error() string {
	return fmt.Sprintf("%v: Integrate: %s is still a symbol with derivative 0 in this field, so nothing computed there is about the integrand",
		ErrRischDEUndecided, e.Symbol)
}

func (e *hyperbolicPlaceholderError) Unwrap() error { return ErrRischDEUndecided }

// hyperbolicPlaceholderDecline returns the decline for a field that still holds a hyperbolic
// placeholder, in num, in den or in the definition of a generator, and nil when there is none.
func hyperbolicPlaceholderDecline(num, den *PolyOverField, field *DifferentialField) error {
	placeholder := survivingHyperbolicPlaceholder(num, den, field)
	if placeholder == "" {
		return nil
	}
	return &hyperbolicPlaceholderError{Symbol: placeholder}
}

// writtenOverHyperbolicPlaceholder reports whether r mentions a hyperbolic placeholder, directly or
// through a generator of field whose definition does.
func writtenOverHyperbolicPlaceholder(r *RationalFunc, field *DifferentialField) bool {
	if r == nil || field == nil {
		return false
	}
	vars := map[string]bool{}
	addRationalFuncVariables(r, vars)
	return anyWrittenOverHyperbolicPlaceholder(vars, field, map[string]bool{})
}

func anyWrittenOverHyperbolicPlaceholder(vars map[string]bool, field *DifferentialField, seen map[string]bool) bool {
	for v := range vars {
		if seen[v] {
			continue
		}
		seen[v] = true
		ext := field.GetExtension(v)
		if ext == nil {
			if isHyperbolicPlaceholder(v, field) {
				return true
			}
			continue
		}
		definition := map[string]bool{}
		addExtensionDefinitionVariables(ext, definition)
		if anyWrittenOverHyperbolicPlaceholder(definition, field, seen) {
			return true
		}
	}
	return false
}

// hyperbolicPlaceholdersAmong returns the hyperbolic placeholders among vars, in name order.
func hyperbolicPlaceholdersAmong(vars map[string]bool, field *DifferentialField) []string {
	var names []string
	for v := range vars {
		if isHyperbolicPlaceholder(v, field) {
			names = append(names, v)
		}
	}
	sort.Strings(names)
	return names
}

// isHyperbolicPlaceholder reports whether the variable name is a hyperbolic call whose argument
// involves the base variable and which is not a generator of field.
func isHyperbolicPlaceholder(name string, field *DifferentialField) bool {
	_, arg, ok := parseHyperbolicVarString(name)
	if !ok || field == nil || field.GetExtension(name) != nil {
		return false
	}
	return hyperbolicArgumentDependsOn(arg, field.BaseVar)
}

// hyperbolicArgumentDependsOn reports whether the printed argument of a hyperbolic placeholder
// involves the base variable. An argument that cannot be read counts as depending on it.
func hyperbolicArgumentDependsOn(arg, baseVar string) bool {
	parsed, errs := parser.Parse(arg)
	if len(errs) > 0 || parsed == nil {
		return true
	}
	return containsVariable(parsed, baseVar)
}

// addExtensionDefinitionVariables adds every variable of the definition of ext: its minimal
// polynomial, its operand and its derivative.
func addExtensionDefinitionVariables(ext *Extension, vars map[string]bool) {
	if ext == nil {
		return
	}
	addPolyOverFieldVariables(ext.MinimalPoly, vars)
	for _, r := range []*RationalFunc{ext.Operand, ext.Deriv} {
		if r != nil {
			addRationalFuncVariables(r, vars)
		}
	}
}

// addPolyOverFieldVariables adds the main variable of p and every variable of its coefficients.
func addPolyOverFieldVariables(p *PolyOverField, vars map[string]bool) {
	if p == nil {
		return
	}
	if p.Var != "" {
		vars[p.Var] = true
	}
	addPolyOverFieldCoefficientVariables(p, vars)
}
