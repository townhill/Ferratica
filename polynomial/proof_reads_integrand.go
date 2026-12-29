package polynomial

// A proof is about the field element, and the field element must be the integrand (Ferratica-s180n).
//
// The builder writes the integrand as an element of a differential field, and there it takes roots: sqrt(cos(1)^2) becomes
// cos(1) or -cos(1), whichever root the factorization finds, and cbrt(-1) becomes -1 although its principal value is
// (1+i*sqrt(3))/2. An answer survives a wrong choice, because it is compared with the integrand afterwards. A proof that
// there is no elementary integral does not: for 1/(sqrt(cos(1)^2)-cos(1)+x*log(x)) the core proved one about
// 1/(-2*cos(1)+x*log(x)), and the integrand is 1/(x*log(x)).
//
// The integrand is a function of a real variable with principal values (user decision, Ferratica-k0co7). A choice
// of root is legitimate when it is the principal one on an interval: there the element is the integrand, and an
// antiderivative on the whole line would restrict to one on the interval. So the element and the integrand are compared at
// real points, for parameters of either sign, and a proof is dropped when for some parameters they are both defined and
// agree nowhere. Agreement at a point where both are analytic extends to an interval only if it is not a coincidence, so
// this can only reject a proof; what makes one valid is the exact work that found it.
//
// Two values that agree at float64 are compared again at 256 bits (valuesDifferSlightly): in
// 10^12+exp(x)/x*(sqrt(cos(1)^2)-cos(1)) the part with the wrong root is small, and the proof is about nothing else
// (Ferratica-06h36).

import (
	"math"
	"math/cmplx"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// realLineAgreementTol bounds the relative difference of two float64 values of the same number.
const realLineAgreementTol = 1e-8

// agreeOnPartOfRealLine reports whether f and g take the same value at a real point, for each parameter set that gives
// both a value somewhere.
func agreeOnPartOfRealLine(f, g ast.Expr, variable string) bool {
	names := radicalTransportParams(variable, f, g) // without e: the element spells Euler's number exp(1)
	if len(names) > ihRealAxisMaxNames {
		return true // not examined
	}
	for _, binding := range append(ihRealParamSets(names), radicalTransportBindings(names)...) {
		if compared, agree := agreementAt(f, g, variable, binding); compared && !agree {
			return false
		}
	}
	return true
}

func agreementAt(f, g ast.Expr, variable string, binding map[string]complex128) (compared, agree bool) {
	for _, x := range ihRealAxisPoints {
		env := preExactEvalEnv(variable, binding, complex(x, 0))
		env[cdRealAxisKey] = 0
		a, errA := cdEval(f, variable, env)
		b, errB := cdEval(g, variable, env)
		if errA != nil || errB != nil || !preExactFiniteComplex(a.v) || !preExactFiniteComplex(b.v) {
			continue
		}
		compared = true
		if cmplx.Abs(a.v-b.v) <= realLineAgreementTol*math.Max(cmplx.Abs(a.v), cmplx.Abs(b.v)) &&
			!valuesDifferSlightly(f, g, variable, binding, x) {
			return true, true
		}
	}
	return compared, false
}

// proofReadsIntegrand reports whether element, which the core worked on, is the integrand expr on a part of the real line.
func proofReadsIntegrand(expr string, element *RationalFunc, builder *FieldBuilder, variable string) bool {
	typed, errs := parser.Parse(expr)
	if len(errs) > 0 || typed == nil {
		return true
	}
	read, ok := builder.rationalFuncAST(element)
	return !ok || agreeOnPartOfRealLine(rewriteHyperbolicReciprocals(typed), rewriteHyperbolicReciprocals(read), variable)
}

// claimsNoElementaryIntegral reports whether r carries a proof about its integrand.
func (r *IntegrationResult) claimsNoElementaryIntegral() bool {
	return r != nil && !r.IsElementary && (strings.TrimSpace(r.NonElementaryReason) != "" || r.residueCriterionProof != "")
}
