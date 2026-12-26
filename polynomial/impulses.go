package polynomial

import (
	"errors"
	"fmt"
	"math/cmplx"
	"slices"
	"strings"

	"ferratica/ast"
)

// Impulses. dirac(t) is the unit impulse: the integral of m(t)*dirac(t - p) over an interval with p in
// its interior is m(p), for a function m that is continuous at p. For a real a != 0
//
//	m(t)*dirac(a*t + b) = m(p)/|a| * dirac(t - p),   p = -b/a,
//
// so an expression that is linear in its impulses is a function plus a sum of w*dirac(t - p), which
// splitImpulses finds. An impulse is written dirac; delta and impulse are read as well.

// impulseHead is the name under which results print an impulse.
const impulseHead = "dirac"

// impulse is weight*dirac(variable - at).
type impulse struct{ at, weight string }

// ErrImpulse marks an expression with an impulse in it that could not be used. It is no statement about
// whether the result exists.
var ErrImpulse = errors.New("the impulse could not be used")

func impulseDeclined(format string, a ...any) error {
	return fmt.Errorf("%w: %s", ErrImpulse, fmt.Sprintf(format, a...))
}

func isImpulseCall(c *ast.CallExpr) bool {
	return c.Callee != nil && len(c.Args) == 1 && laplaceImpulseCallName(c.Callee.Name)
}

// holdsImpulse reports an impulse whose argument has the variable in it.
func holdsImpulse(e ast.Expr, variable string) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool { return isImpulseCall(c) && containsVariable(c, variable) })
}

// splitImpulses writes e as rest plus impulses, one for each point. v knows the signs of the symbols.
func splitImpulses(v *dfEnv, e ast.Expr, variable string) (rest ast.Expr, impulses []impulse, err error) {
	names := map[string]string{} // the text of a call to its symbol
	used := identifiersIn(ast.Format(e), variable)
	var calls []*ast.CallExpr
	var symbols []string // of the calls, in the same order
	var hide func(ast.Expr) ast.Expr
	hide = func(n ast.Expr) ast.Expr {
		switch n := n.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: hide(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: hide(n.Left), Right: hide(n.Right)}
		case *ast.CallExpr:
			if !isImpulseCall(n) || !containsVariable(n, variable) {
				return n // an impulse inside another function stays, and is found below
			}
			key := ast.Format(n)
			if _, seen := names[key]; !seen {
				calls = append(calls, n)
				names[key] = unusedSymbol(fmt.Sprintf("Z_%d", len(calls)), used)
				symbols = append(symbols, names[key])
			}
			return ast.NewVariable(names[key])
		}
		return n
	}
	rest = hide(e)
	if holdsImpulse(rest, variable) {
		return nil, nil, impulseDeclined("it stands inside another function")
	}
	for i, call := range calls {
		coefficient, others, ok := affineInSymbol(rest, symbols[i])
		if !ok || slices.ContainsFunc(symbols, func(s string) bool { return containsVariable(coefficient, s) }) {
			return nil, nil, impulseDeclined("the expression is not linear in %s", ast.Format(call))
		}
		rest = others
		one, err := impulseOf(v, call, coefficient, variable)
		if err != nil {
			return nil, nil, err
		}
		if at := slices.IndexFunc(impulses, func(o impulse) bool { return symbolicIsZero("(" + o.at + ")-(" + one.at + ")") }); at >= 0 {
			if impulses[at].weight, err = SimplifyExactString("(" + impulses[at].weight + ")+(" + one.weight + ")"); err != nil {
				return nil, nil, err
			}
			continue
		}
		impulses = append(impulses, one)
	}
	impulses = slices.DeleteFunc(impulses, func(o impulse) bool { return o.weight == "0" })
	return rewriteNeutralElements(rest), impulses, nil
}

// impulseOf is coefficient*dirac(a*t + b) as weight*dirac(t - p).
func impulseOf(v *dfEnv, call *ast.CallExpr, coefficient ast.Expr, variable string) (impulse, error) {
	none := impulse{}
	a, b, ok := affineInSymbol(call.Args[0], variable)
	if !ok || containsVariable(a, variable) || containsVariable(b, variable) {
		return none, impulseDeclined("the argument of %s is not linear in %s", ast.Format(call), variable)
	}
	sign := 0
	if _, decided := dfTry(func() { sign = v.sign(v.fromAST(a)) }); !decided || sign == 0 {
		return none, impulseDeclined("the sign of %s is not known", plainForm(ast.Format(a)))
	}
	at := plainForm("-(" + ast.Format(b) + ")/(" + ast.Format(a) + ")")
	if simple, err := SimplifyExactString(at); err == nil {
		at = simple
	}
	smooth, ok := impulseContinuousAt(v, coefficient, variable, at)
	if !ok {
		return none, impulseDeclined("%s was not shown to be continuous at %s = %s", plainForm(ast.Format(coefficient)), variable, at)
	}
	value, err := SubsExprString("("+ast.Format(smooth)+")", map[string]string{variable: "(" + at + ")"})
	if err != nil {
		return none, err
	}
	scale := ast.Format(a)
	if sign < 0 {
		scale = "-(" + scale + ")"
	}
	weight, err := SimplifyExactString("(" + value + ")/(" + scale + ")")
	if err != nil {
		return none, err
	}
	return impulse{at, weight}, nil
}

// impulseContinuousAt reports that a function has a finite value at the point and does not jump there.
// It returns the function with each step and sign replaced by its value around the point. A function by
// cases, and one with a whole part, is not looked into.
func impulseContinuousAt(v *dfEnv, e ast.Expr, variable, at string) (ast.Expr, bool) {
	if !containsVariable(e, variable) {
		return e, true
	}
	here := func(e ast.Expr) (string, bool) {
		text, err := SubsExprString("("+ast.Format(e)+")", map[string]string{variable: "(" + at + ")"})
		return text, err == nil
	}
	smooth := true
	e = mapExprAST(e, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil || !containsVariable(c, variable) {
			return n
		}
		step := laplaceStepCallName(strings.ToLower(c.Callee.Name))
		switch {
		case len(c.Args) == 1 && (step || isSignLikeName(c.Callee.Name)):
			if text, ok := here(c.Args[0]); ok {
				if sign, known := impulseSide(v, text, "0"); known && sign != 0 {
					if step && sign < 0 {
						return listInteger(0)
					}
					return listInteger(int64(sign))
				}
			}
			smooth = false
		case ast.IsPiecewiseCall(c), slices.Contains(limitJumpNames, stepFunctionName(c)), diffUndefinedFunction(c.Callee.Name):
			smooth = false
		}
		return n
	})
	if !smooth {
		return nil, false
	}
	text, ok := here(e)
	if !ok {
		return nil, false
	}
	z, ok := dsolveNumericValue(text, variable, dsolveGenericBindings(variable, text))
	return e, ok && !cmplx.IsNaN(z) && !cmplx.IsInf(z) && cmplx.Abs(z) < 1e100
}

// impulseSide is the sign of a - b, both texts, with ok = false when it is not known.
func impulseSide(v *dfEnv, a, b string) (sign int, ok bool) {
	p, okA := v.readForm(a)
	q, okB := v.readForm(b)
	if !okA || !okB {
		return 0, false
	}
	gap := v.sub(p, q)
	if gap.isZero() {
		return 0, true
	}
	_, decided := dfTry(func() { sign = v.sign(gap) })
	return sign, decided && sign != 0
}

// ---- integrals ----

// integrateImpulses is an antiderivative of an integrand with impulses: that of the rest, plus
// w*heaviside(x - p) for each w*dirac(x - p).
func integrateImpulses(parsed ast.Expr, expr, variable string, params []string, mode AlgebraicLogDisplayMode) (*IntegrationOutcome, error) {
	rest, impulses, err := splitImpulses(newPwEnv(), parsed, variable)
	if err != nil {
		return nil, err
	}
	text := ast.Format(rest)
	if symbolicIsZero(text) {
		text = "0"
	}
	outcome, err := integrateStringOutcome(text, variable, params, mode)
	if err != nil {
		return nil, err
	}
	if outcome.Status != IntegrationStatusSuccess || classifyAnswerCheck(outcome) == answerCheckNoAnswer {
		return nil, impulseDeclined("no antiderivative of the rest, %s, was found", text)
	}
	whole := *outcome
	whole.Expr, whole.Variable = expr, variable
	whole.ExactResult, whole.Trace, whole.Derivation = nil, nil, nil
	if len(impulses) > 0 {
		whole.Semantics = IntegrationSemanticCertifiedSpecialFunction // the step is not elementary
	}
	sum := ""
	if text != "0" {
		sum = outcome.Formatted
	}
	whole.Formatted = addImpulseSteps(sum, impulses, variable, func(o impulse) string { return o.weight })
	return &whole, nil
}

// addImpulseSteps is base plus heaviside(variable - at)*factor for each impulse; base "" is 0.
func addImpulseSteps(base string, impulses []impulse, variable string, factor func(impulse) string) string {
	text := base
	for _, one := range impulses {
		if text != "" {
			text += " + "
		}
		f := factor(one)
		step := "heaviside(" + plainForm(variable+"-("+one.at+")") + ")"
		if f == "1" {
			text += step
		} else {
			text += dsolveProductText(step, f)
		}
	}
	if text == "" {
		return "0"
	}
	return TidyDisplayString(text)
}

// definiteWithImpulses is a definite integral with impulses in the integrand: each one between the
// bounds adds its weight. One at a bound is declined, since half, all or none of it could count.
func definiteWithImpulses(parsed ast.Expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, error) {
	v := newPwEnv()
	rest, impulses, err := splitImpulses(v, parsed, variable)
	if err != nil {
		return nil, fmt.Errorf("definite integration declined: %w", err)
	}
	side := func(a, b string) (int, bool) { // the sign of a - b, one of which can be infinite
		for i, bound := range []string{a, b} {
			if isInfiniteBound(bound) {
				sign := 1 - 2*i
				if strings.HasPrefix(strings.TrimSpace(bound), "-") {
					sign = -sign
				}
				return sign, true
			}
		}
		return impulseSide(v, a, b)
	}
	total := ""
	for _, one := range impulses {
		above, okLow := side(one.at, lower)
		below, okHigh := side(upper, one.at)
		switch {
		case okLow && above == 0 || okHigh && below == 0:
			return nil, fmt.Errorf("definite integration declined: the impulse at %s = %s is at an end of the interval, where its integral depends on the convention", variable, one.at)
		case !okLow || !okHigh:
			return nil, fmt.Errorf("definite integration declined: whether the impulse at %s = %s is in the interval is not known", variable, one.at)
		case above > 0 && below > 0:
			total += "+(" + one.weight + ")"
		case above < 0 && below < 0: // from right to left
			total += "-(" + one.weight + ")"
		}
	}
	report := &DefiniteIntegralReport{Value: "0"}
	if text := ast.Format(rest); !symbolicIsZero(text) {
		if report, err = definiteIntegrateRoutes(text, variable, lower, upper, given, tracer); err != nil {
			return nil, err
		}
		if report.Convergence == DefiniteDivergent {
			return report, nil
		}
	}
	out := *report
	out.Antiderivative, out.Method = "", DefiniteMethodImpulses
	if total != "" {
		if out.Value, err = SimplifyExactString("(" + report.Value + ")" + total); err != nil {
			return nil, err
		}
	}
	return &out, nil
}

// ---- the Laplace transform ----

// laplaceImpulseProduct is the transform of m(t)*dirac(a*t + b) at any point p whose sign is known:
// m(p)/|a|*exp(-p*s) for p > 0, and 0 for p < 0. The impulse at p = 0 counts in full, as in
// laplaceImpulseTransform.
func laplaceImpulseProduct(expr ast.Expr, timeVar, transformVar string) (string, bool) {
	if !holdsImpulse(expr, timeVar) || containsVariable(expr, transformVar) {
		return "", false
	}
	v := newPwEnv()
	rest, impulses, err := splitImpulses(v, expr, timeVar)
	if err != nil || !symbolicIsZero(ast.Format(rest)) {
		return "", false
	}
	out := "0"
	for _, one := range impulses {
		sign, ok := impulseSide(v, one.at, "0")
		if !ok {
			return "", false
		}
		if sign < 0 {
			continue
		}
		term := one.weight
		if sign > 0 {
			term = TidyDisplayString("(" + one.weight + ")*exp(" + plainForm("-("+one.at+")*"+transformVar) + ")")
		}
		if out == "0" {
			out = term
		} else {
			out = dsolveJoinSum(out, term)
		}
	}
	return out, true
}

// ---- differential equations ----

// An impulse w*dirac(t - p) on the right side of a_n*y^(n) + ... + a_0*y = g leaves y and its
// derivatives below n-1 continuous at p, and adds w/a_n(p) to the derivative of the order n-1. So
//
//	y = Y + sum of heaviside(t - p)*h(t),
//
// with Y the solution without the impulses and h the solution of the homogeneous equation with
// h^(n-1)(p) = w/a_n(p) and the lower derivatives 0 there (Kreyszig Sec. 6.4).

// dsolveWithImpulses solves a linear equation with impulses on the right side. Conditions at a point
// beyond p are carried over to Y; those at p itself hold just before the impulse.
func dsolveWithImpulses(residual ast.Expr, depName, variable string, conditions []ODECondition) (*DSolveSolution, error) {
	v := newPwEnv()
	rest, impulses, err := splitImpulses(v, residual, variable)
	if err != nil {
		return nil, err
	}
	general, err := dsolveExplicitString(ast.Format(rest), depName, variable, nil)
	if err != nil {
		return nil, fmt.Errorf("without the impulses: %w", err)
	}
	n := general.Order
	for _, one := range impulses {
		if weight, err := parseStandaloneExpr(one.weight); err != nil || containsSymbolName(weight, depName) || holdsCallNamed(weight, depName) {
			return nil, impulseDeclined("only the terms without %s can have impulses", depName)
		}
	}
	if !dsolveLinearFamily(general.Type) || len(general.Solutions) != 1 || n < 1 {
		return nil, impulseDeclined("only a linear equation can have impulses")
	}
	coefficients, homogeneous, err := dsolveHomogeneousPart(rest, depName, variable, n)
	if err != nil {
		return nil, err
	}
	constant := !slices.ContainsFunc(coefficients, func(a ast.Expr) bool { return containsVariable(a, variable) })

	needs := slices.Clone(general.ValidWhere)
	responses := map[string]string{}
	for _, one := range impulses {
		start := one.at
		if constant { // a function of the time since p
			start = "0"
		}
		leading, ok := impulseContinuousAt(v, coefficients[n], variable, one.at)
		if !ok {
			return nil, impulseDeclined("%s was not shown to be continuous at %s = %s", plainForm(ast.Format(coefficients[n])), variable, one.at)
		}
		lead, err := SubsExprString("("+ast.Format(leading)+")", map[string]string{variable: "(" + one.at + ")"})
		if err != nil {
			return nil, err
		}
		// The equation is residual = 0, so the impulse on the right side has the opposite sign.
		jump, err := SimplifyExactString("-(" + one.weight + ")/(" + lead + ")")
		if err != nil {
			return nil, impulseDeclined("the coefficient of the highest derivative is 0 or undefined at %s = %s", variable, one.at)
		}
		from := make([]ODECondition, n)
		for k := range from {
			from[k] = ODECondition{Order: k, Point: start, Value: "0"}
		}
		from[n-1].Value = jump
		h, err := dsolveExplicitString(homogeneous, depName, variable, from)
		if err != nil {
			return nil, fmt.Errorf("the response to the impulse at %s = %s: %w", variable, one.at, err)
		}
		if len(h.Solutions) != 1 {
			return nil, impulseDeclined("the response to the impulse at %s = %s was not found", variable, one.at)
		}
		response := plainForm(h.Solutions[0])
		if constant && one.at != "0" {
			if response, err = SubsExprString(response, map[string]string{variable: "(" + variable + "-(" + one.at + "))"}); err != nil {
				return nil, err
			}
			response = simplerArguments(response)
		}
		responses[one.at] = response
		needs = append(needs, h.ValidWhere...)
	}

	out := general
	if len(conditions) > 0 {
		given := slices.Clone(conditions)
		for j, c := range conditions {
			for _, one := range impulses {
				side, known := impulseSide(v, c.Point, one.at)
				if !known {
					return nil, impulseDeclined("whether %s is beyond the impulse at %s = %s is not known", c.Point, variable, one.at)
				}
				if side == 0 {
					needs = append(needs, "conditions just before "+variable+" = "+one.at)
				}
				if side <= 0 {
					continue
				}
				d := responses[one.at]
				for range c.Order {
					if d, err = DiffExprString(d, variable); err != nil {
						return nil, err
					}
				}
				if d, err = SubsExprString(d, map[string]string{variable: "(" + c.Point + ")"}); err != nil {
					return nil, err
				}
				given[j].Value = "(" + given[j].Value + ")-(" + d + ")"
			}
			if given[j].Value != c.Value {
				if simple, err := SimplifyExactString(given[j].Value); err == nil {
					given[j].Value = simple
				}
			}
		}
		if out, err = dsolveExplicitString(ast.Format(rest), depName, variable, given); err != nil {
			return nil, err
		}
		if len(out.Solutions) != 1 {
			return nil, impulseDeclined("the conditions do not give one solution")
		}
		needs = append(needs, out.ValidWhere...)
	}
	base := out.Solutions[0]
	if symbolicIsZero(base) {
		base = ""
	}
	whole := *out
	whole.Singular, whole.ValidWhere = nil, nil
	for _, c := range needs {
		if !slices.Contains(whole.ValidWhere, c) {
			whole.ValidWhere = append(whole.ValidWhere, c)
		}
	}
	whole.Solutions = []string{addImpulseSteps(base, impulses, variable, func(o impulse) string { return responses[o.at] })}
	return &whole, nil
}

// dsolveHomogeneousPart is the coefficients a_0 to a_n of a linear residual and the text of the
// equation without its free term.
func dsolveHomogeneousPart(residual ast.Expr, depName, variable string, n int) ([]ast.Expr, string, error) {
	values := make([]ast.Expr, n+1)
	names := make([]string, n+1)
	used := identifiersIn(ast.Format(residual), depName, variable)
	for k := range values {
		names[k] = unusedSymbol(fmt.Sprintf("Y_%d", k), used)
		values[k] = ast.NewVariable(names[k])
	}
	plain, err := dsolveSubstituteSolution(residual, depName, variable, &values)
	if err != nil {
		return nil, "", err
	}
	if len(values) != n+1 {
		return nil, "", impulseDeclined("the order of the equation changes")
	}
	coefficients := make([]ast.Expr, n+1)
	var terms []string
	for k, name := range names {
		a, others, ok := affineInSymbol(plain, name)
		if !ok || slices.ContainsFunc(names, func(s string) bool { return containsVariable(a, s) }) {
			return nil, "", impulseDeclined("only a linear equation can have impulses")
		}
		plain = others
		coefficients[k] = dsolveFoldConstants(rewriteNeutralElements(a))
		text := ast.Format(coefficients[k])
		if symbolicIsZero(text) {
			continue
		}
		derivative := depName + "(" + variable + ")"
		if k > 0 {
			derivative = fmt.Sprintf("diff(%s, %s, %d)", derivative, variable, k)
		}
		terms = append(terms, "("+text+")*"+derivative)
	}
	slices.Reverse(terms)
	return coefficients, strings.Join(terms, " + "), nil
}
