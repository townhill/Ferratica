package polynomial

import (
	"fmt"
	"sort"
	"strings"
)

func exactDividePolyOverField(context string, dividend, divisor *PolyOverField) (*PolyOverField, error) {
	dividend = normalizePolyOverFieldInput(dividend)
	divisor = normalizePolyOverFieldInput(divisor)
	if divisor == nil || divisor.IsZero() {
		return nil, fmt.Errorf("%s: exact division by zero\n%s", context, exactDivisionDiagnostic(context, dividend, divisor, nil, nil))
	}
	if dividend == nil || dividend.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if divisor.Degree() == 0 {
		q, err := dividend.DivByCoeff(divisor.LeadingCoeff())
		if err != nil {
			return nil, fmt.Errorf("%s: exact division by coefficient failed: %w\n%s", context, err, exactDivisionDiagnostic(context, dividend, divisor, nil, nil))
		}
		return normalizePolyOverFieldInput(q), nil
	}
	q, r, err := PolyDivide(dividend, divisor)
	if err != nil {
		return nil, fmt.Errorf("%s: exact division failed: %w\n%s", context, err, exactDivisionDiagnostic(context, dividend, divisor, q, r))
	}
	if r != nil && !r.IsZero() {
		return nil, fmt.Errorf("%s: exact division not exact\n%s", context, exactDivisionDiagnostic(context, dividend, divisor, q, r))
	}
	return q, nil
}

func polyOverFieldDivides(dividend, divisor *PolyOverField) bool {
	dividend = normalizePolyOverFieldInput(dividend)
	divisor = normalizePolyOverFieldInput(divisor)
	if dividend == nil || divisor == nil || divisor.IsZero() {
		return false
	}
	if divisor.Degree() == 0 {
		return true
	}
	_, r, err := PolyDivide(dividend, divisor)
	return err == nil && (r == nil || r.IsZero())
}

func normalizeGCDForExactDivision(g *PolyOverField) (*PolyOverField, error) {
	g = normalizePolyOverFieldInput(g)
	if g.IsZero() {
		return g, nil
	}
	if g.Degree() == 0 {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	var err error
	g, err = g.PrimitivePart()
	if err != nil {
		return nil, err
	}
	if g.Degree() == 0 {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	if lc := g.LeadingCoeff(); lc != nil && !lc.IsOne() {
		g, err = g.DivByCoeff(lc)
		if err != nil {
			return nil, err
		}
	}
	return normalizePolyOverFieldInput(g), nil
}

func exactDivisionDiagnostic(context string, dividend, divisor, quotient, remainder *PolyOverField) string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s diagnostic:\n", context)
	fmt.Fprintf(&b, "  dividend: %s\n", polyOverFieldForDiagnostic(dividend))
	fmt.Fprintf(&b, "  divisor: %s\n", polyOverFieldForDiagnostic(divisor))
	fmt.Fprintf(&b, "  quotient candidate: %s\n", polyOverFieldForDiagnostic(quotient))
	fmt.Fprintf(&b, "  remainder: %s\n", polyOverFieldForDiagnostic(remainder))
	fmt.Fprintf(&b, "  dividend coefficient domain: %s\n", coefficientDomainSummary(dividend))
	fmt.Fprintf(&b, "  divisor coefficient domain: %s", coefficientDomainSummary(divisor))
	return b.String()
}

func polyOverFieldForDiagnostic(p *PolyOverField) string {
	if p == nil {
		return "<nil>"
	}
	return fmt.Sprintf("var=%q degree=%d poly=%s", p.Var, p.Degree(), p.String())
}

func coefficientDomainSummary(p *PolyOverField) string {
	if p == nil {
		return "<nil>"
	}
	vars := make(map[string]bool)
	collectPolyOverFieldCoeffVars(p, vars)
	ordered := make([]string, 0, len(vars))
	for v := range vars {
		ordered = append(ordered, v)
	}
	sort.Strings(ordered)

	var radical, trig, logLike, extension bool
	for _, v := range ordered {
		lower := strings.ToLower(v)
		if strings.HasPrefix(lower, "y") {
			radical = true
			extension = true
		}
		if strings.HasPrefix(lower, "u") || strings.Contains(lower, "sin") ||
			strings.Contains(lower, "cos") || strings.Contains(lower, "tan") {
			trig = true
			extension = true
		}
		if strings.HasPrefix(lower, "l") || strings.Contains(lower, "log") {
			logLike = true
			extension = true
		}
		if isInternalExtensionName(lower) {
			extension = true
		}
	}
	return fmt.Sprintf("poly_var=%q coeff_vars=%v radicals=%t trig=%t logs=%t extension_generators=%t",
		p.Var, ordered, radical, trig, logLike, extension)
}

func collectPolyOverFieldCoeffVars(p *PolyOverField, vars map[string]bool) {
	if p == nil {
		return
	}
	collectRationalFuncVars(p.Const, vars)
	for t := p.Head; t != nil; t = t.Next {
		collectRationalFuncVars(t.Coeff, vars)
	}
}

func collectRationalFuncVars(r *RationalFunc, vars map[string]bool) {
	if r == nil {
		return
	}
	for _, v := range collectPolyVariables(r.Num) {
		vars[v] = true
	}
	for _, v := range collectPolyVariables(r.Den) {
		vars[v] = true
	}
}

func isInternalExtensionName(name string) bool {
	if len(name) < 2 {
		return false
	}
	prefix := name[0]
	if prefix != 'y' && prefix != 'u' && prefix != 't' && prefix != 'l' && prefix != 'c' && prefix != 'z' {
		return false
	}
	for _, r := range name[1:] {
		if r < '0' || r > '9' {
			return false
		}
	}
	return true
}
