package polynomial

import (
	"errors"
	"fmt"
	"regexp"
	"strings"
)

// Open placeholders (Ferratica-ghs4w).
//
// The builder gives PolyGamma(n, u) the derivative PolyGamma(n+1, u)*D(u) (the definition of psi^(n),
// NIST Handbook 5.15), and the Kummer functions D M(a,b,z) = (a/b)*M(a+1,b+1,z)*D(z) and
// D U(a,b,z) = -a*U(a+1,b+1,z)*D(z) (NIST 13.3.15, 13.3.22). The successor is a symbol s of the field.
// Unless the integrand names it too, D(s) is not in the field, and the tower records D(s) = 0 only as a
// placeholder (Extension.OpenDerivative).
//
// Let D' be the true derivation, on the field with D'(s) adjoined. D and D' agree on every element that
// does not contain s, so an answer g free of s has D'(g) = D(g) and is an antiderivative as computed. An
// answer that contains s has D'(g) = D(g) + (dg/ds)*D'(s), and the core tested D(g) alone: it returned
// int digamma(x) = x*Digamma(x) - (1/2)*x^2*PolyGamma(1, x). "No elementary integral" over the field with
// the false constant s says nothing about the true field either. Both are declines, never a verdict.

// openPlaceholderDecline returns the undecided error for a core result over a field with an open
// placeholder, unless the result is an answer free of every such symbol.
func openPlaceholderDecline(result *IntegrationResult, field *DifferentialField) error {
	open := field.openPlaceholderVars()
	if len(open) == 0 || result == nil {
		return nil
	}
	if !result.IsElementary {
		return fmt.Errorf("%w: Integrate: the field holds %s, whose derivative is not in the field, so its verdict is not one for the integrand",
			ErrRischDEUndecided, strings.Join(open, ", "))
	}
	text := integrationResultText(result)
	for _, v := range open {
		if regexp.MustCompile(`(^|[^A-Za-z0-9_])` + regexp.QuoteMeta(v) + `($|[^A-Za-z0-9_])`).MatchString(text) {
			return fmt.Errorf("%w: Integrate: the result contains %s, whose derivative is not in the field",
				ErrRischDEUndecided, v)
		}
	}
	return nil
}

// integrationResultText prints every part of a result that can carry a generator of the field.
func integrationResultText(r *IntegrationResult) string {
	var b strings.Builder
	add := func(parts ...fmt.Stringer) {
		for _, p := range parts {
			// A typed nil pointer in the interface is skipped by its own String method or here.
			if p == nil {
				continue
			}
			b.WriteString(p.String())
			b.WriteByte('\n')
		}
	}
	logPart := func(lp LogPart) {
		for _, p := range []*PolyOverField{lp.CoeffPoly, lp.ArgPoly, lp.RootCoeffPoly} {
			if p != nil {
				add(p)
			}
		}
		if lp.AlgebraicCoeff != nil {
			b.WriteString(fmt.Sprintf("%v\n", lp.AlgebraicCoeff))
		}
	}
	for _, p := range []*PolyOverField{r.RationalPartNum, r.RationalPartDen} {
		if p != nil {
			add(p)
		}
	}
	for _, lp := range r.LogParts {
		logPart(lp)
	}
	for _, ep := range r.ExpLogParts {
		logPart(ep.LogPart)
	}
	for _, terms := range [][]*RealLogTerm{r.RealLogParts, r.ArctanParts} {
		for _, t := range terms {
			if t == nil {
				continue
			}
			for _, rf := range []*RationalFunc{t.Coeff, t.Arg} {
				if rf != nil {
					add(rf)
				}
			}
		}
	}
	if r.NonElementaryPart != nil {
		add(r.NonElementaryPart)
	}
	return b.String()
}

// openPlaceholderFailure makes a failure of the core over a field with an open placeholder a decline. The
// sub-algorithms meet the symbol as a primitive with D(t) = 0 ("Dt is zero"), a case they do not have
// because no true tower has it; the failure says nothing about the integrand.
func openPlaceholderFailure(err error, field *DifferentialField) error {
	if err == nil || errors.Is(err, ErrRischDEUndecided) || field == nil {
		return err
	}
	open := field.openPlaceholderVars()
	if len(open) == 0 {
		return err
	}
	return fmt.Errorf("%w: Integrate: the field holds %s, whose derivative is not in the field: %w",
		ErrRischDEUndecided, strings.Join(open, ", "), err)
}
