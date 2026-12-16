package polynomial

import (
	"fmt"
)

// Re-orienting exponential generators before section 7 runs.
//
// An exponential generator theta = exp(u) and its inverse 1/theta = exp(-u) generate the same
// field with the same derivation, so C(x)(theta, ...) = C(x)(1/theta, ...) as differential
// fields. Which of the two the tower calls its generator is a PRESENTATION choice; Theorem 4.2
// is indifferent to it. The integration pipeline, however, picks orientations for its own
// reasons (it adjoins exp(x) first and writes exp(-x) as 1/exp(x)), and that choice can put a
// generator only in DENOMINATORS -- e.g. int exp(-x) exp(-exp(-2x)) dx becomes t2/t1 over
// t1 = exp(x), t2 = exp(-t1^-2).
//
// DOCUMENTED INCOMPLETENESS (CLAUDE.md section 7). SquareShifts implements Proposition 6.2 only
// when the search variables occur polynomially; the rational case (ErrSquareShiftRationalCase),
// in which "Proposition 6.2's solution set can then have more than one element", is refused.
// Orientation is not a fix for that case: it only removes the instances that are rational
// PURELY because of the presentation. A generator is flipped when every expression that
// involves it -- the integrand and the operands of the generators above it -- is a Laurent
// polynomial in it with only non-positive exponents and at least one negative one. Mixed signs
// (u = theta + 1/theta) and non-monomial denominators are left alone and still reach the refusal,
// which is what the full Proposition 6.2 rational case would have to decide.
//
// The top generator is never flipped: nothing above it has an operand, and flipping it would only
// relabel the powers j -> -j of section 7, changing no outcome but every existing rendering.

// OrientedTower is a purely exponential field rewritten with some generators inverted.
type OrientedTower struct {
	Field *DifferentialField
	// Subst maps each old generator to its image over the new generators: theta or 1/theta'.
	Subst map[string]*RationalFunc
	// Flipped lists the old generators that were inverted.
	Flipped []string
}

// Transport rewrites an element of the old field over the new generators.
func (o *OrientedTower) Transport(r *RationalFunc) (*RationalFunc, error) {
	if r == nil {
		return nil, fmt.Errorf("OrientedTower.Transport: nil element")
	}
	out := r
	for from, to := range o.Subst {
		if !rationalFuncDependsOnVar(out, from) {
			continue
		}
		out = substituteVarInRationalFunc(out, from, to)
		if out == nil {
			return nil, fmt.Errorf("OrientedTower.Transport: substituting %q failed", from)
		}
	}
	return out.Simplify(), nil
}

// OrientExponentialGenerators inverts every non-top generator that occurs only with negative
// exponents in gamma and in the operands above it. When nothing needs flipping the field is
// returned unchanged. A field that is not purely exponential is returned unchanged too; the
// hypothesis check downstream reports it.
func OrientExponentialGenerators(field *DifferentialField, gamma *RationalFunc) (*OrientedTower, error) {
	identity := func() *OrientedTower {
		subst := make(map[string]*RationalFunc, len(field.Extensions))
		for _, ext := range field.Extensions {
			subst[ext.Var] = NewRationalFunc(NewPolyVar(ext.Var), polyOne).Simplify()
		}
		return &OrientedTower{Field: field, Subst: subst}
	}
	if field == nil {
		return nil, fmt.Errorf("OrientExponentialGenerators: nil field")
	}
	if gamma == nil {
		return nil, fmt.Errorf("OrientExponentialGenerators: nil integrand")
	}
	tower, err := AnalyzePurelyExponentialTower(field)
	if err != nil {
		return identity(), nil
	}

	exts := field.Extensions
	flip := make(map[string]bool)
	for i := 0; i+1 < len(exts); i++ {
		theta := exts[i].Var
		exprs := []*RationalFunc{gamma.Simplify()}
		inOperand := false
		for _, above := range exts[i+1:] {
			op := above.Operand.Simplify()
			if rationalFuncDependsOnVar(op, theta) {
				inOperand = true
			}
			exprs = append(exprs, op)
		}
		if !inOperand {
			continue
		}
		if sscOnlyNegativePowers(exprs, theta) {
			flip[theta] = true
		}
	}
	if len(flip) == 0 {
		return identity(), nil
	}

	used := map[string]bool{field.BaseVar: true}
	for _, ext := range exts {
		used[ext.Var] = true
	}
	out := NewDifferentialField(field.BaseVar)
	out.ConstField = field.ConstField
	subst := make(map[string]*RationalFunc, len(exts))
	var flipped []string

	for _, ext := range exts {
		op := ext.Operand
		for from, to := range subst {
			if !rationalFuncDependsOnVar(op, from) {
				continue
			}
			op = substituteVarInRationalFunc(op, from, to)
			if op == nil {
				return nil, fmt.Errorf("OrientExponentialGenerators: rewriting the operand of %q failed", ext.Var)
			}
		}
		op = op.Simplify()
		if flip[ext.Var] {
			name := freshOrientationName(used, ext.Var)
			used[name] = true
			if err := out.AddExpExtension(rationalZero.Sub(op).Simplify(), name); err != nil {
				return nil, fmt.Errorf("OrientExponentialGenerators: adjoining exp(-(%s)): %w", op.String(), err)
			}
			subst[ext.Var] = NewRationalOne().Div(NewRationalFunc(NewPolyVar(name), polyOne)).Simplify()
			flipped = append(flipped, ext.Var)
			continue
		}
		name := ext.Var
		if err := out.AddExpExtension(op, name); err != nil {
			return nil, fmt.Errorf("OrientExponentialGenerators: carrying %q: %w", ext.Var, err)
		}
		subst[ext.Var] = NewRationalFunc(NewPolyVar(name), polyOne).Simplify()
	}

	// Same field, written differently: every old generator's image must obey its defining
	// equation over the new derivation.
	if err := verifyRepairSubstitution(tower, out, subst); err != nil {
		return nil, fmt.Errorf("OrientExponentialGenerators: %w", err)
	}
	return &OrientedTower{Field: out, Subst: subst, Flipped: flipped}, nil
}

// sscOnlyNegativePowers reports whether every expression that involves theta is a Laurent
// polynomial in theta whose exponents are all <= 0, and at least one expression has a negative
// exponent. A non-monomial denominator in theta disqualifies the flip.
func sscOnlyNegativePowers(exprs []*RationalFunc, theta string) bool {
	sawNegative := false
	for _, r := range exprs {
		if r == nil || !rationalFuncDependsOnVar(r, theta) {
			continue
		}
		lo, hi, ok := sscLaurentExponentRange(r, theta)
		if !ok || hi > 0 {
			return false
		}
		if lo < 0 {
			sawNegative = true
		}
	}
	return sawNegative
}

// sscLaurentExponentRange returns the least and greatest exponent of theta in r when r is a
// Laurent polynomial in theta (its reduced denominator is a single power of theta times a
// theta-free factor).
func sscLaurentExponentRange(r *RationalFunc, theta string) (int, int, bool) {
	r = r.Simplify()
	den := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(r.Den, theta))
	num := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(r.Num, theta))
	if den.IsZero() {
		return 0, 0, false
	}
	denPow := -1
	for k := 0; k <= den.Degree(); k++ {
		c := getCoeffAtDegree(den, k)
		if c == nil || c.IsZero() {
			continue
		}
		if denPow >= 0 {
			return 0, 0, false // more than one term: not a monomial in theta
		}
		denPow = k
	}
	if denPow < 0 {
		return 0, 0, false
	}
	if num.IsZero() {
		return 0, 0, true
	}
	lo := -1
	for k := 0; k <= num.Degree(); k++ {
		c := getCoeffAtDegree(num, k)
		if c != nil && !c.IsZero() {
			lo = k
			break
		}
	}
	return lo - denPow, num.Degree() - denPow, true
}

// freshOrientationName picks an unused name for an inverted generator.
func freshOrientationName(used map[string]bool, basedOn string) string {
	for i := 1; ; i++ {
		candidate := fmt.Sprintf("inv%d_%s", i, basedOn)
		if !used[candidate] {
			return candidate
		}
	}
}
