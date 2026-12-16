package polynomial

import (
	"fmt"
	"math/big"
)

// FieldBuilder side of the tangent structure theorem (Ferratica-0y53q.2). The decision and
// the rational rewrite are in tangent_structure.go; this file adds what only the builder can do:
//
//   - re-base an existing tangent generator tan(a) on the smaller angle a/q when a new tangent
//     needs it (tan(x/2) after tan(x), tan(x) after tan(3x)), rewriting the values it has built;
//   - give tan(c) for the constant offset c of (*), exactly for multiples of π/4 and as a
//     symbolic constant otherwise.

// tanRebase records that the generator OldVar = tan(a) was replaced by tan(a/q) and equals
// Replacement, a rational function of the new generator.
type tanRebase struct {
	OldVar      string
	Replacement *RationalFunc
}

// applyTanRebases rewrites r over the current generators after re-basing.
func (fb *FieldBuilder) applyTanRebases(r *RationalFunc) *RationalFunc {
	if fb == nil || r == nil || len(fb.tanRebases) == 0 {
		return r
	}
	changed := false
	for _, rb := range fb.tanRebases {
		if rationalFuncDependsOnVar(r, rb.OldVar) {
			r = substituteVarInRationalFunc(r, rb.OldVar, rb.Replacement)
			changed = true
		}
	}
	if changed {
		r = r.Simplify()
	}
	return r
}

// adjoinOrRewriteTangent is the builder's decision for t = tan(arg) (Bronstein printed p.292):
// adjoin a certified monomial, or return tan(arg) as an element of the field, re-basing a tangent
// first when that is what makes it rational. It returns either a substitution or the name of the
// adjoined generator, or an error wrapping ErrTangentNotRepresentable (a decline, never a verdict).
func (fb *FieldBuilder) adjoinOrRewriteTangent(arg *RationalFunc, varName string) (*RationalFunc, string, error) {
	df := fb.Field
	Darg := df.DerivOp.DerivRationalFunc(arg)
	if Darg == nil || IsZeroInField(Darg.Simplify(), df) {
		// tan(constant): a constant (Dt = 0), handled as before.
		return df.AddTanExtension(arg, varName)
	}

	dep, cert, err := analyzeTanStructure(arg, df)
	if err != nil {
		return nil, "", err
	}
	if dep == nil {
		if err := df.adjoinCertifiedTanMonomial(cert, varName); err != nil {
			return nil, "", err
		}
		return nil, varName, nil
	}

	// Re-base every tangent whose coefficient is not an integer: with r_i = p/q in lowest terms,
	// tan(a_i) = tan(q·(a_i/q)) is rational in tan(a_i/q), and r_i·a_i = p·(a_i/q).
	rebased := false
	for i, term := range dep.terms {
		r := dep.coeffs[i]
		if r.IsInt() || !term.tangent || term.tan == nil {
			continue // rationalTangent reports the non-representable cases
		}
		if !r.Denom().IsInt64() {
			return nil, "", fmt.Errorf("%w: re-basing factor %s is too large", ErrTangentNotRepresentable, r.Denom().String())
		}
		if err := fb.rebaseTangentGenerator(term.ext, r.Denom().Int64()); err != nil {
			return nil, "", err
		}
		rebased = true
	}
	if rebased {
		// Re-solve over the re-based tower: the coefficients are now integers.
		arg = fb.applyTanRebases(arg)
		dep, cert, err = analyzeTanStructure(arg, df)
		if err != nil {
			return nil, "", err
		}
		if dep == nil {
			// The Q-span of the angles did not change, so (9.15) must still be solvable.
			_ = cert
			return nil, "", errTanStructureInconclusive
		}
	}
	subst, err := dep.rationalTangent(fb.tanOfConstantOffset)
	if err != nil {
		return nil, "", fmt.Errorf("tan(%s): %w", fb.FormatWithSubstitution(arg.String()), err)
	}
	return subst, "", nil
}

// rebaseTangentGenerator replaces the generator t = tan(a) of ext by u = tan(a/q), in place in the
// tower, and records t = tan(q·(a/q)) as a rational function of u.
//
// Soundness: t ∈ k(u) and u is algebraic over k(t), so k(t) ⊆ k(u) and every element built so far
// maps into the new tower. u is a monomial over k because a/q and a span the same Q-space, so
// (9.15) for u has a solution iff it had one for t (Theorem 9.3.2(ii)); for the same reason no
// later tangent, arctangent, logarithm or exponential changes its monomial status. A later
// ALGEBRAIC extension may not stay irreducible (sqrt(1+tan(x)^2) is rational in tan(x/2)), so
// re-basing under one is refused.
func (fb *FieldBuilder) rebaseTangentGenerator(ext *Extension, q int64) error {
	if q < 2 {
		return fmt.Errorf("rebaseTangentGenerator: invalid factor %d", q)
	}
	if fb.topLevelBuildsReturned > 0 {
		// A value returned by an earlier top-level Build would be left in terms of the old
		// generator, out of this builder's reach.
		return fmt.Errorf("%w: re-basing %s would invalidate an expression already returned by this builder", ErrTangentNotRepresentable, ext.Var)
	}
	df := fb.Field
	idx := -1
	for i, e := range df.Extensions {
		if e == ext {
			idx = i
			break
		}
	}
	if idx < 0 || ext.Type != ExtensionTan || ext.Operand == nil {
		return fmt.Errorf("rebaseTangentGenerator: %s is not a tangent of this field", ext.Var)
	}
	oldVar := ext.Var
	for _, later := range df.Extensions[idx+1:] {
		if later == nil || later.Type != ExtensionAlgebraic {
			continue
		}
		if (later.MinimalPoly != nil && polyOverFieldDependsOnVar(later.MinimalPoly, oldVar)) ||
			(later.Operand != nil && rationalFuncDependsOnVar(later.Operand, oldVar)) {
			return fmt.Errorf("%w: re-basing %s = tan(%s) would change the algebraic extension %s",
				ErrTangentNotRepresentable, oldVar, fb.FormatWithSubstitution(ext.Operand.String()), later.Var)
		}
	}

	newVar := fb.NextVarName("u")
	for df.Contains(newVar) {
		newVar = fb.NextVarName("u")
	}
	replacement, err := tanMultipleAngleRational(q, newVar)
	if err != nil {
		return err
	}
	newOperand := ext.Operand.Mul(NewRationalConst(big.NewRat(1, q))).Simplify()

	ext.Var = newVar
	ext.Operand = newOperand
	delete(df.DerivOp.VarDeriv, oldVar)
	uPoly := NewPolyVar(newVar)
	ext.Deriv = NewRationalFunc(uPoly.Mul(uPoly).Add(polyOne), polyOne).Mul(df.DerivOp.DerivRationalFunc(newOperand))
	df.DerivOp.VarDeriv[newVar] = ext.Deriv

	subst := func(r *RationalFunc) *RationalFunc {
		if r == nil || !rationalFuncDependsOnVar(r, oldVar) {
			return r
		}
		return substituteVarInRationalFunc(r, oldVar, replacement).Simplify()
	}
	for _, later := range df.Extensions[idx+1:] {
		if later == nil {
			continue
		}
		later.Operand = subst(later.Operand)
		later.Deriv = subst(later.Deriv)
		if later.MinimalPoly != nil && polyOverFieldDependsOnVar(later.MinimalPoly, oldVar) {
			later.MinimalPoly = substituteVarInPolyOverField(later.MinimalPoly, oldVar, replacement)
		}
	}
	for v, d := range df.DerivOp.VarDeriv {
		df.DerivOp.VarDeriv[v] = subst(d)
	}

	fb.tanRebases = append(fb.tanRebases, tanRebase{OldVar: oldVar, Replacement: replacement})
	for key, v := range fb.ExprMap {
		if v == oldVar {
			delete(fb.ExprMap, key)
			fb.setCachedExprResult(key, replacement)
		}
	}
	for key, v := range fb.exprResultCache {
		fb.exprResultCache[key] = subst(v)
	}
	delete(fb.VarToExpr, oldVar)
	fb.VarToExpr[newVar] = ExtensionInfo{FuncName: "tan", ArgStr: fb.FormatWithSubstitution(newOperand.String())}
	return nil
}

// tanOfConstantOffset returns tan(c) for the constant offset c of (*).
//
// When c is affine in the builder's π symbols, c = c0 + m·π with m rational, the m·π part is
// exact: tan has period π, and tan(π/4) = 1, tan(π/2) = ∞ (projective 1/0), tan(3π/4) = −1. Any
// other rational multiple of π (tan(π/3) = √3, ...) needs an algebraic constant and declines.
// The rest c0 (all of c when it is not affine in π) is a constant whose tangent is adjoined as a
// symbolic constant with D = 0, displayed tan(c0), reusing a tan(c0) the tower already has.
func (fb *FieldBuilder) tanOfConstantOffset(c *RationalFunc) (tanPair, error) {
	result := tanPairZero()
	if c == nil || c.IsZero() {
		return result, nil
	}
	c = c.Simplify()
	piMultiple := new(big.Rat)
	type piSym struct {
		name  string
		value *big.Rat // the symbol's value as a multiple of π
	}
	var piSyms []piSym
	if fb.piHalfVar != "" {
		piSyms = append(piSyms, piSym{fb.piHalfVar, big.NewRat(1, 2)})
	}
	if name, ok := fb.ExprMap["const:pi"]; ok && name != "" {
		piSyms = append(piSyms, piSym{name, big.NewRat(1, 1)})
	}
	for _, sym := range piSyms {
		if !rationalFuncDependsOnVar(c, sym.name) {
			continue
		}
		// Split off k·sym only when c is affine in sym with a rational k; otherwise tan(c) stays
		// one symbolic constant below (tan(1/π) is an ordinary finite constant).
		if c.Den != nil && polyMVDependsOnVar(c.Den, sym.name) {
			continue
		}
		rest := substituteVarInRationalFunc(c, sym.name, rationalZero).Simplify()
		k, ok := rationalFuncAsRat(c.Sub(rest).Div(NewRationalFunc(NewPolyVar(sym.name), polyOne)).Simplify())
		if !ok || k == nil {
			continue
		}
		piMultiple.Add(piMultiple, new(big.Rat).Mul(k, sym.value))
		c = rest
	}
	if piMultiple.Sign() != 0 {
		// Reduce m modulo 1 (period π) and read tan(m·π) for m ∈ {0, 1/4, 1/2, 3/4}.
		four := new(big.Rat).Mul(piMultiple, big.NewRat(4, 1))
		if !four.IsInt() {
			return tanPair{}, fmt.Errorf("%w: tan(%s·π) is not rational", ErrTangentNotRepresentable, piMultiple.RatString())
		}
		quarter := new(big.Int).Mod(four.Num(), big.NewInt(4)).Int64()
		var pair tanPair
		switch quarter {
		case 0:
			pair = tanPairZero()
		case 1:
			pair = tanPair{p: rationalOne, q: rationalOne}
		case 2:
			pair = tanPair{p: rationalOne, q: rationalZero}
		case 3:
			pair = tanPair{p: rationalOne.Neg(), q: rationalOne}
		}
		result = tanPairAdd(result, pair)
	}
	if c.IsZero() {
		return result, nil
	}
	if !IsConstantInField(c, fb.Field) {
		return tanPair{}, fmt.Errorf("tanOfConstantOffset: offset is not constant")
	}
	// Reuse a tan(c) already in the tower (a zero-derivative tangent).
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionTan || ext.Operand == nil {
			continue
		}
		if IsZeroInField(ext.Operand.Sub(c).Simplify(), fb.Field) {
			return tanPairAdd(result, tanPair{p: NewRationalFunc(NewPolyVar(ext.Var), polyOne), q: rationalOne}), nil
		}
	}
	info := ExtensionInfo{FuncName: "tan", ArgStr: fb.FormatWithSubstitution(c.String())}
	name := fb.ensureSymbolicConstant("tanconst:"+c.CanonicalKey(), "ctan", info)
	return tanPairAdd(result, tanPair{p: NewRationalFunc(NewPolyVar(name), polyOne), q: rationalOne}), nil
}
