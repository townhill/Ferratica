package polynomial

import (
	"ferratica/ast"
)

// ei_guess_structure_filter.go (Ferratica-zm7jq).
//
// The direct Ei route combines every exponential argument v of the integrand f with every reciprocal
// base u and asks of each combination whether its derivative is a constant multiple of f. The
// structure theorem answers most of these questions before any combination is written down.
//
// Let K be the differential field of f, an elementary extension of C(x) with the same constants, and
// let u be in K with Du != 0. By D Ei(u) = exp(u)*Du/u, a constant multiple of D Ei(u) lies in K only
// if exp(u) does. Bronstein, Corollary 9.3.1(ii) and the algorithm on printed p. 292: unless
//
//	Du = Σ r_i D(a_i) + Σ r_i D(t_i),   r_i in Q,
//
// over the exponentials exp(a_i) and the logarithms t_i of K, Du is not the logarithmic derivative of a
// K-radical and exp(u) is a monomial over K, so exp(u) is not in K. The same holds for exp(1/u), which
// is what D(u*exp(1/u) - Ei(1/u)) = Du*exp(1/u) needs. The combinations with exp(v - u) in front keep a
// term D(v - u)*exp(v - u)*Ei(u) in their derivative, which goes away when v - u is constant.
//
// The filter drops guesses and never decides the integral. Whatever it cannot decide it keeps.
type eiGuessFilter struct {
	builder    *FieldBuilder
	generators int // of the field of f; terms describes that field and no larger one
	terms      []structureTheoremBasisTerm
}

// newEiGuessFilter builds the field of f. A nil filter keeps every guess.
func newEiGuessFilter(f ast.Expr, variable string) *eiGuessFilter {
	builder := NewFieldBuilderWithParams(variable, extractSymbolicParams(f, variable))
	builder.NormalizePiToPiHalf = true
	if rf, err := builder.Build(f); err != nil || rf == nil || builder.Field == nil {
		return nil
	}
	builder.Field.SyncDerivationFromExtensions()
	return &eiGuessFilter{builder: builder, generators: len(builder.Field.Extensions), terms: expStructureBasis(builder.Field)}
}

// derivative returns Du for a subexpression u of the integrand. ok is false when u does not lie in the
// field that was built for f. Building such a u adjoins a generator that terms does not know, so from
// then on nothing is decided: exp(log(x+7)) is not new once log(x+7) is in the field.
func (e *eiGuessFilter) derivative(u ast.Expr) (du *RationalFunc, ok bool) {
	rf, err := e.builder.Build(u)
	if err != nil || rf == nil || len(e.builder.Field.Extensions) != e.generators {
		return nil, false
	}
	du = e.builder.Field.DerivOp.DerivRationalFunc(rf)
	if du == nil {
		return nil, false
	}
	return du.Simplify(), true
}

// expIsNew reports that exp(u) is proved to be a new monomial over the field of the integrand.
func (e *eiGuessFilter) expIsNew(u ast.Expr) bool {
	if e == nil {
		return false
	}
	du, ok := e.derivative(u)
	if !ok || IsZeroInField(du, e.builder.Field) {
		return false
	}
	_, dependent, err := solveExpStructureSystem(du, e.terms, e.builder.Field)
	return err == nil && !dependent
}

// differenceVaries reports that v - u is proved not to be constant.
func (e *eiGuessFilter) differenceVaries(v, u ast.Expr) bool {
	if e == nil {
		return false
	}
	dv, okV := e.derivative(v)
	du, okU := e.derivative(u)
	return okV && okU && !IsZeroInField(dv.Sub(du).Simplify(), e.builder.Field)
}
