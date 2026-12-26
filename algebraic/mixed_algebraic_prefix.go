package algebraic

import (
	"ferratica/polynomial"
)

// mixedAlgebraicPrefix certifies the tower k below θ = exp(η) when k contains algebraic generators,
// and returns those generators. An element of the formal ring is then nonzero as a function exactly
// when it is a unit of the ring, which mixedFibreUnit decides by norms.
//
// Every relation must be monic, over the generators before it, and compatible with D, and every
// log or exp generator must have the derivative its operand forces.
//
//   - Only algebraic generators: η nonconstant is enough (mixedAlgebraicFibreDefined), and the
//     relations may be reducible.
//   - Logarithms or exponentials as well (Ferratica-x7dmh): the generators could satisfy a
//     relation the formal ring does not know, such as log(s) = log(x²+1)/2 for s² = x²+1. Two
//     conditions exclude it. The relations define a FIELD over Q(x, t_1, …, t_m) with the t_i
//     indeterminate, and the columns Du_i/u_i (logs) and Du_i (exps), θ's included, are linearly
//     independent over Q in it. Bronstein, Symbolic Integration I, Cor. 9.3.1 (p.284), equations
//     (9.8) and (9.9), then makes each t_i a monomial with no new constant: Theorem 9.3.1 (p.283)
//     lets the generators below t_i be algebraic, and its coefficients r_i are rational, so
//     extending the constants from Q to C changes nothing. By induction on the tower the formal
//     field embeds in the field of functions, whichever branches the radicals and logs take.
//
// Declared parameters and numeric constants are not generators and are declined.
func mixedAlgebraicPrefix(ext *AlgebraicExtension, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (lower []*polynomial.Extension, known map[string]bool, ok bool) {
	if field.HasAlgebraicConstants() || !mixedExponentialExtension(ext, D, field) || field.DerivOp == nil ||
		D.VarDeriv[field.BaseVar] == nil || !D.VarDeriv[field.BaseVar].IsOne() {
		return nil, nil, false
	}
	known = map[string]bool{field.BaseVar: true}
	var columns mxPoly
	for i, e := range field.Extensions {
		if e == nil || e.OpenDerivative || known[e.Var] || e.Var == ext.ExtVar {
			return nil, nil, false
		}
		if e.Type == polynomial.ExtensionAlgebraic {
			if !mixedAlgebraicRelationDefined(e, D, field, known, lower) {
				return nil, nil, false
			}
			known[e.Var] = true
			lower = append(lower, e)
			continue
		}
		column, defined := mixedMonomialColumn(e, D, field, known, lower)
		if !defined {
			return nil, nil, false
		}
		columns = append(columns, column)
		if e.Var != ext.BaseVar {
			known[e.Var] = true
			continue
		}
		if len(lower) == 0 {
			return nil, nil, false
		}
		if len(columns) == 1 {
			return lower, known, true
		}
		k := field
		for len(k.Extensions) > i {
			k = k.GetSubField()
		}
		return lower, known, polynomial.RadicalTowerIsCertifiedField(k) && mixedColumnsIndependent(columns, lower, k)
	}
	return nil, nil, false
}

// mixedAlgebraicRelationDefined checks one algebraic generator of the prefix: a monic relation with
// coefficients defined over the generators before it, and D(P(e)) = 0 modulo the relations.
func mixedAlgebraicRelationDefined(e *polynomial.Extension, D *polynomial.DiffOperator, field *polynomial.DifferentialField,
	known map[string]bool, lower []*polynomial.Extension) bool {
	P := e.MinimalPoly
	if P == nil || P.Var != e.Var || P.Degree() < 1 || !P.LeadingCoeff().IsOne() {
		return false
	}
	for _, c := range polyOverFieldCoefficients(P) {
		if !mixedPrefixDefined(c, known, lower) {
			return false
		}
	}
	withE := map[string]bool{e.Var: true}
	for v := range known {
		withE[v] = true
	}
	if !mixedPrefixDefined(D.VarDeriv[e.Var], withE, append(append([]*polynomial.Extension(nil), lower...), e)) {
		return false
	}
	rel, err := polyOverFieldToRationalFuncExact(P)
	return err == nil && mixedVanishesInField(D.DerivRationalFunc(rel), field)
}

// mixedMonomialColumn returns Du/u for a generator log(u) and Du for exp(u), after checking that u
// is defined over the prefix and that D is the derivation u forces on the generator.
func mixedMonomialColumn(e *polynomial.Extension, D *polynomial.DiffOperator, field *polynomial.DifferentialField,
	known map[string]bool, lower []*polynomial.Extension) (*polynomial.RationalFunc, bool) {
	if !mixedPrefixDefined(e.Operand, known, lower) || D.VarDeriv[e.Var] == nil || field.DerivOp.VarDeriv[e.Var] == nil {
		return nil, false
	}
	column := D.DerivRationalFunc(e.Operand)
	if column == nil {
		return nil, false
	}
	expected := column
	switch e.Type {
	case polynomial.ExtensionExp:
		expected = column.Mul(mxVarRF(e.Var))
	case polynomial.ExtensionLog:
		if !mixedFibreUnit(e.Operand.Num, lower) {
			return nil, false
		}
		column = column.Div(e.Operand).Simplify()
		expected = column
	default:
		return nil, false
	}
	return column, mixedVanishesInField(expected.Sub(D.VarDeriv[e.Var]), field) &&
		mixedVanishesInField(expected.Sub(field.DerivOp.VarDeriv[e.Var]), field)
}

// mixedPrefixDefined reports that a lies in the ring of the prefix: its variables are known and its
// denominator is a unit modulo the relations of lower.
func mixedPrefixDefined(a *polynomial.RationalFunc, known map[string]bool, lower []*polynomial.Extension) bool {
	return mixedExpVariablesIn(a, known) && mixedFibreUnit(a.Den, lower)
}

func mixedVanishesInField(a *polynomial.RationalFunc, field *polynomial.DifferentialField) bool {
	r, err := polynomial.ReduceRationalFuncModuloField(a, field)
	return err == nil && r != nil && r.Simplify().IsZero()
}

// mixedColumnsIndependent decides linear independence over Q in the field k, whose algebraic
// generators are lower. The columns are multiplied by the product of their denominators, a nonzero
// element of k, which keeps every linear relation. Each is then a polynomial in the generators, and
// its remainder modulo the monic relations is its unique expression in their power basis, so the
// relations over Q are those of the coefficients. A denominator that still contains an algebraic
// generator after the reduction has no such expression, and the test declines.
func mixedColumnsIndependent(columns mxPoly, lower []*polynomial.Extension, k *polynomial.DifferentialField) bool {
	reduced := make(mxPoly, len(columns))
	for i, c := range columns {
		num := c.Num
		for j, other := range columns {
			if j != i {
				num = num.Mul(other.Den)
			}
		}
		r, err := polynomial.ReduceRationalFuncModuloField(polynomial.NewRationalFunc(num, polynomial.NewRationalOne().Num), k)
		if err != nil || r == nil {
			return false
		}
		r = r.Simplify()
		den := polynomial.NewRationalFunc(r.Den, polynomial.NewRationalOne().Num)
		for _, e := range lower {
			if rationalFuncHasVar(den, e.Var) {
				return false
			}
		}
		reduced[i] = r
	}
	return mixedRatRank(mixedExpRows(reduced)) == len(reduced)
}

// mixedReduceLower returns the canonical form of r modulo the algebraic relations below the curve: no
// algebraic generator in the denominator, and each to a power less than its degree. Two
// representatives of one element can differ by the relations, e.g. 1/s and s/(x²+1) for s² = x²+1.
// A constant is visible as one only in this form, and a printed logarithm gets no removable
// singularity, such as (s²−2s)/(s−2) for s. ok is false when a denominator is not invertible.
//
// r comes back unchanged unless mixedAlgebraicPrefix certifies the tower and r lies over it. Without
// the certificate the relations can turn a coefficient into a constant although the generators are
// dependent as functions, and the verified identity can then be about a logarithm of zero.
func mixedReduceLower(r *polynomial.RationalFunc, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	lower, known, ok := mixedAlgebraicPrefix(ext, D, field)
	if !ok || !mixedExpVariablesIn(r, known) {
		return r, true
	}
	return mixedReduceModuloLower(r, lower, field)
}

// mixedReduceModuloLower is the reduction of mixedReduceLower for an r known to lie over the
// certified generators lower.
func mixedReduceModuloLower(r *polynomial.RationalFunc, lower []*polynomial.Extension, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	one := polynomial.NewRationalOne()
	for i := len(lower) - 1; i >= 0; i-- {
		e := lower[i]
		if den := polynomial.NewRationalFunc(r.Den, one.Num); rationalFuncHasVar(den, e.Var) {
			P := mxDense(coeffsFromPoly(e.MinimalPoly, e.MinimalPoly.Degree()+1))
			q, err := mxPolyFromRF(den, e.Var)
			if err != nil {
				return nil, false
			}
			inv, ok := mxInvMod(q, P)
			if !ok {
				return nil, false
			}
			r = mxToRF(inv, e.Var).Mul(polynomial.NewRationalFunc(r.Num, one.Num))
		}
		reduced, err := polynomial.ReduceRationalFuncModuloField(r, field)
		if err != nil || reduced == nil {
			return nil, false
		}
		r = reduced.Simplify()
	}
	return r, true
}
