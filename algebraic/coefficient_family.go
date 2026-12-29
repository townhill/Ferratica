package algebraic

import (
	"errors"

	"ferratica/polynomial"
)

// The registered solver of polynomial/rde_algebraic_coefficient_hook.go: questions in a coefficient field
// k = Q(x)(t_1, ..., t_m, s_1, ..., s_r), t_i logarithms and exponentials, s_j algebraic
// (Ferratica-cwp38). mixedAlgebraicBase.family computes the whole Q-space of (y, c) with
// Dy + F*y = sum c_i*g_i, by restriction of scalars at an algebraic level and by Bronstein, Symbolic
// Integration I, Ch. 6, at a logarithm or an exponential.
//
// WHEN AN EMPTY ANSWER IS A PROOF. family works in the formal ring Q(x, t_i)[s_j]/(relations) with every
// step either exact or a panic that ends as a decline. Its space is that of the function field k when
//   - the ring is a field (coefficientRingIsField), and
//   - every t_i is a monomial with no new constant: the columns Du/u (logarithms) and Du (exponentials)
//     are linearly independent over Q (Bronstein, Symbolic Integration I, Cor. 9.3.1, p.284; see
//     mixedAlgebraicPrefix).
//
// A solution needs neither: the caller substitutes it.
type coefficientFamilySolver struct{}

var errCoefficientReduction = errors.New("algebraic: a coefficient has no canonical form in the coefficient field")

func init() {
	polynomial.RegisterAlgebraicCoefficientSolver(coefficientFamilySolver{})
}

// coefficientBase is k with its certificate.
type coefficientBase struct {
	base      *mixedAlgebraicBase
	known     map[string]bool
	columns   mxPoly
	certified bool
}

// newCoefficientBase reads k. nil is a decline: a parameter, an algebraic constant, a generator that is
// not a logarithm, an exponential or algebraic, or a relation incompatible with D.
func newCoefficientBase(D *polynomial.DiffOperator, field *polynomial.DifferentialField) *coefficientBase {
	if D == nil || field == nil || field.DerivOp == nil || field.HasAlgebraicConstants() ||
		D.VarDeriv[field.BaseVar] == nil || !D.VarDeriv[field.BaseVar].IsOne() {
		return nil
	}
	known := map[string]bool{field.BaseVar: true}
	var lower []*polynomial.Extension
	var columns mxPoly
	degree := 1
	for _, e := range field.Extensions {
		if e == nil || e.OpenDerivative || known[e.Var] {
			return nil
		}
		if e.Type == polynomial.ExtensionAlgebraic {
			if !mixedAlgebraicRelationDefined(e, D, field, known, lower) {
				return nil
			}
			lower = append(lower, e)
			degree *= e.MinimalPoly.Degree()
		} else {
			column, ok := mixedMonomialColumn(e, D, field, known, lower)
			if !ok {
				return nil
			}
			columns = append(columns, column)
		}
		known[e.Var] = true
	}
	if len(lower) == 0 || degree > maxMixedAlgebraicBaseDegree {
		return nil
	}
	k := mixedAlgebraicGeneratorsFirst(field)
	return &coefficientBase{
		base:    &mixedAlgebraicBase{x: field.BaseVar, lower: lower, field: k, degree: degree},
		known:   known,
		columns: columns,
		certified: coefficientRingIsField(field, lower) &&
			(len(columns) == 0 || mixedColumnsIndependent(columns, lower, field)),
	}
}

// coefficientRingIsField proves that the relations define a field over Q(x, t_1, ..., t_m).
func coefficientRingIsField(field *polynomial.DifferentialField, lower []*polynomial.Extension) bool {
	if polynomial.RadicalTowerIsCertifiedField(field) {
		return true
	}
	if len(lower) != 1 {
		return false
	}
	F := lower[0].MinimalPoly
	if F.Degree() == 1 {
		return true
	}
	vars := []string{}
	for _, e := range field.Extensions {
		if e.Type != polynomial.ExtensionAlgebraic {
			vars = append(vars, e.Var)
		}
	}
	return mixedCurveIrreducibleBySpecialization(F, field.BaseVar, F.Var, vars) != ""
}

func (k *coefficientBase) contains(rs ...*polynomial.RationalFunc) bool {
	for _, r := range rs {
		if r == nil || !mixedPrefixDefined(r, k.known, k.base.lower) {
			return false
		}
	}
	return true
}

func (coefficientFamilySolver) Family(F *polynomial.RationalFunc, gs []*polynomial.RationalFunc, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (polynomial.AlgebraicFamily, bool) {
	k := newCoefficientBase(D, field)
	if k == nil || !k.contains(F) || !k.contains(gs...) {
		return polynomial.AlgebraicFamily{}, false
	}
	var sols []mrSystemSolution
	if err := mxFieldGuard(func() error {
		F, ok := mixedReduceModuloLower(F, k.base.lower, k.base.field)
		if !ok {
			return errCoefficientReduction
		}
		rhs := make(mxPoly, len(gs))
		for i, g := range gs {
			if rhs[i], ok = mixedReduceModuloLower(g, k.base.lower, k.base.field); !ok {
				return errCoefficientReduction
			}
		}
		sols = k.base.family(F, rhs)
		return nil
	}); err != nil {
		return polynomial.AlgebraicFamily{}, false
	}
	out := polynomial.AlgebraicFamily{Complete: k.certified}
	for _, s := range sols {
		out.Solutions = append(out.Solutions, polynomial.AlgebraicFamilySolution{Y: mxAt(s.y, 0), C: s.c})
	}
	return out, true
}

func (coefficientFamilySolver) LogShift(alpha, exponent *polynomial.RationalFunc, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (m int, z *polynomial.RationalFunc, found, ok bool) {
	k := newCoefficientBase(D, field)
	if k == nil || !k.contains(alpha, exponent) {
		return 0, nil, false, false
	}
	eta := D.DerivRationalFunc(exponent)
	err := mxFieldGuard(func() error {
		alpha, okA := mixedReduceModuloLower(alpha, k.base.lower, k.base.field)
		eta, okE := mixedReduceModuloLower(eta, k.base.lower, k.base.field)
		if !okA || !okE || eta.IsZero() {
			return errCoefficientReduction
		}
		// t is only a name: logShift works in k with eta = Dt/t.
		l := &mixedTowerLevel{below: k.base, exponential: true, eta: eta, K: &mxField{
			reduce: func(r *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
				return mixedReduceModuloLower(r, k.base.lower, k.base.field)
			}}}
		m, z, found = l.logShift(alpha)
		return nil
	})
	if err != nil {
		return 0, nil, false, false
	}
	// "None" is a proof only in a certified field over which exp(exponent) is a monomial: logShift
	// tries one m, and the independence of the columns makes it the only possible one.
	if !found && !(k.certified && mixedColumnsIndependent(append(append(mxPoly{}, k.columns...), eta), k.base.lower, field)) {
		return 0, nil, false, false
	}
	return m, z, found, true
}
