package polynomial

import (
	"math/big"
	"sync"
)

// Questions in a coefficient field with an algebraic function generator (Ferratica-cwp38).
//
// Chapter 6 needs a monomial on top of the field it works in. When it recurses into k = Q(x)(...)(s)
// with s algebraic, or the data of a question in k mention s, the three questions it asks are linear:
//
//	Risch equation        Dy + f*y = g            one right side;
//	limited integration   Dv + sum c_i*eta_i = f  right sides f, -eta_i with common constants;
//	logarithmic derivative f = Dz/z               the homogeneous equation Dz - f*z = 0.
//
// On a power basis of k over the field of the logarithms and exponentials they are first-order systems
// (restriction of scalars; Bronstein, Integration of elementary functions, JSC 9 (1990), Part 3,
// pp.160-170, for the bounds). The solver lives in the algebraic package
// (algebraic/coefficient_family.go), which this package cannot import, and registers itself here.

// AlgebraicFamilySolution is one element of the Q-space of (y, c) with Dy + F*y = sum c_i*g_i.
type AlgebraicFamilySolution struct {
	Y *RationalFunc
	C []*big.Rat
}

// AlgebraicFamily is the answer of the registered solver. Complete is a proof that Solutions is a basis
// of the whole space over Q in the FIELD k; otherwise only the elements present mean anything.
type AlgebraicFamily struct {
	Solutions []AlgebraicFamilySolution
	Complete  bool
}

// AlgebraicCoefficientSolver answers questions in the field k = field with derivation D. ok = false is a
// decline.
type AlgebraicCoefficientSolver interface {
	// Family solves Dy + F*y = sum c_i*g_i for y in k and c_i in Q.
	Family(F *RationalFunc, gs []*RationalFunc, D *DiffOperator, field *DifferentialField) (AlgebraicFamily, bool)
	// LogShift decides alpha = m*D(exponent) + Dz/z for m in Z, z in k*, where exp(exponent) is a
	// monomial over k. found = false with ok = true is a proof that there is none.
	LogShift(alpha, exponent *RationalFunc, D *DiffOperator, field *DifferentialField) (m int, z *RationalFunc, found, ok bool)
}

var (
	algebraicCoefficientMu     sync.RWMutex
	algebraicCoefficientSolver AlgebraicCoefficientSolver
)

// RegisterAlgebraicCoefficientSolver installs the solver. The algebraic package calls it at init time.
func RegisterAlgebraicCoefficientSolver(s AlgebraicCoefficientSolver) {
	algebraicCoefficientMu.Lock()
	defer algebraicCoefficientMu.Unlock()
	algebraicCoefficientSolver = s
}

func getAlgebraicCoefficientSolver() AlgebraicCoefficientSolver {
	algebraicCoefficientMu.RLock()
	defer algebraicCoefficientMu.RUnlock()
	return algebraicCoefficientSolver
}

// algebraicSolver returns the solver when k has an algebraic function generator, and nil otherwise.
func (k *rdeCoeffField) algebraicSolver() AlgebraicCoefficientSolver {
	if k.constant || k.field == nil || k.D == nil || !fieldHasExtensionType(k.field, ExtensionAlgebraic) || k.field.HasAlgebraicConstants() {
		return nil
	}
	return getAlgebraicCoefficientSolver()
}

// algebraicFamily asks the registered solver for Dy + F*y = sum c_i*g_i in k.
func (k *rdeCoeffField) algebraicFamily(F *RationalFunc, gs []*RationalFunc) (AlgebraicFamily, bool) {
	solver := k.algebraicSolver()
	if solver == nil {
		return AlgebraicFamily{}, false
	}
	return solver.Family(F, gs, k.D, k.field)
}

// algebraicVanishes is an exact zero test in k.
func (k *rdeCoeffField) algebraicVanishes(r *RationalFunc) bool {
	r = r.Simplify()
	return r.IsZero() || IsZeroInField(r, k.field)
}

// solveRDEAlgebraic decides Dy + f*y = g in k. handled = false is a decline.
func (k *rdeCoeffField) solveRDEAlgebraic(f, g *RationalFunc) (y *RationalFunc, dec rdeDecision, cert *NoSolutionCertificate, handled bool) {
	family, ok := k.algebraicFamily(f, []*RationalFunc{g})
	if !ok {
		return nil, rdeUndecided, nil, false
	}
	for _, s := range family.Solutions {
		if s.C[0].Sign() == 0 {
			continue
		}
		y := s.Y.Div(NewRationalConst(s.C[0])).Simplify()
		if !k.algebraicVanishes(k.D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g)) {
			return nil, rdeUndecided, nil, false
		}
		return y, rdeSolved, nil, true
	}
	if !family.Complete {
		return nil, rdeUndecided, nil, false
	}
	return nil, rdeDecidedNoSolution, newNoSolution("RischDE in an algebraic coefficient field (restriction of scalars)",
		"on a power basis of k over the field of its logarithms and exponentials the equation is a first-order linear system; its poles and degrees are bounded by indicial equations (Bronstein, JSC 9 (1990), Part 3, pp.160-170), and the bounded linear system has no solution",
		"Dy + (%s)y = %s has no solution in %s", certValue(f), certValue(g), k.top), true
}

// logDerivativeAlgebraic decides f = Dz/z for z in k*.
func (k *rdeCoeffField) logDerivativeAlgebraic(f *RationalFunc) (*RationalFunc, rdeDecision) {
	family, ok := k.algebraicFamily(f.Neg(), nil)
	if !ok {
		return nil, rdeUndecided
	}
	for _, s := range family.Solutions {
		if !k.algebraicVanishes(s.Y) && k.algebraicVanishes(k.D.DerivRationalFunc(s.Y).Sub(f.Mul(s.Y))) {
			return s.Y, rdeSolved
		}
	}
	if family.Complete && len(family.Solutions) == 0 {
		return nil, rdeDecidedNoSolution
	}
	return nil, rdeUndecided
}

// parametricLogDerivativeAlgebraic decides alpha = m*eta + Dz/z when eta = D(exponent) for an
// exponential exp(exponent) of the tower above k.
func (k *rdeCoeffField) parametricLogDerivativeAlgebraic(alpha, eta *RationalFunc) (int, *RationalFunc, rdeDecision) {
	solver := k.algebraicSolver()
	if solver == nil || k.rootField == nil {
		return 0, nil, rdeUndecided
	}
	for _, ext := range k.rootField.Extensions {
		if ext == nil || ext.Type != ExtensionExp || ext.Operand == nil || k.field.GetExtension(ext.Var) != nil {
			continue
		}
		inside := true
		for _, v := range rdeSortedVariables(ext.Operand) {
			inside = inside && k.D.VarDeriv[v] != nil
		}
		if !inside || !k.algebraicVanishes(k.D.DerivRationalFunc(ext.Operand).Sub(eta)) {
			continue
		}
		m, z, found, ok := solver.LogShift(alpha, ext.Operand, k.D, k.field)
		switch {
		case !ok:
			return 0, nil, rdeUndecided
		case !found:
			return 0, nil, rdeDecidedNoSolution
		}
		rem := alpha.Sub(NewRationalFuncFromInt(m).Mul(eta))
		if k.algebraicVanishes(z) || !k.algebraicVanishes(k.D.DerivRationalFunc(z).Sub(rem.Mul(z))) {
			return 0, nil, rdeUndecided
		}
		return m, z, rdeSolved
	}
	return 0, nil, rdeUndecided
}

// limitedIntegrateAlgebraic solves Dv + sum c_i*eta_i = f for v in k and constants c_i. The solver's
// constants are rational. They are all the constants there can be when the constants of k are Q (the
// solutions of Dy = 0 are one-dimensional over Q); otherwise an empty answer proves nothing.
func (k *rdeCoeffField) limitedIntegrateAlgebraic(f *RationalFunc, etas []*RationalFunc) (*RationalFunc, []*RationalFunc, rdeDecision) {
	gs := []*RationalFunc{f}
	for _, e := range etas {
		gs = append(gs, e.Neg())
	}
	family, ok := k.algebraicFamily(rationalZero, gs)
	if !ok {
		return nil, nil, rdeUndecided
	}
	for _, s := range family.Solutions {
		if s.C[0].Sign() == 0 {
			continue
		}
		inv := new(big.Rat).Inv(s.C[0])
		v := s.Y.Mul(NewRationalConst(inv)).Simplify()
		cs := make([]*RationalFunc, len(etas))
		check := k.D.DerivRationalFunc(v).Sub(f)
		for i, e := range etas {
			cs[i] = NewRationalConst(new(big.Rat).Mul(s.C[i+1], inv))
			check = check.Add(cs[i].Mul(e))
		}
		if !k.algebraicVanishes(check) {
			return nil, nil, rdeUndecided
		}
		return v, cs, rdeSolved
	}
	if !family.Complete {
		return nil, nil, rdeUndecided
	}
	if !k.algebraicConstantsAreRational() {
		return nil, nil, rdeUndecided
	}
	return nil, nil, rdeDecidedNoSolution
}

// algebraicConstantsAreRational proves Const(k) = Q: Dy = 0 has a one-dimensional solution space.
func (k *rdeCoeffField) algebraicConstantsAreRational() bool {
	constants, ok := k.algebraicFamily(rationalZero, nil)
	return ok && constants.Complete && len(constants.Solutions) == 1
}

// paramSolveAlgebraic returns a basis of the solutions (c, y) of Dy + f*y = sum c_i*g_i, y in k, c_i
// in Const(k) (the problem of Chapter 7), or ok = false unless it is proved complete.
func (k *rdeCoeffField) paramSolveAlgebraic(f *RationalFunc, gs []*RationalFunc) ([]paramSol, bool) {
	if f == nil {
		f = rationalZero
	}
	rhs := make([]*RationalFunc, len(gs))
	for i, g := range gs {
		if rhs[i] = g; g == nil {
			rhs[i] = rationalZero
		}
	}
	family, ok := k.algebraicFamily(f, rhs)
	if !ok || !family.Complete || !k.algebraicConstantsAreRational() {
		return nil, false
	}
	out := make([]paramSol, len(family.Solutions))
	for i, s := range family.Solutions {
		out[i] = paramSol{y: s.Y, c: make([]*RationalFunc, len(gs))}
		check := k.D.DerivRationalFunc(s.Y).Add(f.Mul(s.Y))
		for j := range gs {
			out[i].c[j] = NewRationalConst(s.C[j])
			check = check.Sub(out[i].c[j].Mul(rhs[j]))
		}
		if !k.algebraicVanishes(check) {
			return nil, false
		}
	}
	return out, true
}
