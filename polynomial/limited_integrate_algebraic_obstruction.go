package polynomial

import (
	"fmt"
	"sync"
)

// Residue obstruction for limited integration over an algebraic coefficient field
// (Ferratica-3x01z).
//
// IntegratePrimitivePolynomial (Bronstein Thm 5.8.1, printed pp.157-158) reduces ∫p for
// p = a·t^m + ... in a primitive extension k(t) to the limited integration problem
//
//	a = Db + (m+1)·c·Dt,  b ∈ k, c ∈ Const(k)                             (5.13)
//
// and "if it has no solution, then (5.12) has no solution so p has no elementary integral over
// k(t)". When k = K(x)(y) is an algebraic function field the Chapter 7 parametric RDE, which is
// what limitedIntegrateInCoefficientField hands the problem to, refuses it ("Chapter 7 needs a
// monomial"), and limitedIntegrateAlgebraic is a search whose "false" is not a proof, so every
// such integrand stayed Undecided, e.g. (a+b·arctan(c·x))/(x^3·(d+e·x^2)^(3/2)).
//
// The algebraic package registers a decision procedure for the NEGATIVE answer that needs no
// RDE at all. A derivative Dv of an element of the function field is a differential with zero
// residue at every place (Trager Ch.4, printed p.269: "the derivative of any algebraic function
// has zero residue everywhere"), so a = Dv + c·w forces res_P(a dx) = c·res_P(w dx) at every
// place P. Where w is regular that is res_P(a dx) = 0 for EVERY c. The residues of a dx at the
// finite places are read off Trager's residue polynomial R(z) of its Hermite remainder
// (Ch.5 formula (7), printed p.276: "the roots of R are nonzero rational multiples of the
// residues"), so one nonzero root of R over a pole where w is regular is a proof that (5.13) has
// no solution. The hook returns true only with such a proof; a consistent residue system is
// never a positive answer (the search above still has to find b and c).
//
// The registration mirrors RegisterAlgebraicIntegrator: the algebraic package imports polynomial,
// so the dependency has to point this way.

// AlgebraicLimitedIntegrationObstruction decides, from the residues at the finite places of
// F = K(x)[y]/(minimalPoly), that a = Dv + c·w has no solution v ∈ F, c ∈ Const(F). aNum/aDen and
// wNum/wDen are a and w as polynomials in the extension variable with coefficients in K(x).
// obstructed is true only with a proof, and why then states it; (false, why, nil) is "not decided
// here", never a negative verdict.
type AlgebraicLimitedIntegrationObstruction func(aNum, aDen, wNum, wDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (obstructed bool, why string, err error)

var (
	algebraicLimitedObstruction   AlgebraicLimitedIntegrationObstruction
	algebraicLimitedObstructionMu sync.RWMutex
)

// RegisterAlgebraicLimitedIntegrationObstruction installs the residue obstruction. It is called by
// the algebraic package during initialization.
func RegisterAlgebraicLimitedIntegrationObstruction(f AlgebraicLimitedIntegrationObstruction) {
	algebraicLimitedObstructionMu.Lock()
	defer algebraicLimitedObstructionMu.Unlock()
	algebraicLimitedObstruction = f
}

func getAlgebraicLimitedIntegrationObstruction() AlgebraicLimitedIntegrationObstruction {
	algebraicLimitedObstructionMu.RLock()
	defer algebraicLimitedObstructionMu.RUnlock()
	return algebraicLimitedObstruction
}

// limitedIntegrateAlgebraicResidueObstruction asks the registered obstruction whether
// a = Db + c·Dt has no solution over the algebraic coefficient field algField, whose top extension
// algExt is the algebraic generator. It returns (true, reason) only for a proved negative; every
// other outcome, including an unavailable hook, a violated precondition and an error inside the
// decision, is (false, "") and leaves the caller undecided.
//
// Preconditions of Trager's setting, checked here so the proof below is about the field the
// residue theory is stated for: the derivation is d/dx on the base variable (D(x) = 1), and the
// data a, Dt mention only x, the algebraic generator and constants of the derivation. A lower
// non-constant generator (a logarithm or a second radical under y) would make K(x) the wrong base
// field, so such data is not decided here.
func limitedIntegrateAlgebraicResidueObstruction(a, Dt *RationalFunc, D *DiffOperator, algField *DifferentialField, algExt *Extension, baseVar string) (bool, string) {
	hook := getAlgebraicLimitedIntegrationObstruction()
	if hook == nil || a == nil || Dt == nil || D == nil || D.VarDeriv == nil || algField == nil || algExt == nil {
		return false, ""
	}
	if algExt.Type != ExtensionAlgebraic || algExt.MinimalPoly == nil || algExt.Var == "" {
		return false, ""
	}
	if baseVar == "" {
		baseVar = algField.BaseVar
	}
	if baseVar == "" {
		baseVar = findBaseVar(D)
	}
	if baseVar == "" || baseVar == algExt.Var {
		return false, ""
	}
	dx := D.VarDeriv[baseVar]
	if dx == nil || !dx.Sub(rationalOne).IsZero() {
		return false, ""
	}
	a = a.Simplify()
	Dt = Dt.Simplify()
	if a.IsZero() || Dt.IsZero() {
		return false, ""
	}
	for _, p := range []*PolyMV{a.Num, a.Den, Dt.Num, Dt.Den} {
		for _, v := range collectPolyVariables(p) {
			if v == "" || v == baseVar || v == algExt.Var {
				continue
			}
			if dv := D.VarDeriv[v]; dv != nil && !dv.IsZero() {
				return false, ""
			}
		}
	}
	aNum := PolyMVToPolyOverField(a.Num, algExt.Var)
	aDen := PolyMVToPolyOverField(a.Den, algExt.Var)
	wNum := PolyMVToPolyOverField(Dt.Num, algExt.Var)
	wDen := PolyMVToPolyOverField(Dt.Den, algExt.Var)
	if aNum == nil || aDen == nil || wNum == nil || wDen == nil || aDen.IsZero() || wDen.IsZero() {
		return false, ""
	}
	obstructed, why, err := hook(aNum, aDen, wNum, wDen, algExt.MinimalPoly, baseVar, algExt.Var, D, algField)
	if err != nil || !obstructed {
		return false, ""
	}
	return true, fmt.Sprintf("limited integration a = Db + c·D(t) over the algebraic coefficient field K(%s)(%s) has no solution (Bronstein Thm 5.8.1 and (5.13), printed p.158): %s", baseVar, algExt.Var, why)
}
