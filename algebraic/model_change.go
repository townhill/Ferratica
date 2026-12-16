package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// ChangeModelXMinusMY applies Trager's linear projection change of model X = x - m*y
// by substituting x -> X + m*y in both the defining polynomial and the function.
// The returned model keeps the same base/ext variable names; only the presentation changes.
func ChangeModelXMinusMY(
	f *AlgebraicFunction,
	ext *AlgebraicExtension,
	m int,
) (*AlgebraicFunction, *AlgebraicExtension, *IntegralBasis, error) {
	if f == nil || ext == nil || ext.MinimalPoly == nil {
		return nil, nil, nil, fmt.Errorf("ChangeModelXMinusMY: missing inputs")
	}

	mRat := big.NewRat(int64(m), 1)
	xPlusMY := polynomial.NewPolyVar(ext.BaseVar).Add(
		polynomial.NewPolyVar(ext.ExtVar).Mul(polynomial.NewPolyConst(mRat)),
	)
	subs := map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalFunc(xPlusMY, polynomial.NewPolyConst(big.NewRat(1, 1))),
	}

	// Transform minimal polynomial.
	minSub, err := substitutePolyMVWithMap(ext.MinimalPoly.ToPolyMV(), subs)
	if err != nil {
		return nil, nil, nil, err
	}
	if minSub == nil || minSub.IsZero() || !minSub.Den.IsOne() {
		return nil, nil, nil, fmt.Errorf("ChangeModelXMinusMY: transformed minimal polynomial is invalid")
	}
	minNew := polynomial.PolyMVToPolyOverField(minSub.Num, ext.ExtVar)
	if minNew == nil || minNew.IsZero() {
		return nil, nil, nil, fmt.Errorf("ChangeModelXMinusMY: transformed minimal polynomial is zero")
	}
	if minNew.Var != ext.ExtVar {
		minNew = polynomial.PolyMVToPolyOverField(minNew.ToPolyMV(), ext.ExtVar)
	}
	if minNew.Head == nil || minNew.Degree() <= 0 || minNew.Head.Coeff == nil || minNew.Head.Coeff.IsZero() {
		return nil, nil, nil, fmt.Errorf("ChangeModelXMinusMY: transformed minimal polynomial not univariate in %s", ext.ExtVar)
	}
	if !minNew.Head.Coeff.IsOne() {
		minNew, err = minNew.DivByCoeff(minNew.Head.Coeff)
		if err != nil {
			return nil, nil, nil, fmt.Errorf("ChangeModelXMinusMY: failed to normalize transformed minimal polynomial: %w", err)
		}
	}
	// Trager Ch.5.4 model changes must preserve the extension degree.
	// If substitution x -> x + m*y drops degree (e.g., quadratic -> linear),
	// the transformed model is degenerate and must be rejected.
	if minNew.Degree() != ext.MinimalPoly.Degree() {
		return nil, nil, nil, fmt.Errorf(
			"ChangeModelXMinusMY: transformed minimal polynomial degree changed (%d -> %d)",
			ext.MinimalPoly.Degree(),
			minNew.Degree(),
		)
	}

	extNew := NewAlgebraicExtension(minNew, ext.BaseVar, ext.ExtVar)
	basisNew, err := ComputeIntegralBasis(extNew)
	if err != nil {
		return nil, nil, nil, err
	}

	// Transform function representation in the same way.
	fRat := zPolyToRationalFunc(f.Rep)
	fSub, err := substituteRationalWithMap(fRat, subs)
	if err != nil {
		return nil, nil, nil, err
	}
	fNum := polynomial.PolyMVToPolyOverField(fSub.Num, ext.ExtVar)
	fDen := polynomial.PolyMVToPolyOverField(fSub.Den, ext.ExtVar)
	if fNum == nil || fDen == nil || fDen.IsZero() {
		return nil, nil, nil, fmt.Errorf("ChangeModelXMinusMY: transformed function is invalid")
	}
	fNew, err := rationalToAlgebraicFunction(fNum, fDen, extNew)
	if err != nil {
		return nil, nil, nil, err
	}

	return fNew, extNew, basisNew, nil
}

// ChooseModelShiftAvoidingBranchPoles picks an integer m (from candidates) such that
// in the transformed model X = x - m*y, the pole support of f is coprime to the
// discriminant of an integral basis of the new presentation.
func ChooseModelShiftAvoidingBranchPoles(
	f *AlgebraicFunction,
	ext *AlgebraicExtension,
	candidates []int,
) (int, *AlgebraicFunction, *AlgebraicExtension, *IntegralBasis, error) {
	if len(candidates) == 0 {
		candidates = []int{1, -1, 2, -2, 3, -3, 4, -4}
	}
	for _, m := range candidates {
		fNew, extNew, basisNew, err := ChangeModelXMinusMY(f, ext, m)
		if err != nil {
			continue
		}
		ok, err := modelShiftAvoidsBranchPoles(fNew, basisNew)
		if err != nil {
			continue
		}
		if ok {
			return m, fNew, extNew, basisNew, nil
		}
	}
	return 0, nil, nil, nil, fmt.Errorf("ChooseModelShiftAvoidingBranchPoles: no valid shift found")
}

func modelShiftAvoidsBranchPoles(f *AlgebraicFunction, basis *IntegralBasis) (bool, error) {
	if f == nil || basis == nil || basis.Extension == nil {
		return false, fmt.Errorf("modelShiftAvoidsBranchPoles: missing inputs")
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		return false, err
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.Den == nil || c.Den.IsOne() {
			continue
		}
		d, err := polyMVToPolyOverField(c.Den, basis.Extension.BaseVar)
		if err != nil {
			return false, err
		}
		if d != nil && !d.IsZero() {
			denoms = append(denoms, d)
		}
	}
	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil || denomPoly.IsZero() || denomPoly.Degree() <= 0 {
		return true, nil
	}
	denPrime, err := denomPoly.Differentiate()
	if err != nil {
		return false, err
	}
	support, err := tragerSupportPolynomial(denomPoly, denPrime)
	if err != nil {
		return false, err
	}
	if support == nil || support.IsZero() || support.Degree() <= 0 {
		return true, nil
	}
	sq, err := polynomial.Squarefree(support)
	if err != nil {
		return false, err
	}
	for i := 1; i < len(sq); i++ {
		fac := sq[i]
		if fac == nil || fac.IsZero() || fac.Degree() <= 0 {
			continue
		}
		if ramifiedAtPrimeForModelCheck(fac, basis.Extension) {
			return false, nil
		}
	}
	return true, nil
}

func ramifiedAtPrimeForModelCheck(p *polynomial.PolyOverField, ext *AlgebraicExtension) bool {
	if p == nil || p.IsZero() || ext == nil || ext.MinimalPoly == nil {
		return false
	}
	min := ext.MinimalPoly
	if min.Degree() == 2 {
		a1 := polynomial.NewRationalZero()
		for t := min.Head; t != nil; t = t.Next {
			if t.Exp == 1 && t.Coeff != nil {
				a1 = t.Coeff
				break
			}
		}
		a0 := polynomial.NewRationalZero()
		if min.Const != nil {
			a0 = min.Const
		}
		four := polynomial.NewRationalConst(big.NewRat(4, 1))
		disc := a1.Mul(a1).Sub(four.Mul(a0)).Simplify()
		return rationalFuncValuationAtPrime(disc, p, ext.BaseVar) > 0
	}
	return isRamifiedFactor(p, ext)
}
