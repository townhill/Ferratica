package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// ComputeSecondKindDifferentials computes representatives for Ω̄₂/(Ω_ex+Ω₁)
// using the S/T construction from Schultz Lemma 5.5 (NewMath pages 20-21).
//
// We build:
//
//	S = {x^l * η_i dx}
//	T = {d(x^l * η_i)}
//
// and select representatives from S that are linearly independent (over constants)
// modulo the span of T, returning g representatives for genus g.
func ComputeSecondKindDifferentials(
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) ([]*AlgebraicFunction, error) {
	if basis == nil || basis.Extension == nil {
		return nil, fmt.Errorf("ComputeSecondKindDifferentials: nil basis or extension")
	}
	g := Genus(basis)
	if g <= 0 {
		return nil, nil
	}
	if len(basis.Elements) == 0 {
		return nil, nil
	}
	if D == nil {
		D = polynomial.CreateBaseDiffOperator(basis.Extension.BaseVar)
	}

	delta := secondKindInfinityPoleOrders(basis)
	r := 0
	for _, d := range delta {
		if d > r {
			r = d
		}
	}
	if r < 1 {
		r = 1
	}

	xPowers, err := precomputeXPowers(basis.Extension.BaseVar, r+2*g+2)
	if err != nil {
		return nil, err
	}

	// T: exact differential generators d(x^l * eta_i) for 0 <= l <= r-delta_i.
	exactSpan := make([]*AlgebraicFunction, 0, len(basis.Elements)*(r+1))
	for i, eta := range basis.Elements {
		if eta == nil || eta.Rep == nil || eta.Rep.IsZero() {
			continue
		}
		maxL := r - delta[i]
		if maxL < 0 {
			continue
		}
		for l := 0; l <= maxL; l++ {
			w := eta.Scale(xPowers[l])
			dw, derr := w.Deriv(D)
			if derr != nil || dw == nil || dw.Rep == nil || dw.Rep.IsZero() {
				continue
			}
			exactSpan = append(exactSpan, dw)
		}
	}

	// S: candidate representatives x^l * eta_i, 0 <= l <= r, then extend if needed.
	//
	// Lemma 5.5 hardening: when the model's holomorphic basis is known exactly, EXCLUDE it from
	// the selection span, so a chosen representative is genuinely second-kind — without this,
	// the selection can return a FIRST-kind class (observed on y³=x²+2: y ≡ (4/5)·(dx/y²
	// coefficient) modulo d(xy), so "w2 = y" was a holomorphic class in disguise).
	//
	// Residues at infinity (Ferratica-zoqh1): when x = ∞ splits into m > 1 places, the
	// candidates xˡ·ηᵢ also reach the m − 1 third-kind directions of Ω₃^∞/Ω₁ (y·dx on
	// y² = x⁴+2x has residues ∓1 at ∞±), so g + m − 1 classes are selected and the residues at
	// the infinite places are then REMOVED (Schultz Lemma 5.2(3) and the last sentence of
	// Lemma 5.5, printed pp.18/20); every returned representative is re-verified to have residue
	// 0 at every place over ∞. Where no exact residue model exists (several places over ∞ on a
	// non-hyperelliptic model, or non-rational coefficients) the selection is returned as before
	// and is NOT residue-verified — it is descriptive data only; the verdict-bearing
	// CertifyFirstSecondKindObstruction performs its own verified selection.
	target := g
	var resModel *infinityResidueModel
	if m, why := newInfinityResidueModel(basis.Extension); why == "" && m != nil && m.places > 1 &&
		basis.Extension.MinimalPoly.Degree() == 2 && hyperellipticRadicandSquarefree(basis.Extension) {
		resModel = m
		target = g + m.places - 1
	}
	selected := make([]*AlgebraicFunction, 0, target)
	span := append([]*AlgebraicFunction{}, exactSpan...)
	if w1s, okW1 := knownHolomorphicBasis(basis); okW1 {
		span = append(span, w1s...)
	}

	considerCandidates := func(maxL int) error {
		for l := 0; l <= maxL && len(selected) < target; l++ {
			for _, eta := range basis.Elements {
				if eta == nil || eta.Rep == nil || eta.Rep.IsZero() {
					continue
				}
				cand := eta.Scale(xPowers[l])
				if cand == nil || cand.Rep == nil || cand.Rep.IsZero() {
					continue
				}
				inSpan, serr := inConstantSpanModuloBasis(cand, span, basis)
				if serr != nil {
					return serr
				}
				if !inSpan {
					selected = append(selected, cand)
					span = append(span, cand)
					if len(selected) == target {
						return nil
					}
				}
			}
		}
		return nil
	}

	if err := considerCandidates(r); err != nil {
		return nil, err
	}
	if len(selected) < target {
		if err := considerCandidates(r + 2*g + 2); err != nil {
			return nil, err
		}
	}
	if len(selected) < target {
		return nil, fmt.Errorf("ComputeSecondKindDifferentials: found %d independent representatives, need %d", len(selected), target)
	}
	if resModel != nil {
		second, _, ok := resModel.splitSecondAndThirdKind(selected)
		if !ok || len(second) != g {
			return nil, fmt.Errorf("ComputeSecondKindDifferentials: could not remove the residues at the %d places over x = ∞ (Schultz Lemma 5.2)", resModel.places)
		}
		return second, nil
	}
	return selected, nil
}

func secondKindInfinityPoleOrders(basis *IntegralBasis) []int {
	out := make([]int, len(basis.Elements))
	for i, eta := range basis.Elements {
		ord := 0
		if i < len(basis.InfinityOrders) && basis.InfinityOrders[i] != nil {
			ord = ceilNegRat(basis.InfinityOrders[i])
		} else if eta != nil {
			if v, err := valuationAtInfinityFromNorm(eta); err == nil {
				if v < 0 {
					ord = -v
				}
			}
		}
		if ord < 0 {
			ord = 0
		}
		out[i] = ord
	}
	return out
}

func ceilNegRat(v *big.Rat) int {
	if v == nil || v.Sign() >= 0 {
		return 0
	}
	num := new(big.Int).Set(v.Num())
	den := new(big.Int).Set(v.Denom())
	num.Neg(num) // abs value for negative v
	q, r := new(big.Int).QuoRem(num, den, new(big.Int))
	if r.Sign() != 0 {
		q.Add(q, big.NewInt(1))
	}
	return int(q.Int64())
}

func precomputeXPowers(varName string, maxPow int) ([]*polynomial.RationalFunc, error) {
	if varName == "" {
		return nil, fmt.Errorf("precomputeXPowers: empty base variable")
	}
	if maxPow < 0 {
		maxPow = 0
	}
	out := make([]*polynomial.RationalFunc, maxPow+1)
	out[0] = polynomial.NewRationalOne()
	x := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(varName),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	for i := 1; i <= maxPow; i++ {
		out[i] = out[i-1].Mul(x).Simplify()
	}
	return out, nil
}

func inConstantSpanModuloBasis(
	target *AlgebraicFunction,
	span []*AlgebraicFunction,
	basis *IntegralBasis,
) (bool, error) {
	_, ok, err := constantSpanCoefficientsModuloBasis(target, span, basis)
	return ok, err
}

func constantSpanCoefficientsModuloBasis(
	target *AlgebraicFunction,
	span []*AlgebraicFunction,
	basis *IntegralBasis,
) ([]*big.Rat, bool, error) {
	if target == nil || target.Rep == nil || target.Rep.IsZero() {
		return make([]*big.Rat, len(span)), true, nil
	}
	if len(span) == 0 {
		return nil, false, nil
	}
	if basis == nil || basis.Extension == nil {
		return nil, false, fmt.Errorf("inConstantSpanModuloBasis: missing basis/extension")
	}

	baseVar := basis.Extension.BaseVar
	targetCoords, err := getCoordinates(target, basis, nil)
	if err != nil {
		return nil, false, err
	}
	spanCoords := make([][]*polynomial.RationalFunc, len(span))
	for i, v := range span {
		coords, cerr := getCoordinates(v, basis, nil)
		if cerr != nil {
			return nil, false, cerr
		}
		spanCoords[i] = coords
	}

	A := make([][]*big.Rat, 0)
	bVec := make([]*big.Rat, 0)

	nCoords := len(targetCoords)
	for k := 0; k < nCoords; k++ {
		denPolys := make([]*polynomial.PolyOverField, 0, len(span)+1)
		targetRF := targetCoords[k]
		if targetRF == nil {
			targetRF = polynomial.NewRationalZero()
		}
		if targetRF != nil && !targetRF.Den.IsOne() {
			dp, derr := polyMVToPolyOverField(targetRF.Den, baseVar)
			if derr != nil {
				return nil, false, derr
			}
			denPolys = append(denPolys, dp)
		}
		for i := range span {
			rf := spanCoords[i][k]
			if rf == nil {
				rf = polynomial.NewRationalZero()
				spanCoords[i][k] = rf
			}
			if rf == nil || rf.Den.IsOne() {
				continue
			}
			dp, derr := polyMVToPolyOverField(rf.Den, baseVar)
			if derr != nil {
				return nil, false, derr
			}
			denPolys = append(denPolys, dp)
		}

		lcmDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		if len(denPolys) > 0 {
			lcmDen, _ = polynomial.PolyLCMList(denPolys)
			if lcmDen == nil || lcmDen.IsZero() {
				lcmDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
			}
		}
		lcmRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(lcmDen)
		if err != nil {
			return nil, false, err
		}

		targetScaled := targetRF.Mul(lcmRF).Simplify()
		targetScaled, okT := foldConstantDenominator(targetScaled)
		if !okT {
			return nil, false, fmt.Errorf("target scaled coefficient still non-polynomial")
		}
		targetPoly, err := polyMVToPolyOverField(targetScaled.Num, baseVar)
		if err != nil {
			return nil, false, err
		}

		spanPolys := make([]*polynomial.PolyOverField, len(span))
		maxDeg := targetPoly.Degree()
		for i := range span {
			scaled := spanCoords[i][k].Mul(lcmRF).Simplify()
			scaled, okS := foldConstantDenominator(scaled)
			if !okS {
				return nil, false, fmt.Errorf("span scaled coefficient still non-polynomial")
			}
			p, perr := polyMVToPolyOverField(scaled.Num, baseVar)
			if perr != nil {
				return nil, false, perr
			}
			spanPolys[i] = p
			if p.Degree() > maxDeg {
				maxDeg = p.Degree()
			}
		}

		for exp := 0; exp <= maxDeg; exp++ {
			rhs, err := polyCoeffConstAt(targetPoly, exp, baseVar)
			if err != nil {
				return nil, false, err
			}
			row := make([]*big.Rat, len(span))
			allZero := true
			for i := range span {
				coeff, cerr := polyCoeffConstAt(spanPolys[i], exp, baseVar)
				if cerr != nil {
					return nil, false, cerr
				}
				row[i] = coeff
				if coeff.Sign() != 0 {
					allZero = false
				}
			}
			if allZero && rhs.Sign() == 0 {
				continue
			}
			if allZero && rhs.Sign() != 0 {
				return nil, false, nil
			}
			A = append(A, row)
			bVec = append(bVec, rhs)
		}
	}

	if len(A) == 0 {
		// No constraints => target must be zero to belong to span.
		return nil, false, nil
	}
	coeffs, ok := solveRationalLinearSystem(A, bVec)
	if !ok {
		return nil, false, nil
	}
	return coeffs, true, nil
}

func polyCoeffConstAt(p *polynomial.PolyOverField, exp int, varName string) (*big.Rat, error) {
	if p == nil || p.IsZero() {
		return big.NewRat(0, 1), nil
	}
	if p.Var != "" && p.Var != varName {
		return nil, fmt.Errorf("polyCoeffConstAt: unexpected polynomial variable %q (expected %q)", p.Var, varName)
	}

	var coeff *polynomial.RationalFunc
	if exp == 0 {
		coeff = p.Const
	} else {
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp == exp {
				coeff = t.Coeff
				break
			}
		}
	}
	if coeff == nil || coeff.IsZero() {
		return big.NewRat(0, 1), nil
	}
	coeff = coeff.Simplify()
	if !coeff.IsConstant() {
		return nil, fmt.Errorf("polyCoeffConstAt: non-constant coefficient %v", coeff)
	}

	num := big.NewRat(0, 1)
	if coeff.Num != nil && coeff.Num.Const != nil {
		num = new(big.Rat).Set(coeff.Num.Const)
	}
	den := big.NewRat(1, 1)
	if coeff.Den != nil && coeff.Den.Const != nil {
		den = new(big.Rat).Set(coeff.Den.Const)
	}
	if den.Sign() == 0 {
		return nil, fmt.Errorf("polyCoeffConstAt: zero denominator")
	}
	return new(big.Rat).Quo(num, den), nil
}

func solveRationalLinearSystem(A [][]*big.Rat, b []*big.Rat) ([]*big.Rat, bool) {
	if len(A) == 0 {
		return nil, true
	}
	m := len(A)
	n := len(A[0])

	aug := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		aug[i] = make([]*big.Rat, n+1)
		for j := 0; j < n; j++ {
			if A[i][j] == nil {
				aug[i][j] = big.NewRat(0, 1)
			} else {
				aug[i][j] = new(big.Rat).Set(A[i][j])
			}
		}
		if i < len(b) && b[i] != nil {
			aug[i][n] = new(big.Rat).Set(b[i])
		} else {
			aug[i][n] = big.NewRat(0, 1)
		}
	}

	row := 0
	for col := 0; col < n && row < m; col++ {
		pivot := -1
		for r := row; r < m; r++ {
			if aug[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot == -1 {
			continue
		}
		if pivot != row {
			aug[row], aug[pivot] = aug[pivot], aug[row]
		}

		pv := new(big.Rat).Set(aug[row][col])
		for c := col; c <= n; c++ {
			aug[row][c] = new(big.Rat).Quo(aug[row][c], pv)
		}
		for r := 0; r < m; r++ {
			if r == row || aug[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(aug[r][col])
			for c := col; c <= n; c++ {
				tmp := new(big.Rat).Mul(f, aug[row][c])
				aug[r][c] = new(big.Rat).Sub(aug[r][c], tmp)
			}
		}
		row++
	}

	for r := 0; r < m; r++ {
		allZero := true
		for c := 0; c < n; c++ {
			if aug[r][c].Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero && aug[r][n].Sign() != 0 {
			return nil, false
		}
	}

	// Read one solution with free variables set to zero.
	x := make([]*big.Rat, n)
	for i := range x {
		x[i] = big.NewRat(0, 1)
	}
	for r := 0; r < m; r++ {
		pivotCol := -1
		for c := 0; c < n; c++ {
			if aug[r][c].Sign() != 0 {
				pivotCol = c
				break
			}
		}
		if pivotCol >= 0 {
			x[pivotCol] = new(big.Rat).Set(aug[r][n])
		}
	}
	return x, true
}

// foldConstantDenominator absorbs a CONSTANT denominator into the numerator's rational
// coefficients (a monic LCM clears the polynomial part of a denominator like 3·(x²+2) but
// leaves the constant 3, which is still a polynomial coefficient, not a failure).
func foldConstantDenominator(rf *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if rf == nil {
		return nil, false
	}
	if rf.Den == nil || rf.Den.IsOne() {
		return rf, true
	}
	if rf.Den.Var != "" {
		return rf, false
	}
	c := rf.Den.Const
	if c == nil || c.Sign() == 0 {
		return rf, false
	}
	inv := new(big.Rat).Inv(c)
	num := polynomial.NewPolyConst(inv).Mul(rf.Num)
	return polynomial.NewRationalFunc(num, polynomial.NewPolyConst(big.NewRat(1, 1))), true
}
