package algebraic

import (
	"ferratica/polynomial"
	"math/big"
)

// solveRiccatiOmegaCase2Quadratic attempts Kovacic Case-2 on w” = r*w and returns
// a (generally quadratic-algebraic) ω satisfying D(ω) + ω^2 = r, represented as a
// QuadraticExpr.
//
// This does NOT make the coupled system solver fully Liouvillian yet; it is currently
// used as a witness path for “needs quadratic extension”.
func solveRiccatiOmegaCase2Quadratic(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField) (*QuadraticExpr, bool) {
	if D == nil || r == nil || varName == "" {
		return nil, false
	}
	r = r.Simplify()
	if !rfIsUnivariateRationalInVar(r, varName, field) {
		return nil, false
	}
	if D.VarDeriv == nil {
		return nil, false
	}
	dx := valueOrZero(D.VarDeriv[varName]).Simplify()
	if dx == nil || !dx.IsOne() {
		return nil, false
	}

	type pole struct {
		alpha *big.Rat
		order int
		E     []*big.Rat
	}

	poleOrders, ok := rationalLinearPoleOrders(r, varName)
	if !ok {
		return nil, false
	}
	poles := make([]pole, 0, len(poleOrders))
	for key, ord := range poleOrders {
		alpha := new(big.Rat)
		if _, ok := alpha.SetString(key); !ok {
			return nil, false
		}
		if ord <= 0 {
			continue
		}
		E := make([]*big.Rat, 0, 3)
		switch {
		case ord == 1:
			E = append(E, big.NewRat(4, 1))
		case ord == 2:
			// Ec = {2, 2 ± 2*sqrt(1+4b)} with integer-only filtering.
			E = append(E, big.NewRat(2, 1))
			b2, ok2 := coeffDoublePoleAt(r, varName, alpha)
			if ok2 && b2 != nil {
				disc := new(big.Rat).Mul(big.NewRat(4, 1), b2)
				disc.Add(disc, big.NewRat(1, 1))
				if sqrtDisc, okS := sqrtRatIfSquare(disc); okS && sqrtDisc != nil {
					twoS := new(big.Rat).Mul(big.NewRat(2, 1), sqrtDisc)
					ePlus := new(big.Rat).Add(big.NewRat(2, 1), twoS)
					eMinus := new(big.Rat).Sub(big.NewRat(2, 1), twoS)
					if ePlus.IsInt() {
						E = append(E, ePlus)
					}
					if eMinus.IsInt() {
						E = append(E, eMinus)
					}
				}
			}
		default:
			// Pole order v>2: Ec = {v}
			E = append(E, big.NewRat(int64(ord), 1))
		}

		// Deduplicate.
		seen := map[string]bool{}
		outE := make([]*big.Rat, 0, len(E))
		for _, e := range E {
			if e == nil {
				continue
			}
			k := e.RatString()
			if seen[k] {
				continue
			}
			seen[k] = true
			outE = append(outE, e)
		}
		poles = append(poles, pole{alpha: alpha, order: ord, E: outE})
	}

	EInf, ok := kovacicCase2InfinityE(r, varName, field)
	if !ok || len(EInf) == 0 {
		return nil, false
	}

	half := big.NewRat(1, 2)
	halfRF := polynomial.NewRationalConst(half)
	twoRF := polynomial.NewRationalConst(big.NewRat(2, 1))
	fourRF := polynomial.NewRationalConst(big.NewRat(4, 1))

	const maxFamilies = 4096
	familiesTried := 0

	var rec func(i int, sumE *big.Rat, theta *polynomial.RationalFunc) (*QuadraticExpr, bool)
	rec = func(i int, sumE *big.Rat, theta *polynomial.RationalFunc) (*QuadraticExpr, bool) {
		if familiesTried >= maxFamilies {
			return nil, false
		}
		if i >= len(poles) {
			// Combine with infinity choices.
			for _, eInf := range EInf {
				if eInf == nil || !eInf.IsInt() {
					continue
				}
				dRat := new(big.Rat).Sub(eInf, sumE)
				dRat.Mul(dRat, half) // d = (e∞ - Σ e_c)/2
				if dRat.Sign() < 0 || !dRat.IsInt() {
					continue
				}
				dNum := dRat.Num()
				if !dNum.IsInt64() {
					continue
				}
				d := int(dNum.Int64())
				if d < 0 || d > 60 {
					continue
				}

				polyP, okP := solvePolynomialFactorForKovacicCase2(theta, r, D, varName, d, field)
				if !okP || polyP == nil {
					continue
				}

				phi := theta
				if d > 0 {
					pPrime := D.DerivRationalFunc(polyP)
					phi = phi.Add(pPrime.Div(polyP))
				}
				phi = phi.Simplify()

				// ω = (φ ± √Δ)/2 with Δ = 4r - φ^2 - 2φ'
				phiPrime := D.DerivRationalFunc(phi)
				delta := fourRF.Mul(r).Sub(phi.Mul(phi)).Sub(twoRF.Mul(phiPrime)).Simplify()

				phiHalf := phi.Mul(halfRF).Simplify()
				// Try both roots.
				for _, sgn := range []int{1, -1} {
					b := halfRF
					if sgn < 0 {
						b = b.Neg()
					}
					omega := NewQuadraticExpr(phiHalf, b, delta)

					if verifiesOmegaQuadratic(omega, r, D) {
						return omega, true
					}
				}
			}
			familiesTried++
			return nil, false
		}

		p := poles[i]
		for _, e := range p.E {
			if e == nil || !e.IsInt() {
				continue
			}
			sum2 := new(big.Rat).Add(sumE, e)
			theta2 := theta
			if e.Sign() != 0 {
				num := new(big.Rat).Mul(e, half) // e/2
				theta2 = theta2.Add(ratOverLinear(varName, num, p.alpha))
			}
			theta2 = theta2.Simplify()
			omega, ok := rec(i+1, sum2, theta2)
			if ok {
				return omega, true
			}
		}
		return nil, false
	}

	return rec(0, big.NewRat(0, 1), polynomial.NewRationalZero())
}

func kovacicCase2InfinityE(r *polynomial.RationalFunc, varName string, field *polynomial.DifferentialField) ([]*big.Rat, bool) {
	r = valueOrZero(r).Simplify()
	if r == nil || r.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}, true
	}
	numPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil || numPOF == nil {
		return nil, false
	}
	denPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil || denPOF == nil {
		return nil, false
	}
	degNum := numPOF.Degree()
	degDen := denPOF.Degree()
	ordInf := degDen - degNum

	if ordInf > 2 {
		return []*big.Rat{big.NewRat(0, 1), big.NewRat(2, 1), big.NewRat(4, 1)}, true
	}
	if ordInf == 2 {
		E := []*big.Rat{big.NewRat(2, 1)}
		lcNum, ok := constValueInField(numPOF.LeadingCoeff(), field)
		if !ok || lcNum == nil {
			return nil, false
		}
		lcDen, ok := constValueInField(denPOF.LeadingCoeff(), field)
		if !ok || lcDen == nil || lcDen.Sign() == 0 {
			return nil, false
		}
		b := new(big.Rat).Quo(lcNum, lcDen)
		disc := new(big.Rat).Mul(big.NewRat(4, 1), b)
		disc.Add(disc, big.NewRat(1, 1))
		if sqrtDisc, okS := sqrtRatIfSquare(disc); okS && sqrtDisc != nil {
			twoS := new(big.Rat).Mul(big.NewRat(2, 1), sqrtDisc)
			ePlus := new(big.Rat).Add(big.NewRat(2, 1), twoS)
			eMinus := new(big.Rat).Sub(big.NewRat(2, 1), twoS)
			if ePlus.IsInt() {
				E = append(E, ePlus)
			}
			if eMinus.IsInt() {
				E = append(E, eMinus)
			}
		}
		// Dedup.
		seen := map[string]bool{}
		out := make([]*big.Rat, 0, len(E))
		for _, e := range E {
			k := e.RatString()
			if seen[k] {
				continue
			}
			seen[k] = true
			out = append(out, e)
		}
		return out, true
	}

	// ordInf < 2: E∞ = {v} where v = ordInf.
	return []*big.Rat{big.NewRat(int64(ordInf), 1)}, true
}

func solvePolynomialFactorForKovacicCase2(theta, r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, deg int, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	if D == nil || theta == nil || r == nil || varName == "" || deg < 0 {
		return nil, false
	}
	if deg == 0 {
		return polynomial.NewRationalOne(), true
	}

	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	three := polynomial.NewRationalConst(big.NewRat(3, 1))
	four := polynomial.NewRationalConst(big.NewRat(4, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))

	theta = theta.Simplify()
	r = r.Simplify()

	theta1 := D.DerivRationalFunc(theta)
	theta2 := D.DerivRationalFunc(theta1)
	r1 := D.DerivRationalFunc(r)

	// Coefficients for L(p) = 0:
	// p''' + 3θ p'' + (3θ^2 + 3θ' -4r) p' + (θ'' + 3θθ' + θ^3 - 4rθ - 2r') p = 0
	c2 := three.Mul(theta).Simplify()
	c1 := three.Mul(theta.Mul(theta)).Add(three.Mul(theta1)).Sub(four.Mul(r)).Simplify()
	c0 := theta2.
		Add(three.Mul(theta.Mul(theta1))).
		Add(theta.Mul(theta).Mul(theta)).
		Sub(four.Mul(r).Mul(theta)).
		Sub(two.Mul(r1)).
		Simplify()

	E := make([]*polynomial.RationalFunc, 0, deg+1)
	for k := 0; k <= deg; k++ {
		xk := polynomial.NewPolyMVTerm(varName, k)
		xkRF := polynomial.NewRationalFunc(xk, onePoly)

		d1 := D.DerivRationalFunc(xkRF)
		d2 := D.DerivRationalFunc(d1)
		d3 := D.DerivRationalFunc(d2)

		ek := d3.Add(c2.Mul(d2)).Add(c1.Mul(d1)).Add(c0.Mul(xkRF)).Simplify()
		E = append(E, ek)
	}

	commonDen := onePoly
	for _, ek := range E {
		if ek == nil || ek.IsZero() {
			continue
		}
		commonDen = commonDen.Mul(ek.Den)
	}

	N := make([]*polynomial.PolyMV, deg+1)
	for k := 0; k <= deg; k++ {
		ek := E[k]
		if ek == nil || ek.IsZero() {
			N[k] = polynomial.NewPolyZero()
			continue
		}
		quot, err := polynomial.PolyMVExactDiv(commonDen, ek.Den)
		if err != nil {
			return nil, false
		}
		N[k] = ek.Num.Mul(quot)
	}

	coeffMaps := make([]map[int]*polynomial.RationalFunc, deg+1)
	allExps := make(map[int]bool)
	for k := 0; k <= deg; k++ {
		m, ok := polyMVUnivariateCoeffMapWithField(N[k], varName, field)
		if !ok {
			return nil, false
		}
		coeffMaps[k] = m
		for e := range m {
			allExps[e] = true
		}
	}

	exps := make([]int, 0, len(allExps))
	for e := range allExps {
		exps = append(exps, e)
	}
	for i := 0; i < len(exps); i++ {
		for j := i + 1; j < len(exps); j++ {
			if exps[j] < exps[i] {
				exps[i], exps[j] = exps[j], exps[i]
			}
		}
	}

	unknowns := deg
	aug := polynomial.NewRFMatrix(len(exps), unknowns+1)
	for i, e := range exps {
		rhs := polynomial.NewRationalZero()
		if c, ok := coeffMaps[deg][e]; ok && c != nil {
			rhs = c.Neg()
		}
		aug.Set(i, unknowns, rhs)

		for k := 0; k < deg; k++ {
			ck := polynomial.NewRationalZero()
			if c, ok := coeffMaps[k][e]; ok && c != nil {
				ck = c
			}
			aug.Set(i, k, ck)
		}
	}

	sol, err := polynomial.SolveLinearSystemAugmentedWithField(aug, field)
	if err != nil || len(sol) != unknowns {
		return nil, false
	}

	P := polynomial.NewPolyOverFieldMonomial(varName, polynomial.NewRationalOne(), deg)
	for k := 0; k < deg; k++ {
		pk := valueOrZero(sol[k])
		if polynomial.IsZeroInField(pk, field) {
			continue
		}
		term := polynomial.NewPolyOverFieldMonomial(varName, pk, k)
		P = P.Add(term)
	}

	Ppoly, err := polynomial.PolyOverFieldToRationalFuncMultivariate(P)
	if err != nil || Ppoly == nil {
		return nil, false
	}
	return Ppoly.Simplify(), true
}

func verifiesOmegaQuadratic(omega *QuadraticExpr, r *polynomial.RationalFunc, D *polynomial.DiffOperator) bool {
	if omega == nil || D == nil || r == nil {
		return false
	}
	dOmega, err := omega.Deriv(D)
	if err != nil {
		return false
	}
	omega2, err := omega.Mul(omega)
	if err != nil {
		return false
	}
	lhs, err := dOmega.Add(omega2)
	if err != nil {
		return false
	}
	rq := NewQuadraticExpr(r, polynomial.NewRationalZero(), omega.Delta)
	res, err := lhs.Sub(rq)
	if err != nil {
		return false
	}
	return res.IsZero()
}
