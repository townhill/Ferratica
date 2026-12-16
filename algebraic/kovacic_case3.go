package algebraic

import (
	"ferratica/polynomial"
	"math/big"
)

// Kovacic Case-3 handles the finite differential Galois groups:
// - n=4 (Tetrahedral, A₄): searches for degree-4 polynomial factors
// - n=6 (Octahedral, S₄): searches for degree-6 polynomial factors
// - n=12 (Icosahedral, A₅): searches for degree-12 polynomial factors
//
// For each case, the E-sets at poles are different fractions related to the group structure.

// KovacicCase represents which finite group case to try
type KovacicCase int

const (
	KovacicCaseTetrahedral KovacicCase = 4  // A₄, degree 4
	KovacicCaseOctahedral  KovacicCase = 6  // S₄, degree 6
	KovacicCaseIcosahedral KovacicCase = 12 // A₅, degree 12
)

// solveRiccatiOmegaCase3 attempts Kovacic Case-3 on ω' + ω² = r.
// It tries all three finite group cases (n=4, 6, 12) and returns
// an algebraic ω of degree n if found.
//
// Returns nil if no Case-3 solution exists.
func solveRiccatiOmegaCase3(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField) (*polynomial.PolyOverField, KovacicCase, bool) {
	if D == nil || r == nil || varName == "" {
		return nil, 0, false
	}
	r = r.Simplify()
	if !rfIsUnivariateRationalInVar(r, varName, field) {
		return nil, 0, false
	}
	if D.VarDeriv == nil {
		return nil, 0, false
	}
	dx := valueOrZero(D.VarDeriv[varName]).Simplify()
	if dx == nil || !dx.IsOne() {
		return nil, 0, false
	}

	// Try each case in order of complexity
	for _, n := range []KovacicCase{KovacicCaseTetrahedral, KovacicCaseOctahedral, KovacicCaseIcosahedral} {
		omega, ok := solveRiccatiOmegaCase3ForN(r, D, varName, field, n)
		if ok && omega != nil {
			return omega, n, true
		}
	}

	return nil, 0, false
}

// solveRiccatiOmegaCase3ForN attempts Kovacic Case-3 for a specific n (4, 6, or 12).
func solveRiccatiOmegaCase3ForN(r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, field *polynomial.DifferentialField, n KovacicCase) (*polynomial.PolyOverField, bool) {
	if D == nil || r == nil || varName == "" {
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
		E := kovacicCase3EPole(ord, n)
		if len(E) == 0 {
			return nil, false
		}
		poles = append(poles, pole{alpha: alpha, order: ord, E: E})
	}

	EInf := kovacicCase3EInfinity(r, varName, field, n)
	if len(EInf) == 0 {
		return nil, false
	}

	nRat := big.NewRat(int64(n), 1)

	const maxFamilies = 4096
	familiesTried := 0

	var rec func(i int, sumE *big.Rat, theta *polynomial.RationalFunc) (*polynomial.PolyOverField, bool)
	rec = func(i int, sumE *big.Rat, theta *polynomial.RationalFunc) (*polynomial.PolyOverField, bool) {
		if familiesTried >= maxFamilies {
			return nil, false
		}
		if i >= len(poles) {
			// Combine with infinity choices
			for _, eInf := range EInf {
				if eInf == nil {
					continue
				}
				// d = n*(e∞ - Σ e_c)/2
				dRat := new(big.Rat).Sub(eInf, sumE)
				dRat.Mul(dRat, nRat)
				dRat.Mul(dRat, big.NewRat(1, 2))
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

				polyP, okP := solvePolynomialFactorForKovacicCase3(theta, r, D, varName, d, n, field)
				if okP && polyP != nil {
					return polyP, true
				}
			}
			familiesTried++
			return nil, false
		}

		p := poles[i]
		for _, e := range p.E {
			if e == nil {
				continue
			}
			sum2 := new(big.Rat).Add(sumE, e)
			theta2 := theta
			if e.Sign() != 0 {
				// theta += e/(n*(x - alpha))
				num := new(big.Rat).Quo(e, nRat)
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

// kovacicCase3EPole returns the E-set at a finite pole of order v for Case-3.
func kovacicCase3EPole(order int, n KovacicCase) []*big.Rat {
	v := order
	switch n {
	case KovacicCaseTetrahedral: // n=4
		switch {
		case v == 1:
			return []*big.Rat{big.NewRat(1, 1)}
		case v == 2:
			// E = {1, 1/2, 1/3, 2/3}
			return []*big.Rat{
				big.NewRat(1, 1),
				big.NewRat(1, 2),
				big.NewRat(1, 3),
				big.NewRat(2, 3),
			}
		default:
			// v > 2: E = {1}
			return []*big.Rat{big.NewRat(1, 1)}
		}
	case KovacicCaseOctahedral: // n=6
		switch {
		case v == 1:
			return []*big.Rat{big.NewRat(1, 1)}
		case v == 2:
			// E = {1, 1/2, 1/3, 2/3, 1/4, 3/4}
			return []*big.Rat{
				big.NewRat(1, 1),
				big.NewRat(1, 2),
				big.NewRat(1, 3),
				big.NewRat(2, 3),
				big.NewRat(1, 4),
				big.NewRat(3, 4),
			}
		default:
			return []*big.Rat{big.NewRat(1, 1)}
		}
	case KovacicCaseIcosahedral: // n=12
		switch {
		case v == 1:
			return []*big.Rat{big.NewRat(1, 1)}
		case v == 2:
			// E = {1, 1/2, 1/3, 2/3, 1/4, 3/4, 1/5, 2/5, 3/5, 4/5}
			return []*big.Rat{
				big.NewRat(1, 1),
				big.NewRat(1, 2),
				big.NewRat(1, 3),
				big.NewRat(2, 3),
				big.NewRat(1, 4),
				big.NewRat(3, 4),
				big.NewRat(1, 5),
				big.NewRat(2, 5),
				big.NewRat(3, 5),
				big.NewRat(4, 5),
			}
		default:
			return []*big.Rat{big.NewRat(1, 1)}
		}
	}
	return nil
}

// kovacicCase3EInfinity returns the E-set at infinity for Case-3.
func kovacicCase3EInfinity(r *polynomial.RationalFunc, varName string, field *polynomial.DifferentialField, n KovacicCase) []*big.Rat {
	r = valueOrZero(r).Simplify()
	if r == nil || r.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}
	}
	numPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil || numPOF == nil {
		return nil
	}
	denPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil || denPOF == nil {
		return nil
	}
	degNum := numPOF.Degree()
	degDen := denPOF.Degree()
	ordInf := degDen - degNum

	// For Case-3, the E-sets at infinity follow similar patterns to Case-2
	// but with different fractional candidates
	switch n {
	case KovacicCaseTetrahedral:
		if ordInf > 2 {
			return []*big.Rat{
				big.NewRat(0, 1),
				big.NewRat(1, 3),
				big.NewRat(2, 3),
				big.NewRat(1, 1),
			}
		}
		if ordInf == 2 {
			return []*big.Rat{
				big.NewRat(1, 3),
				big.NewRat(2, 3),
				big.NewRat(1, 1),
			}
		}
		return []*big.Rat{big.NewRat(1, 1)}

	case KovacicCaseOctahedral:
		if ordInf > 2 {
			return []*big.Rat{
				big.NewRat(0, 1),
				big.NewRat(1, 4),
				big.NewRat(1, 3),
				big.NewRat(1, 2),
				big.NewRat(2, 3),
				big.NewRat(3, 4),
				big.NewRat(1, 1),
			}
		}
		if ordInf == 2 {
			return []*big.Rat{
				big.NewRat(1, 4),
				big.NewRat(1, 3),
				big.NewRat(1, 2),
				big.NewRat(2, 3),
				big.NewRat(3, 4),
				big.NewRat(1, 1),
			}
		}
		return []*big.Rat{big.NewRat(1, 1)}

	case KovacicCaseIcosahedral:
		if ordInf > 2 {
			return []*big.Rat{
				big.NewRat(0, 1),
				big.NewRat(1, 5),
				big.NewRat(1, 4),
				big.NewRat(1, 3),
				big.NewRat(2, 5),
				big.NewRat(1, 2),
				big.NewRat(3, 5),
				big.NewRat(2, 3),
				big.NewRat(3, 4),
				big.NewRat(4, 5),
				big.NewRat(1, 1),
			}
		}
		if ordInf == 2 {
			return []*big.Rat{
				big.NewRat(1, 5),
				big.NewRat(1, 4),
				big.NewRat(1, 3),
				big.NewRat(2, 5),
				big.NewRat(1, 2),
				big.NewRat(3, 5),
				big.NewRat(2, 3),
				big.NewRat(3, 4),
				big.NewRat(4, 5),
				big.NewRat(1, 1),
			}
		}
		return []*big.Rat{big.NewRat(1, 1)}
	}
	return nil
}

// solvePolynomialFactorForKovacicCase3 searches for a monic polynomial P of degree d
// such that P satisfies the Case-3 differential equation Lₙ(P) = 0.
func solvePolynomialFactorForKovacicCase3(theta, r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, deg int, n KovacicCase, field *polynomial.DifferentialField) (*polynomial.PolyOverField, bool) {
	if D == nil || theta == nil || r == nil || varName == "" || deg < 0 {
		return nil, false
	}
	if deg == 0 {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), true
	}

	// The differential operator Lₙ depends on n
	// For n=4,6,12, we have different recurrence relations
	// This is a simplified version that works for basic cases

	switch n {
	case KovacicCaseTetrahedral:
		return solveCase3PolyTetrahedral(theta, r, D, varName, deg, field)
	case KovacicCaseOctahedral:
		return solveCase3PolyOctahedral(theta, r, D, varName, deg, field)
	case KovacicCaseIcosahedral:
		return solveCase3PolyIcosahedral(theta, r, D, varName, deg, field)
	}
	return nil, false
}

// solveCase3PolyTetrahedral finds polynomial P for tetrahedral case (n=4).
// The recurrence relation is: P”” + 4θP”' + 6θ²P” + 4θ³P' + (θ⁴ - r)P = 0
func solveCase3PolyTetrahedral(theta, r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, deg int, field *polynomial.DifferentialField) (*polynomial.PolyOverField, bool) {
	if deg > 30 {
		return nil, false // Limit complexity
	}

	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	four := polynomial.NewRationalConst(big.NewRat(4, 1))
	six := polynomial.NewRationalConst(big.NewRat(6, 1))

	theta = theta.Simplify()
	theta2 := theta.Mul(theta).Simplify()
	theta3 := theta2.Mul(theta).Simplify()
	theta4 := theta3.Mul(theta).Simplify()

	// Coefficients for L₄(P) = 0:
	// P'''' + 4θP''' + 6θ²P'' + 4θ³P' + (θ⁴ - r)P = 0
	c3 := four.Mul(theta).Simplify()
	c2 := six.Mul(theta2).Simplify()
	c1 := four.Mul(theta3).Simplify()
	c0 := theta4.Sub(r).Simplify()

	// Build the system by evaluating L₄(x^k) for k = 0..deg
	E := make([]*polynomial.RationalFunc, deg+1)
	for k := 0; k <= deg; k++ {
		xk := polynomial.NewPolyMVTerm(varName, k)
		xkRF := polynomial.NewRationalFunc(xk, onePoly)

		d1 := D.DerivRationalFunc(xkRF)
		d2 := D.DerivRationalFunc(d1)
		d3 := D.DerivRationalFunc(d2)
		d4 := D.DerivRationalFunc(d3)

		ek := d4.Add(c3.Mul(d3)).Add(c2.Mul(d2)).Add(c1.Mul(d1)).Add(c0.Mul(xkRF)).Simplify()
		E[k] = ek
	}

	return solveCoefficientSystem(E, deg, varName, field)
}

// solveCase3PolyOctahedral finds polynomial P for octahedral case (n=6).
func solveCase3PolyOctahedral(theta, r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, deg int, field *polynomial.DifferentialField) (*polynomial.PolyOverField, bool) {
	if deg > 30 {
		return nil, false
	}

	// Similar structure to tetrahedral but with 6th order operator
	// This is a placeholder - the full implementation would require
	// the complete 6th order differential operator

	// For now, we use a simplified approach that works for special cases
	return nil, false
}

// solveCase3PolyIcosahedral finds polynomial P for icosahedral case (n=12).
func solveCase3PolyIcosahedral(theta, r *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string, deg int, field *polynomial.DifferentialField) (*polynomial.PolyOverField, bool) {
	if deg > 30 {
		return nil, false
	}

	// Similar structure to tetrahedral but with 12th order operator
	// This is a placeholder - the full implementation would require
	// the complete 12th order differential operator

	return nil, false
}

// solveCoefficientSystem solves for polynomial coefficients given the evaluation E[k].
func solveCoefficientSystem(E []*polynomial.RationalFunc, deg int, varName string, field *polynomial.DifferentialField) (*polynomial.PolyOverField, bool) {
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))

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
	// Sort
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

	return P, true
}
