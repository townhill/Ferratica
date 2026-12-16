package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math/big"
)

// ErrHermiteReductionStalled means a Hermite reduction step solved the local
// linear system but did not lower the repeated-pole multiplicity measure. The
// caller must not accept the partially reduced state as a valid Hermite
// reduction; it should fall back to another exact method or report a clean
// unsupported/non-elementary remainder.
var ErrHermiteReductionStalled = errors.New("algebraic Hermite reduction stalled")

// ErrHermiteCoprimalityRequired means a Hermite reduction step reached a
// Trager Appendix A modular-inversion point without a certified unit modulo
// the active squarefree denominator factor. The caller must route to a model
// normalization/fallback path or return a typed unsupported result, not retry
// the same invalid modular inverse.
var ErrHermiteCoprimalityRequired = errors.New("algebraic Hermite reduction requires certified coprimality")

// ErrHermiteLocalSystemInconsistent means Trager's local linear system (6) for a repeated pole
// factor V (Ch.4 printed p.267) has no solution modulo V. Trager proves system (6) uniquely
// solvable in his setting (Ch.4 printed pp.266-267, conditions (4) and Lemma 4.2, for K(z)(y)
// with the derivation d/dz and gcd(V, V') = 1), so an inconsistent system is never a fact about
// the integrand: it signals a violated PRECONDITION. Observed causes: a special factor V of
// D(u) over a monomial base u (D V ≡ 0 mod V, so the system is identically zero mod V), and a
// non-constant generator left in the coefficients. The caller must report the integrand as
// undecided (unsupported), never as non-elementary (Ferratica-s3bey).
var ErrHermiteLocalSystemInconsistent = errors.New("algebraic Hermite reduction: local system (6) is inconsistent modulo V")

// ErrHermiteInvariantFailed means Hermite reduction produced a candidate pair
// (v,h) that does not satisfy f = D(v)+h in exact function-field arithmetic.
// Such a pair must never be consumed by the log-part algorithm.
var ErrHermiteInvariantFailed = errors.New("algebraic Hermite reduction invariant failed")

func hermiteExactQuotient(dividend, divisor *polynomial.PolyOverField, context string) (*polynomial.PolyOverField, error) {
	if dividend == nil || divisor == nil || divisor.IsZero() {
		return nil, fmt.Errorf("%w: %s: missing dividend or zero divisor", ErrHermiteCoprimalityRequired, context)
	}
	q, rem, err := polynomial.PolyDivide(dividend, divisor)
	if err != nil {
		return nil, fmt.Errorf("%w: %s: exact division failed: %v", ErrHermiteCoprimalityRequired, context, err)
	}
	if rem == nil || !rem.IsZero() {
		return nil, fmt.Errorf("%w: %s: non-exact denominator quotient (remainder=%v)", ErrHermiteCoprimalityRequired, context, rem)
	}
	return q, nil
}

func hermiteCertifiedModInverse(a, mod *polynomial.PolyOverField, context string) (*polynomial.PolyOverField, error) {
	if a == nil || mod == nil || mod.IsZero() {
		return nil, fmt.Errorf("%w: %s: missing polynomial or zero modulus", ErrHermiteCoprimalityRequired, context)
	}
	if a.IsZero() {
		return nil, fmt.Errorf("%w: %s: zero is not a unit modulo %v", ErrHermiteCoprimalityRequired, context, mod)
	}
	if mod.Degree() <= 0 {
		return nil, fmt.Errorf("%w: %s: modulus must have positive degree (mod=%v)", ErrHermiteCoprimalityRequired, context, mod)
	}
	g, err := polynomial.PolyGCD(a, mod)
	if err != nil {
		return nil, fmt.Errorf("%w: %s: gcd proof failed: %v", ErrHermiteCoprimalityRequired, context, err)
	}
	if g == nil || !g.IsOne() {
		return nil, fmt.Errorf("%w: %s: non-unit modulo active factor (gcd=%v)", ErrHermiteCoprimalityRequired, context, g)
	}
	inv, err := polynomial.PolyModInverse(a, mod)
	if err != nil {
		return nil, fmt.Errorf("%w: %s: inverse failed after gcd proof: %v", ErrHermiteCoprimalityRequired, context, err)
	}
	return inv, nil
}

// verifyHermiteDecomposition checks f = D(v)+h. Over a field with algebraic constants the difference is tested modulo their
// relations: the reduction itself reduces by them, so 1/(x*sqrt(x^2+sqrt(2)*x)) came out right and left a multiple of c1^2-2
// here (Ferratica-g9bqr).
func verifyHermiteDecomposition(original, v, h *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) error {
	if original == nil || v == nil || h == nil {
		return fmt.Errorf("%w: missing original, rational part, or remainder", ErrHermiteInvariantFailed)
	}
	dv, err := v.Deriv(D)
	if err != nil {
		return fmt.Errorf("%w: failed to differentiate rational part: %v", ErrHermiteInvariantFailed, err)
	}
	diff := dv.Add(h).Add(original.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !algebraicFunctionIsZero(diff) && !zeroModuloAlgebraicConstants(diff, field) {
		return fmt.Errorf("%w: D(v)+h-f = %v", ErrHermiteInvariantFailed, diff)
	}
	return nil
}

// zeroModuloAlgebraicConstants reports that f is zero once the relations of the field's algebraic constants are used.
func zeroModuloAlgebraicConstants(f *AlgebraicFunction, field *polynomial.DifferentialField) bool {
	return field != nil && field.HasAlgebraicConstants() && algebraicFunctionIsZeroInField(f, field)
}

func multiplicityMeasureFromSquarefreeFactors(sqFactors []*polynomial.PolyOverField) int {
	measure := 0
	for i := 2; i < len(sqFactors); i++ {
		fac := sqFactors[i]
		if fac == nil || fac.Degree() == 0 {
			continue
		}
		measure += (i - 1) * fac.Degree()
	}
	return measure
}

func highestMultiplicityFactor(sqFactors []*polynomial.PolyOverField) (int, *polynomial.PolyOverField) {
	for i := len(sqFactors) - 1; i >= 2; i-- {
		fac := sqFactors[i]
		if fac != nil && fac.Degree() > 0 {
			return i, fac
		}
	}
	return 0, nil
}

func prepareHermiteData(
	coords []*polynomial.RationalFunc,
	baseVar string,
	fields ...*polynomial.DifferentialField,
) (*polynomial.PolyOverField, []*polynomial.RationalFunc, error) {
	var field *polynomial.DifferentialField
	if len(fields) > 0 {
		field = fields[0]
	}
	normalizedCoords, err := normalizeCoordinatesOverField(coords, baseVar, field)
	if err != nil {
		return nil, nil, err
	}
	// Trager Ch.4 (printed p.266, Trager/images/Chapter 4/page_265.png) writes the integrand as
	// sum A_i(x)·w_i / D(x) with A_i, D ∈ K[x], and Hermite's multiplicity is read off D. The
	// coordinates arrive as PolyMV fractions whose cross-variable GCD is known not to cancel
	// over a parametric K (bd y1od): after one step on (c·x+2)³·sqrt(a·x²+b·x)/(a·x+b)⁴ the
	// coordinate kept (a·x+b)⁹ in its denominator over a numerator divisible by (a·x+b)⁶, the
	// measured multiplicity rose from 3 to 8 and the reduction was declared stalled. Cancel
	// each coordinate by its gcd in K[x] — univariate in the base variable over K — so D is
	// the true denominator.
	for i, c := range normalizedCoords {
		if reduced, ok := cancelCoordinateInBaseRing(c, baseVar); ok {
			normalizedCoords[i] = reduced
		}
	}

	var denoms []*polynomial.PolyOverField
	for _, c := range normalizedCoords {
		if c == nil || c.Den == nil || c.Den.IsOne() {
			continue
		}
		d, err := polyMVToPolyOverField(c.Den, baseVar)
		if err != nil {
			return nil, nil, err
		}
		if d != nil && !d.IsZero() {
			denoms = append(denoms, d)
		}
	}

	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil {
		denomPoly = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	A := make([]*polynomial.RationalFunc, len(coords))

	for i, c := range normalizedCoords {
		if c == nil || c.IsZero() {
			A[i] = polynomial.NewRationalZero()
			continue
		}
		cNumPoly, err := polyMVToPolyOverField(c.Num, baseVar)
		if err != nil {
			return nil, nil, fmt.Errorf("failed to convert coordinate numerator: %w", err)
		}
		if c.Den == nil || c.Den.IsOne() {
			scaled := cNumPoly.Mul(denomPoly)
			arf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(scaled)
			if err != nil || arf == nil {
				return nil, nil, fmt.Errorf("failed to convert scaled coordinate to rational form: %w", err)
			}
			A[i] = arf
			continue
		}

		cDenPoly, err := polyMVToPolyOverField(c.Den, baseVar)
		if err != nil {
			return nil, nil, fmt.Errorf("failed to convert coordinate denominator: %w", err)
		}
		q, rem, err := polynomial.PolyDivide(denomPoly, cDenPoly)
		if err != nil {
			return nil, nil, fmt.Errorf("failed to divide common denominator by coord denominator: %w", err)
		}
		if !rem.IsZero() {
			return nil, nil, fmt.Errorf("common denominator not divisible by coordinate denominator")
		}
		scaled := cNumPoly.Mul(q)
		arf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(scaled)
		if err != nil || arf == nil {
			return nil, nil, fmt.Errorf("failed to convert scaled coordinate to rational form: %w", err)
		}
		A[i] = arf
	}

	return denomPoly, A, nil
}

// cancelCoordinateInBaseRing returns c = num/den with every factor common to num and den
// removed, computed exactly in K[x] (x = baseVar, K = the constants, including symbolic
// parameters). ok is false when nothing cancels or c cannot be converted; c is then used
// unchanged.
//
// A common factor divides den, so it is a product of factors of den's squarefree parts V_k
// (den = ∏ V_k^k). Each V_k is peeled against num with gcd(num, V) and exact division, the
// next round using the gcd just removed (a factor of V that does not divide num never
// divides num/g either). The gcds therefore have one small operand; a single gcd(num, den)
// over Q(a,b,c,d) exceeds the pseudo-division coefficient budget at degree 15/17.
func cancelCoordinateInBaseRing(c *polynomial.RationalFunc, baseVar string) (*polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() || c.Den == nil || c.Den.IsOne() {
		return nil, false
	}
	num, err := polyMVToPolyOverField(c.Num, baseVar)
	if err != nil || num.IsZero() {
		return nil, false
	}
	den, err := polyMVToPolyOverField(c.Den, baseVar)
	if err != nil || den.Degree() <= 0 {
		return nil, false
	}
	sq, err := polynomial.Squarefree(den)
	if err != nil {
		return nil, false
	}
	changed := false
	for k := len(sq) - 1; k >= 1; k-- {
		cur := sq[k]
		for j := 0; j < k && cur != nil && cur.Degree() > 0 && num.Degree() >= 0; j++ {
			g, gerr := polynomial.PolyGCD(num, cur)
			if gerr != nil || g == nil || g.Degree() <= 0 {
				break
			}
			numQ, numRem, nerr := polynomial.PolyDivide(num, g)
			denQ, denRem, derr := polynomial.PolyDivide(den, g)
			if nerr != nil || derr != nil || !numRem.IsZero() || !denRem.IsZero() {
				break
			}
			num, den, cur = numQ, denQ, g
			changed = true
		}
	}
	if !changed {
		return nil, false
	}
	numRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(num)
	if err != nil || numRF == nil {
		return nil, false
	}
	denRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(den)
	if err != nil || denRF == nil || denRF.IsZero() {
		return nil, false
	}
	return numRF.Div(denRF), true
}

// cancelAlgebraicFunctionCoefficientsInBaseRing returns f with every K(x) coefficient of its
// representation reduced by cancelCoordinateInBaseRing. It returns f itself when nothing
// cancels.
func cancelAlgebraicFunctionCoefficientsInBaseRing(f *AlgebraicFunction) *AlgebraicFunction {
	if f == nil || f.Rep == nil || f.Extension == nil || f.Rep.IsZero() {
		return f
	}
	baseVar := f.Extension.BaseVar
	changed := false
	out := polynomial.NewPolyOverFieldZero()
	if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
		c := f.Rep.Const
		if r, ok := cancelCoordinateInBaseRing(c, baseVar); ok {
			c, changed = r, true
		}
		out = out.Add(polynomial.NewPolyOverFieldConst(c))
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c := t.Coeff
		if r, ok := cancelCoordinateInBaseRing(c, baseVar); ok {
			c, changed = r, true
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(f.Rep.Var, c, t.Exp))
	}
	if !changed {
		return f
	}
	return NewAlgebraicFunction(out, f.Extension)
}

// normalizeCoordinatesOverField puts integral-basis coordinates into reduced
// K(x)-form before denominator valuations are measured. Algebraic constants are
// coefficients in K, so polynomial factors that cancel only after applying their
// minimal-polynomial relations must not survive into Hermite or Trager pole data.
func normalizeCoordinatesOverField(
	coords []*polynomial.RationalFunc,
	baseVar string,
	field *polynomial.DifferentialField,
) ([]*polynomial.RationalFunc, error) {
	normalized := make([]*polynomial.RationalFunc, len(coords))
	for i, coord := range coords {
		normalized[i] = coord
		if field == nil || coord == nil || coord.IsZero() {
			continue
		}
		reduced, err := polynomial.CancelRationalFuncModuloField(coord, baseVar, field)
		if err != nil {
			return nil, fmt.Errorf("failed to cancel coordinate %d (%v) over the coefficient field: %w", i, coord, err)
		}
		normalized[i] = reduced
	}
	return normalized, nil
}

// HermiteReduce performs Hermite Reduction on the algebraic function f.
// It decomposes f into f = v' + h, where h has only simple poles (square-free denominator).
// Returns v (the rational part) and h (the logarithmic part).
// The DiffOperator D is used for proper derivation in mixed field towers.
func HermiteReduce(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) (*AlgebraicFunction, *AlgebraicFunction, error) {
	return HermiteReduceWithField(f, basis, D, nil)
}

// HermiteReduceWithField performs algebraic Hermite reduction over the exact
// coefficient field represented by field. Algebraic constants are reduced by
// their minimal polynomials before denominator multiplicities are measured.
func HermiteReduceWithField(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, *AlgebraicFunction, error) {
	if f == nil || f.Rep == nil {
		return nil, nil, newCurveModelError(CurveModelInvalid, "HermiteReduce requires a non-nil algebraic function")
	}
	// The parametric coordinate and cofactor arithmetic below is where PolyMVGCD's Brown
	// fallback pays off (Ferratica-47d15); grant it the full budget here only.
	defer polynomial.BrownFallbackScope()()
	if _, err := validateIntegralBasisForField(basis, f.Extension); err != nil {
		return nil, nil, err
	}
	if D == nil {
		D = &polynomial.DiffOperator{
			VarDeriv: map[string]*polynomial.RationalFunc{
				basis.Extension.BaseVar: polynomial.NewRationalOne(),
			},
		}
	}
	original := f
	// 1. Express f in the integral basis: f = (1/D) * sum(A_i * w_i)
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		return nil, nil, fmt.Errorf("failed to get coordinates: %w", err)
	}

	denomPoly, A, err := prepareHermiteData(coords, basis.Extension.BaseVar, field)
	if err != nil {
		return nil, nil, err
	}

	// 2. Square-free factorization of denomPoly
	sqFactors, err := polynomial.Squarefree(denomPoly)
	if err != nil {
		return nil, nil, fmt.Errorf("squarefree factorization of denomPoly failed: %w", err)
	}
	measure := multiplicityMeasureFromSquarefreeFactors(sqFactors)

	// 3. Reduction Loop
	v := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	denomCurr := denomPoly
	n := len(basis.Elements)
	stepCap := measure + 8
	for step := 0; measure > 0; step++ {
		if step > stepCap {
			return nil, nil, fmt.Errorf("HermiteReduce: %w (measure=%d)", polynomial.ErrReductionStepCap, measure)
		}
		i, V := highestMultiplicityFactor(sqFactors)
		if i < 2 || V == nil || V.Degree() == 0 {
			break
		}

		// U = D_curr / V^i
		vPow := i
		VPow := polynomial.PolyPow(V, vPow)
		U, err := hermiteExactQuotient(denomCurr, VPow, "D_curr/V^i")
		if err != nil {
			return nil, nil, err
		}

		// V' - use the differential operator D
		var VPrime *polynomial.PolyOverField
		if D != nil {
			var vErr error
			VPrime, vErr = D.DerivPolyOverField(V)
			if vErr != nil {
				return nil, nil, vErr
			}
		} else {
			var vErr error
			VPrime, vErr = V.Differentiate()
			if vErr != nil {
				return nil, nil, vErr
			}
		}

		// Compute Omega matrix: V * w_j' = sum Omega_kj w_k
		Omega := make([][]*polynomial.PolyOverField, n)
		for k := 0; k < n; k++ {
			Omega[k] = make([]*polynomial.PolyOverField, n)
		}

		VRat := polyOverFieldToRational(V)
		// The exact entries Omega_kj = omegaNum/omegaDen in K(x), kept for hermiteStepCoordinates.
		omegaNum := make([][]*polynomial.PolyOverField, n)
		omegaDen := make([][]*polynomial.PolyOverField, n)
		for k := 0; k < n; k++ {
			omegaNum[k] = make([]*polynomial.PolyOverField, n)
			omegaDen[k] = make([]*polynomial.PolyOverField, n)
		}

		for j := 0; j < n; j++ {
			wj := basis.Elements[j]
			dwj, err := wj.Deriv(D)
			if err != nil {
				return nil, nil, err
			}
			target := dwj.Scale(VRat)

			// Express target in basis
			colCoords, err := getCoordinates(target, basis, nil)
			if err != nil {
				return nil, nil, err
			}

			for k, c := range colCoords {
				// c is RationalFunc. We need it as PolyOverField mod V.
				// c = Num/Den.
				// val = Num * Den^-1 mod V.

				numPoly, err := polyMVToPolyOverField(c.Num, basis.Extension.BaseVar)
				if err != nil {
					return nil, nil, err
				}

				denPoly, err := polyMVToPolyOverField(c.Den, basis.Extension.BaseVar)
				if err != nil {
					return nil, nil, err
				}

				omegaNum[k][j], omegaDen[k][j] = numPoly, denPoly

				var val *polynomial.PolyOverField
				if denPoly.Degree() == 0 && denPoly.IsOne() { // Optimization
					val = numPoly
				} else {
					invDen, err := hermiteCertifiedModInverse(denPoly, V, "Omega entry denominator")
					if err != nil {
						return nil, nil, err
					}
					prod := numPoly.Mul(invDen)
					_, rem, _ := polynomial.PolyDivide(prod, V)
					val = rem
				}

				Omega[k][j] = val
			}
		}

		// Build System Matrix M = (1-i) U V' I + U Omega
		// Note: The formula derived was: A + (i-1) U V' B - U Omega B = 0
		// So A = [ -(i-1) U V' I + U Omega ] B
		// M = U [ Omega - (i-1) V' I ]
		// We solve M B = A mod V.

		// Actually, U is a unit mod V (since gcd(U, V)=1).
		// So we can divide A by U first.
		// A_scaled = A / U mod V.
		// M' = Omega - (i-1) V' I.
		// M' B = A_scaled mod V.

		invU, err := hermiteCertifiedModInverse(U, V, "Hermite U denominator")
		if err != nil {
			return nil, nil, err
		}

		AScaled := make([]*polynomial.PolyOverField, n)
		for k, Ak := range A {
			if Ak == nil || Ak.IsZero() {
				AScaled[k] = polynomial.NewPolyOverFieldZero()
				continue
			}
			AkPoly := polynomial.RationalFuncToPolyOverField(Ak, basis.Extension.BaseVar)
			prod := AkPoly.Mul(invU)
			_, rem, _ := polynomial.PolyDivide(prod, V)
			AScaled[k] = rem
		}

		SysMat := make([][]*polynomial.PolyOverField, n)
		term2Factor := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(int64(i-1), 1))).Mul(VPrime)

		for r := 0; r < n; r++ {
			SysMat[r] = make([]*polynomial.PolyOverField, n)
			for c := 0; c < n; c++ {
				val := Omega[r][c]
				if r == c {
					val = val.Sub(term2Factor)
				}
				_, rem, _ := polynomial.PolyDivide(val, V)
				SysMat[r][c] = rem
			}
		}

		// Solve SysMat * B = AScaled mod V
		BPoly, err := solveSystemModV(SysMat, AScaled, V)
		if err != nil {
			return nil, nil, fmt.Errorf("failed to solve system mod V: %w", err)
		}

		B := make([]*polynomial.RationalFunc, n)
		for k, bk := range BPoly {
			B[k] = polyOverFieldToRational(bk)
		}

		// Construct g = (1/V^{i-1}) * sum B_j w_j
		gNum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
		for j, bj := range B {
			term := basis.Elements[j].Scale(bj)
			gNum = gNum.Add(term)
		}

		vPowMinus1 := polynomial.PolyPow(V, i-1)
		vPowMinus1Rat := polyOverFieldToRational(vPowMinus1)
		g := gNum.Scale(vPowMinus1Rat.Inv())

		v = v.Add(g)

		// The coordinates of f - g' over the denominator the step guarantees, computed in K[x]
		// (hermiteStepCoordinates). Only when that declines is f - g' formed by generic
		// function-field arithmetic and read back through the trace system.
		direct, ok := []*polynomial.RationalFunc(nil), false
		if !hermiteGenericStepOnly {
			direct, ok = hermiteStepCoordinates(A, BPoly, omegaNum, omegaDen, U, V, VPrime, i, D, basis.Extension.BaseVar)
		}
		if ok {
			coords = direct
			f = NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
			for k, ck := range coords {
				if ck == nil || ck.IsZero() {
					continue
				}
				f = f.Add(basis.Elements[k].Scale(ck))
			}
		} else {
			gDeriv, err := g.Deriv(D)
			if err != nil {
				return nil, nil, fmt.Errorf("failed to differentiate g: %w", err)
			}

			f = f.Add(gDeriv.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))

			// Re-compute coordinates and D for f
			coords, err = getCoordinates(f, basis, nil)
			if err != nil {
				return nil, nil, err
			}
		}

		denomPoly, A, err = prepareHermiteData(coords, basis.Extension.BaseVar, field)
		if err != nil {
			return nil, nil, err
		}
		denomCurr = denomPoly // Update denomCurr

		sqFactors, err = polynomial.Squarefree(denomPoly)
		if err != nil {
			return nil, nil, fmt.Errorf("squarefree factorization of denomPoly failed: %w", err)
		}
		newMeasure := multiplicityMeasureFromSquarefreeFactors(sqFactors)
		if newMeasure >= measure {
			return nil, nil, fmt.Errorf(
				"%w: reduction step did not decrease multiplicity measure (before=%d, after=%d, denominator=%v, factors=%v)",
				ErrHermiteReductionStalled,
				measure,
				newMeasure,
				denomPoly,
				sqFactors,
			)
		}
		measure = newMeasure
		stepCap = measure + 8
	}

	h := f
	finalCoords, err := getCoordinates(h, basis, nil)
	if err != nil {
		return nil, nil, err
	}
	finalDen, _, err := prepareHermiteData(finalCoords, basis.Extension.BaseVar, field)
	if err != nil {
		return nil, nil, err
	}
	finalSq, err := polynomial.Squarefree(finalDen)
	if err != nil {
		return nil, nil, fmt.Errorf("squarefree factorization of final denominator failed: %w", err)
	}
	if multiplicityMeasureFromSquarefreeFactors(finalSq) != 0 {
		return nil, nil, fmt.Errorf("HermiteReduce: final remainder denominator is not squarefree")
	}
	if err := verifyHermiteDecomposition(original, v, h, D, field); err != nil {
		return nil, nil, err
	}
	if zeroModuloAlgebraicConstants(h, field) {
		h = NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	}
	// v is a sum of B/V^(i-1) pieces added as PolyMV fractions, which keep common factors
	// over a parametric K for the same reason as the coordinates above (bd y1od): the
	// rational part of ∫(c·x+d)³·sqrt(a·x²+b·x)/(a·x+b)⁵ dx came out over (a·x+b)⁷ with
	// (a·x+b)³ still in its numerator. Cancel each coefficient in K[x]; this changes the
	// representation only, v is the same element.
	return cancelAlgebraicFunctionCoefficientsInBaseRing(v), h, nil
}

// hermiteGenericStepOnly switches hermiteStepCoordinates off, so that tests can compare the two ways of
// forming f - g'. It is never set outside tests.
var hermiteGenericStepOnly bool

// hermiteStepCoordinates returns the integral-basis coordinates of f - g' after one Hermite step, as
// fractions over the denominator the step guarantees, with every operation in K[x] (x = baseVar).
//
// Trager Ch.4 (printed p.266, Trager/images/Chapter 4/page_265.png) keeps the integrand as
// sum A_k*w_k / (U*V^i) with A_k, U, V in K[x]. With g = sum B_j*w_j / V^(i-1) and
// V*D(w_j) = sum_k Omega_kj*w_k,
//
//	D(g) = sum_k [ V*D(B_k) - (i-1)*D(V)*B_k + sum_j Omega_kj*B_j ] * w_k / V^i,
//
// so with E a common denominator of the Omega_kj (coprime to V: the step has already inverted every
// Omega denominator modulo V), coordinate k of f - D(g) is P_k/(E*U*V^i), where
//
//	P_k = E*A_k - U*( E*V*D(B_k) - (i-1)*E*D(V)*B_k + sum_j (E*Omega_kj)*B_j ).
//
// The B_j solve the system that makes P_k = 0 modulo V, so V divides every P_k and the coordinate is
// (P_k/V)/(E*U*V^(i-1)). The division is exact or the function declines (ok = false); the caller then
// forms f - g' generically, as before.
//
// The generic route adds fractions of K(x)(y) and solves the trace system, which needs multivariate
// gcds over K to cancel. Over K = Q(a,b,c,d,f) those did not cancel: after the second step on
// 2*(1+u^2)^4*y/(f*(P*Q)^3), y^2 = P*Q, a coordinate of true shape (degree 2)/(degree 4) arrived as
// (degree 26)/(degree 28) with coefficients of about 187 000 characters, and cancelling it did not
// finish in ten minutes (RUBI 4.1.2 row 1/((a+b*sin(e+f*x))^(5/2)*(c+d*sin(e+f*x))^(5/2)), batch 22).
// The mathematics is unchanged, and verifyHermiteDecomposition still checks original = v' + h.
func hermiteStepCoordinates(
	A []*polynomial.RationalFunc,
	B []*polynomial.PolyOverField,
	omegaNum, omegaDen [][]*polynomial.PolyOverField,
	U, V, VPrime *polynomial.PolyOverField,
	i int,
	D *polynomial.DiffOperator,
	baseVar string,
) ([]*polynomial.RationalFunc, bool) {
	n := len(B)
	if D == nil || len(A) != n || len(omegaNum) != n || len(omegaDen) != n {
		return nil, false
	}
	var dens []*polynomial.PolyOverField
	for k := 0; k < n; k++ {
		for j := 0; j < n; j++ {
			if omegaNum[k][j] == nil || omegaDen[k][j] == nil || omegaDen[k][j].IsZero() {
				return nil, false
			}
			if omegaDen[k][j].Degree() > 0 {
				dens = append(dens, omegaDen[k][j])
			}
		}
	}
	E, err := polynomial.PolyLCMList(dens)
	if err != nil || E == nil || E.IsZero() {
		return nil, false
	}
	constant := func(r *big.Rat) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(r))
	}
	EV := E.Mul(V)
	EVp := E.Mul(VPrime).Mul(constant(big.NewRat(int64(i-1), 1)))
	newDen := E.Mul(U).Mul(polynomial.PolyPow(V, i-1))
	newDenRF := polyOverFieldToRational(newDen)
	if newDenRF == nil || newDenRF.IsZero() {
		return nil, false
	}
	out := make([]*polynomial.RationalFunc, n)
	for k := 0; k < n; k++ {
		if B[k] == nil {
			return nil, false
		}
		dB, err := D.DerivPolyOverField(B[k])
		if err != nil || dB == nil {
			return nil, false
		}
		inner := EV.Mul(dB).Sub(EVp.Mul(B[k]))
		for j := 0; j < n; j++ {
			if B[j] == nil || B[j].IsZero() || omegaNum[k][j].IsZero() {
				continue
			}
			scaled, rem, err := polynomial.PolyDivide(E, omegaDen[k][j])
			if err != nil || rem == nil || !rem.IsZero() {
				return nil, false
			}
			inner = inner.Add(scaled.Mul(omegaNum[k][j]).Mul(B[j]))
		}
		P := U.Mul(inner).Mul(constant(big.NewRat(-1, 1)))
		if A[k] != nil && !A[k].IsZero() {
			P = P.Add(E.Mul(polynomial.RationalFuncToPolyOverField(A[k], baseVar)))
		}
		if P.IsZero() {
			out[k] = polynomial.NewRationalZero()
			continue
		}
		q, rem, err := polynomial.PolyDivide(P, V)
		if err != nil || rem == nil || !rem.IsZero() {
			return nil, false
		}
		c := polyOverFieldToRational(q).Div(newDenRF)
		if reduced, ok := cancelCoordinateInBaseRing(c, baseVar); ok {
			c = reduced
		}
		out[k] = c
	}
	return out, true
}

// solveSystemModV solves M x = b over k[x]/V.
func solveSystemModV(M [][]*polynomial.PolyOverField, b []*polynomial.PolyOverField, V *polynomial.PolyOverField) ([]*polynomial.PolyOverField, error) {
	n := len(b)
	// Augment
	aug := make([][]*polynomial.PolyOverField, n)
	for i := 0; i < n; i++ {
		aug[i] = make([]*polynomial.PolyOverField, n+1)
		for j := 0; j < n; j++ {
			if M[i][j] == nil {
				aug[i][j] = polynomial.NewPolyOverFieldZero()
			} else {
				_, rem, _ := polynomial.PolyDivide(M[i][j], V)
				aug[i][j] = rem
			}
		}
		if b[i] == nil {
			aug[i][n] = polynomial.NewPolyOverFieldZero()
		} else {
			_, rem, _ := polynomial.PolyDivide(b[i], V)
			aug[i][n] = rem
		}
	}

	// Track pivot columns for back-substitution. If a pivot cannot be found for a
	// column, that variable remains free (set to 0 in the returned particular solution).
	pivotCols := make([]int, 0, n)
	row := 0
	for col := 0; col < n && row < n; col++ {
		pivot := -1
		var invPivot *polynomial.PolyOverField

		for i := row; i < n; i++ {
			inv, err := polynomial.PolyModInverse(aug[i][col], V)
			if err == nil {
				pivot = i
				invPivot = inv
				break
			}
		}

		if invPivot == nil {
			continue
		}

		// Swap
		aug[row], aug[pivot] = aug[pivot], aug[row]

		// Normalize
		for j := 0; j <= n; j++ {
			prod := aug[row][j].Mul(invPivot)
			_, rem, _ := polynomial.PolyDivide(prod, V)
			aug[row][j] = rem
		}

		// Eliminate
		for i := 0; i < n; i++ {
			if i != row {
				factor := aug[i][col]
				if factor == nil || factor.IsZero() {
					continue
				}
				for j := col; j <= n; j++ {
					term := factor.Mul(aug[row][j])
					diff := aug[i][j].Sub(term)
					_, rem, _ := polynomial.PolyDivide(diff, V)
					aug[i][j] = rem
				}
			}
		}

		pivotCols = append(pivotCols, col)
		row++
	}

	// Inconsistent row: 0 = nonzero (mod V).
	for i := row; i < n; i++ {
		allZero := true
		for j := 0; j < n; j++ {
			if aug[i][j] != nil && !aug[i][j].IsZero() {
				allZero = false
				break
			}
		}
		if allZero && aug[i][n] != nil && !aug[i][n].IsZero() {
			return nil, fmt.Errorf("%w (the augmented row 0 = nonzero survives elimination modulo V)", ErrHermiteLocalSystemInconsistent)
		}
	}

	// Back-substitute with free variables set to 0.
	x := make([]*polynomial.PolyOverField, n)
	for i := 0; i < n; i++ {
		x[i] = polynomial.NewPolyOverFieldZero()
	}
	for r := len(pivotCols) - 1; r >= 0; r-- {
		col := pivotCols[r]
		rhs := aug[r][n]
		for c := col + 1; c < n; c++ {
			if aug[r][c] == nil || aug[r][c].IsZero() {
				continue
			}
			rhs = rhs.Sub(aug[r][c].Mul(x[c]))
			_, rem, _ := polynomial.PolyDivide(rhs, V)
			rhs = rem
		}
		x[col] = rhs
	}
	for i := 0; i < n; i++ {
		if x[i] == nil {
			x[i] = polynomial.NewPolyOverFieldZero()
		}
	}
	return x, nil
}

// getCoordinates expresses f in the integral basis.
func getCoordinates(f *AlgebraicFunction, basis *IntegralBasis, tracer polynomial.Tracer) ([]*polynomial.RationalFunc, error) {
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}

	n := len(basis.Elements)

	// Compute b_j = Trace(f * w_j)
	newtonSums, err := NewtonSums(basis.Extension.MinimalPoly, 2*n)
	if err != nil {
		return nil, err
	}

	tracer.AddStep("Coordinate Computation",
		fmt.Sprintf("Express f in %d-element integral basis", n),
		fmt.Sprintf("f = %v", f))

	b := make([]*polynomial.RationalFunc, n)
	for j := 0; j < n; j++ {
		prod := f.Mul(basis.Elements[j])
		tr, err := traceWithSums(prod, newtonSums, n)
		if err != nil {
			return nil, err
		}
		b[j] = tr
	}

	// Compute M_ij = Trace(w_i * w_j)
	// We can cache this in IntegralBasis if we want, but for now recompute.
	mat, err := buildTraceMatrix(basis.Elements, newtonSums, n)
	if err != nil {
		return nil, err
	}
	// Solve M * c = b
	res, err := mat.Solve(b)
	tracer.AddStep("Trace Matrix Solution",
		"Solve M·c = b for coordinates",
		fmt.Sprintf("c = %v", res))
	return res, err
}

// Helpers

func polyOverFieldToPolyMV(p *polynomial.PolyOverField) *polynomial.PolyMV {
	// Robust implementation to handle nested variables in coefficients using exported method.
	if p == nil {
		return polynomial.NewPolyZero()
	}
	return p.ToPolyMV()
}

func polyOverFieldToRational(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	return zPolyToRationalFunc(p)
}
