package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math"
	"math/big"
)

// NormalizeBasisAtInfinityWithLocal implements Trager's algorithm (Section 2.3) to normalize
// a global integral basis at infinity, given a local integral basis at infinity.
//
// ext: The algebraic extension.
// local: A local integral basis at infinity (v_1, ..., v_n).
// global: A global integral basis (w_1, ..., w_n) to be normalized.
//
// Returns a new global integral basis that is also normal at infinity.
func NormalizeBasisAtInfinityWithLocal(
	ext *AlgebraicExtension,
	local []*AlgebraicFunction,
	global []*AlgebraicFunction,
) ([]*AlgebraicFunction, error) {
	w, r, err := normalizeGlobalBasisAtInfinity(ext, local, global)
	if err != nil {
		return nil, err
	}
	// The r_i·w_i: a LOCAL integral basis at infinity, not a global integral basis
	// (it can have poles at finite places, e.g. y/x² for y² = x⁴+1). Callers that need the
	// global basis use normalizeGlobalBasisAtInfinity.
	return scaleBasis(w, r), nil
}

// normalizeGlobalBasisAtInfinity is Trager §2.3 (printed pp.253-254,
// Trager/images/Chapter 2/page-255.png and page-256.png): it makes the GLOBAL integral basis w
// normal at infinity "without disturbing its basis properties everywhere else" and returns it
// together with the scalings r_i = x^(k_i) for which r_i·w_i is a local integral basis at
// infinity. The only change ever made to w is the unimodular replacement of one element in
// updateBasisFromKernel.
func normalizeGlobalBasisAtInfinity(
	ext *AlgebraicExtension,
	local []*AlgebraicFunction,
	global []*AlgebraicFunction,
) ([]*AlgebraicFunction, []*polynomial.RationalFunc, error) {

	baseVar := ext.BaseVar
	n := len(global)
	if len(local) != n {
		return nil, nil, fmt.Errorf("local and global bases must have the same size")
	}

	// Work with a copy of the global basis
	w := make([]*AlgebraicFunction, n)
	copy(w, global)

	// Iteration limit to prevent infinite loops (though it should converge)
	maxIter := 16 * n

	for iter := 0; iter < maxIter; iter++ {
		// 1. Compute change-of-basis matrix M where w_i = sum M_ij v_j
		M, err := changeOfBasisMatrix(ext, local, w)
		if err != nil {
			return nil, nil, fmt.Errorf("changeOfBasisMatrix failed: %w", err)
		}

		// 2. Compute representation orders k_i = min_j ord_inf(M_ij)
		k, err := representationOrders(M, baseVar)
		if err != nil {
			return nil, nil, fmt.Errorf("representationOrders failed: %w", err)
		}

		// 3. Build scaled matrix M_hat and scaling factors r_i
		// M_hat_ij = r_i * M_ij, where r_i = x^{-k_i}
		Mh, r, err := buildScaledMatrix(M, k, baseVar)
		if err != nil {
			return nil, nil, fmt.Errorf("buildScaledMatrix failed: %w", err)
		}

		// 4. Evaluate M_hat at infinity to get matrix N over constants
		N, err := evaluationMatrix(Mh, baseVar)
		if err != nil {
			return nil, nil, fmt.Errorf("evaluationMatrix failed: %w", err)
		}

		// 5. Check if N is non-singular
		det := N.Determinant() // N is *Matrix (from matrix.go but with constant entries)

		if !det.IsZero() {
			// Success: w is normal at infinity and r_i·w_i is a local integral basis there.
			return w, r, nil
		}

		// 6. Not normal: find kernel vector c such that c * N = 0
		c, err := findKernelVector(N)
		if err != nil {
			return nil, nil, fmt.Errorf("findKernelVector failed: %w", err)
		}

		// 7. Update basis using kernel vector c
		w = updateBasisFromKernel(w, k, c, baseVar)
	}

	return nil, nil, fmt.Errorf("NormalizeBasisAtInfinityWithLocal: did not converge after %d iterations", maxIter)
}

// CoeffMatrix represents a matrix with entries in K(x).
type CoeffMatrix [][]*polynomial.RationalFunc

func changeOfBasisMatrix(
	ext *AlgebraicExtension,
	local []*AlgebraicFunction,
	global []*AlgebraicFunction,
) (CoeffMatrix, error) {

	// Wrap local into an IntegralBasis to re-use getCoordinates.
	ibLocal := &IntegralBasis{
		Elements:  local,
		Extension: ext,
		Degree:    len(local),
	}

	M := make(CoeffMatrix, len(global))
	for i, w := range global {
		// Express w in terms of local basis
		coords, err := getCoordinates(w, ibLocal, nil)
		if err != nil {
			return nil, fmt.Errorf("expressing w_%d in local basis failed: %w", i, err)
		}

		row := make([]*polynomial.RationalFunc, len(local))
		for j, c := range coords {
			if c.Den.IsZero() {
				return nil, fmt.Errorf("coordinate denominator is zero")
			}
			row[j] = polynomial.NewRationalFunc(c.Num, c.Den)
		}
		M[i] = row
	}
	return M, nil
}

func representationOrders(M CoeffMatrix, baseVar string) ([]int, error) {
	n := len(M)
	k := make([]int, n)
	for i := 0; i < n; i++ {
		minOrd := math.MaxInt
		for _, aij := range M[i] {
			if aij == nil || aij.IsZero() {
				continue
			}

			numPOF, err := polyMVToPolyOverField(aij.Num, baseVar)
			if err != nil {
				return nil, err
			}
			denPOF, err := polyMVToPolyOverField(aij.Den, baseVar)
			if err != nil {
				return nil, err
			}

			v := polynomial.RationalFuncValuationAtInfinity(numPOF, denPOF)
			if v < minOrd {
				minOrd = v
			}
		}
		if minOrd == math.MaxInt {
			return nil, fmt.Errorf("row %d of change-of-basis matrix is zero", i)
		}
		k[i] = minOrd
	}
	return k, nil
}

func buildScaledMatrix(
	M CoeffMatrix,
	k []int,
	baseVar string,
) (CoeffMatrix, []*polynomial.RationalFunc, error) {

	n := len(M)
	r := make([]*polynomial.RationalFunc, n)
	Mh := make(CoeffMatrix, n)

	for i := 0; i < n; i++ {
		exp := k[i]
		r[i] = baseVarPowerRational(baseVar, exp)

		row := make([]*polynomial.RationalFunc, len(M[i]))
		for j := 0; j < len(M[i]); j++ {
			if M[i][j] == nil || M[i][j].IsZero() {
				row[j] = polynomial.NewRationalZero()
				continue
			}
			row[j] = r[i].Mul(M[i][j])
		}
		Mh[i] = row
	}
	return Mh, r, nil
}

func scaleBasis(global []*AlgebraicFunction, r []*polynomial.RationalFunc) []*AlgebraicFunction {
	n := len(global)
	scaled := make([]*AlgebraicFunction, n)
	for i := 0; i < n; i++ {
		scaled[i] = global[i].Scale(r[i])
	}
	return scaled
}

func evalAtInfinity(f *polynomial.RationalFunc, baseVar string) (*polynomial.RationalFunc, error) {
	if f == nil || f.IsZero() {
		return polynomial.NewRationalZero(), nil
	}

	numPOF, err := polyMVToPolyOverField(f.Num, baseVar)
	if err != nil {
		return nil, err
	}
	denPOF, err := polyMVToPolyOverField(f.Den, baseVar)
	if err != nil {
		return nil, err
	}

	v := polynomial.RationalFuncValuationAtInfinity(numPOF, denPOF)

	if v > 0 {
		return polynomial.NewRationalZero(), nil
	}
	if v < 0 {
		return nil, fmt.Errorf("evalAtInfinity called on function with negative ord_inf: %d", v)
	}

	ln := getConstantRat(numPOF.LeadingCoeff())
	ld := getConstantRat(denPOF.LeadingCoeff())
	// Leading coefficients that are not nonzero rational constants (e.g. tower-variable
	// coefficients from a trig-radical curve, Ferratica-wdwa: the Timofeev case
	// (-cos(2x)+2tan²x)/(cos²x·(tan(x)tan(2x))^(3/2)) panicked the whole audit binary
	// here with a big.Rat division by zero) must be a typed decline, not a crash — the
	// callers propagate the error and the integrator falls back honestly.
	if ln == nil || ld == nil || ld.Sign() == 0 {
		return nil, fmt.Errorf("evalAtInfinity: leading coefficient at infinity is not a nonzero rational constant")
	}

	val := new(big.Rat).Quo(ln, ld)
	return polynomial.NewRationalConst(val), nil
}

func evaluationMatrix(Mh CoeffMatrix, baseVar string) (*Matrix, error) {
	n := len(Mh)
	m := len(Mh[0])
	N := NewMatrix(n, m)

	for i := 0; i < n; i++ {
		for j := 0; j < m; j++ {
			val, err := evalAtInfinity(Mh[i][j], baseVar)
			if err != nil {
				return nil, fmt.Errorf("evalAtInfinity M_hat[%d][%d] failed: %w", i, j, err)
			}
			N.Set(i, j, val)
		}
	}
	return N, nil
}

func findKernelVector(N *Matrix) ([]*big.Rat, error) {
	rows := N.Rows
	cols := N.Cols

	NT := NewMatrix(cols, rows)
	for i := 0; i < rows; i++ {
		for j := 0; j < cols; j++ {
			NT.Set(j, i, N.Get(i, j))
		}
	}

	NT.Triangulate()

	pivotCols := make([]bool, rows)

	for r := 0; r < NT.Rows; r++ {
		for c := 0; c < NT.Cols; c++ {
			val := NT.Get(r, c)
			if !val.IsZero() {
				pivotCols[c] = true
				break
			}
		}
	}

	freeCol := -1
	for c := 0; c < rows; c++ {
		if !pivotCols[c] {
			freeCol = c
			break
		}
	}

	if freeCol == -1 {
		return nil, fmt.Errorf("matrix is non-singular, no kernel vector found")
	}

	sol := make([]*big.Rat, rows)
	for i := range sol {
		sol[i] = big.NewRat(0, 1)
	}
	sol[freeCol] = big.NewRat(1, 1)

	// Re-find pivots to map col -> row
	pivots := make(map[int]int)
	for r := 0; r < NT.Rows; r++ {
		for c := 0; c < NT.Cols; c++ {
			if !NT.Get(r, c).IsZero() {
				pivots[c] = r
				break
			}
		}
	}

	for c := rows - 1; c >= 0; c-- {
		if pivotCols[c] {
			r := pivots[c]
			sum := new(big.Rat).SetInt64(0)
			for k := c + 1; k < rows; k++ {
				valRat := getConstantRat(NT.Get(r, k))
				term := new(big.Rat).Mul(valRat, sol[k])
				sum.Add(sum, term)
			}
			sol[c] = sum.Neg(sum)
		}
	}

	return sol, nil
}

func getConstantRat(r *polynomial.RationalFunc) *big.Rat {
	if r.IsZero() {
		return big.NewRat(0, 1)
	}
	if r.Num.Const != nil {
		num := r.Num.Const
		den := big.NewRat(1, 1)
		if r.Den.Const != nil {
			den = r.Den.Const
		}
		return new(big.Rat).Quo(num, den)
	}
	return big.NewRat(0, 1)
}

func updateBasisFromKernel(
	w []*AlgebraicFunction,
	k []int,
	c []*big.Rat,
	baseVar string,
) []*AlgebraicFunction {

	n := len(w)
	i0 := -1
	bestK := math.MaxInt

	for i := 0; i < n; i++ {
		if c[i].Sign() == 0 {
			continue
		}
		if i0 == -1 || k[i] < bestK {
			i0 = i
			bestK = k[i]
		}
	}

	if i0 == -1 {
		return w
	}

	var wNew *AlgebraicFunction

	for i := 0; i < n; i++ {
		if c[i].Sign() == 0 {
			continue
		}
		// r_i = x^(k_i) (buildScaledMatrix), so sum c_i·r_i·w_i vanishes to higher order at
		// infinity and dividing by r_i0 gives w_i0 + sum_{i != i0} (c_i/c_i0)·x^(k_i - k_i0)·w_i
		// up to the unit c_i0. i0 has the least k, so every exponent is >= 0 and the
		// replacement is unimodular over K[x]. The exponent was k_i0 - k_i, the printed
		// formula's sign under the opposite convention r_i = x^(-k_i): it DIVIDED by powers of x
		// and put finite poles into the "integral" basis.
		exp := k[i] - bestK
		factor := baseVarPowerRational(baseVar, exp)

		cRat := polynomial.NewRationalConst(c[i])
		scalar := factor.Mul(cRat)

		term := w[i].Scale(scalar)

		if wNew == nil {
			wNew = term
		} else {
			wNew = wNew.Add(term)
		}
	}

	newBasis := make([]*AlgebraicFunction, n)
	copy(newBasis, w)
	newBasis[i0] = wNew

	return newBasis
}

// ComputeIntegralBasisNormalAtInfinity computes an integral basis for the extension
// that is normal at infinity, using Trager's algorithm.
func ComputeIntegralBasisNormalAtInfinity(ext *AlgebraicExtension) (*IntegralBasis, error) {
	// 1. Global integral basis via Ford/Zassenhaus (standard algorithm).
	globalBasis, err := ComputeIntegralBasis(ext)
	if err != nil {
		return nil, err
	}

	// 2. Local basis at infinity via reciprocal trick.
	localInf, err := localIntegralBasisAtInfinity(ext)
	if err != nil {
		return nil, err
	}

	// 3. Normalize global basis at infinity using §2.3. The result is still a GLOBAL
	// integral basis (IntegrateOnFunctionAlgebra runs Hermite reduction on it); the local
	// scalings r_i only certify normality and are not applied. Returning r_i·w_i, as this
	// used to, handed y/x² (a pole at x = 0) to Hermite for y² = x⁴+1.
	normalElems, _, err := normalizeGlobalBasisAtInfinity(ext, localInf, globalBasis.Elements)
	if err != nil {
		return nil, err
	}

	// 4. Attach metadata
	normalized, orders, adjustments, err := quickInfinityOrders(ext, normalElems)
	if err != nil {
		return nil, err
	}

	return &IntegralBasis{
		Elements:            normalized,
		Extension:           ext,
		Degree:              len(normalized),
		Discriminant:        globalBasis.Discriminant,
		InfinityOrders:      orders,
		InfinityAdjustments: adjustments,
	}, nil
}

func localIntegralBasisAtInfinity(ext *AlgebraicExtension) ([]*AlgebraicFunction, error) {
	recExt, err := reciprocalExtension(ext)
	if err != nil {
		return nil, err
	}

	recBasis, err := computeIntegralBasisLocalAtZero(recExt)
	if err != nil {
		return nil, err
	}

	// Map back z = 1/x
	localInf := make([]*AlgebraicFunction, len(recBasis.Elements))
	for i, v := range recBasis.Elements {
		localInf[i], err = substituteFunctionReciprocal(v, recExt.BaseVar, ext.BaseVar, ext)
		if err != nil {
			return nil, err
		}
	}
	return localInf, nil
}

func computeIntegralBasisLocalAtZero(ext *AlgebraicExtension) (*IntegralBasis, error) {
	n := ext.MinimalPoly.Degree()
	// First approximation [1, ŷ, ..., ŷ^(n-1)] with ŷ = d·Y integral over K[z] (Trager Ch.2,
	// printed p.246). Scaling Y by the leading coefficient alone, as this used to, is not
	// enough when the reciprocal model has rational coefficients: the start was not integral,
	// the iteration can only enlarge a module, and its rational discriminant sent the loop
	// below into unbounded work.
	// integralGeneratorScale reads the MONIC minimal polynomial, so d already accounts for a
	// non-unit leading coefficient.
	d, err := integralGeneratorScale(ext)
	if err != nil {
		return nil, err
	}

	elements := make([]*AlgebraicFunction, n)
	dPow := polynomial.NewRationalOne()
	for i := 0; i < n; i++ {
		term := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, dPow, i)
		elements[i] = NewAlgebraicFunction(term, ext)
		dPow = dPow.Mul(d)
	}

	// Trager's radical/idealizer loop specialized to R = the local ring at x = 0 (printed p.254:
	// "In the local ring at 0 any polynomial not divisible by z is a unit"); see
	// integral_basis_idealizer.go and computeIntegralBasis.
	currentBasis, disc, err := computeIntegralClosureTrager(ext, elements, true)
	if err != nil {
		return nil, err
	}

	return &IntegralBasis{
		Elements:     currentBasis,
		Extension:    ext,
		Degree:       len(currentBasis),
		Discriminant: disc,
	}, nil
}

func localDiscriminantAtZero(disc *polynomial.PolyOverField, baseVar string) *polynomial.PolyOverField {
	// Only the order of disc at baseVar = 0 matters: the lowest power of baseVar with a non-zero coefficient.
	// When disc is a polynomial in baseVar itself its coefficients may be rational in the parameters
	// (1/(16*kap^2) for e^(atanh(a*x)/2)*x/(c-a^2*c*x^2)^(9/8), RUBI 7.3.4, batch 25), which ToPolyMV refuses
	// with a panic; a non-zero coefficient's denominator does not change that order, so it is read directly.
	if disc != nil && disc.Var == baseVar {
		m := -1
		if disc.Const != nil && !disc.Const.IsZero() {
			m = 0
		}
		for t := disc.Head; t != nil && m != 0; t = t.Next {
			if t.Coeff != nil && !t.Coeff.IsZero() && (m < 0 || t.Exp < m) {
				m = t.Exp
			}
		}
		if m < 0 {
			return disc // the zero polynomial, as below
		}
		if m == 0 {
			return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		}
		return polynomial.NewPolyOverFieldMonomial(baseVar, polynomial.NewRationalOne(), m)
	}
	mv := polyOverFieldToPolyMV(disc)
	if mv.IsZero() {
		return disc
	}

	m := minExponentOfVar(mv, baseVar)

	if m <= 0 {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	res := polynomial.NewPolyOverFieldMonomial(baseVar, polynomial.NewRationalOne(), m)
	return res
}

func minExponentOfVar(p *polynomial.PolyMV, varName string) int {
	if p.Var == varName {
		minExp := math.MaxInt
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp < minExp {
				minExp = t.Exp
			}
		}
		if p.Const != nil && p.Const.Sign() != 0 {
			return 0
		}
		if minExp == math.MaxInt {
			return 0
		}
		return minExp
	}
	return 0
}

func quickInfinityOrders(ext *AlgebraicExtension, basis []*AlgebraicFunction) ([]*AlgebraicFunction, []*big.Rat, []int, error) {
	deg := ext.MinimalPoly.Degree()
	orders := make([]*big.Rat, len(basis))
	adjustments := make([]int, len(basis))
	normalized := make([]*AlgebraicFunction, len(basis))

	for i, elem := range basis {
		val, err := valuationAtInfinityFromNorm(elem)
		if err != nil {
			return nil, nil, nil, err
		}

		order := big.NewRat(int64(val), int64(deg))
		orders[i] = order
		normalized[i] = elem
		adjustments[i] = 0
	}
	return normalized, orders, adjustments, nil
}
