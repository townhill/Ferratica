package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Phase 5I: native log-term emission for higher-dimensional common residue fields.
//
// For K with d = [K:ℚ] > 1 the certified primitive is Σ_j (b_j/(n_j·s_j))·log(g_j) with b_j ∈ K
// and g_j ∈ K(E) (Trager Ch.6: div(g_j) = n_j·C_j). The result format carries this exactly as
// Trager-style RootSum terms Σ_{P(z)=0} z·log(v(x,y,z)). For each Miller factor f (exponent e) of
// g_j we emit one term with
//
//	coefficient-value set { σ(α) : σ ∈ Emb(K/ℚ) },  α = e·w_j/d,  w_j = b_j/(n_j·s_j),
//	P = the minimal polynomial of α over ℚ (degree d — requires α to be a primitive element),
//	v = the factor line/vertical with every K-coordinate rewritten as a ℚ-polynomial in z by
//	    exact linear algebra against the power basis 1, α, …, α^{d-1}.
//
// Because the coordinates of v are ℚ-polynomials in z, substituting the root σ(α) yields exactly
// the σ-conjugate factor, so the term sums σ(α)·log(σ(factor)) over all embeddings. Summed over a
// generator's factors this is the trace average (1/d)·Σ_σ σ(w_j·log g_j); summed over j the
// derivative is (1/d)·Σ_σ σ(h) = h, since the certified total h is ℚ-rational on the curve.
// Soundness does not rest on this derivation: the exact dlog verification gate (Phase 5D,
// verifyNativeElementaryGeneratorLogTerms) must still prove Σ dlog(terms) = h before
// IntegrateLogPart returns the terms; any construction gap becomes a typed decline.
//
// Scope: α must be a primitive element of K (generic for a genuinely d-dimensional residue; a
// non-primitive α makes the z-parameterization unable to separate embeddings) — otherwise this
// path declines and the constructed-but-unemitted evidence of Phase 5E/5F is preserved.

// kPowers returns [α^0, α^1, …, α^n] as coordinate vectors in sf.
func kPowers(sf *polynomial.SplitField, alpha []*big.Rat, n int) ([][]*big.Rat, bool) {
	powers := make([][]*big.Rat, 0, n+1)
	powers = append(powers, sf.One())
	cur := sf.One()
	for i := 1; i <= n; i++ {
		next, ok := sf.Mul(cur, alpha)
		if !ok {
			return nil, false
		}
		powers = append(powers, next)
		cur = next
	}
	return powers, true
}

// kPowerBasisSolver solves in the power basis of α: given the powers α^0..α^{d-1} it returns a
// function expressing any u ∈ K as u = Σ_i c_i·α^i with c ∈ ℚ^d, and reports ok=false when α is
// NOT primitive (the d×d power matrix is rank-deficient, so coordinates are not unique).
func kPowerBasisSolver(sf *polynomial.SplitField, powers [][]*big.Rat) (func(u []*big.Rat) ([]*big.Rat, bool), bool) {
	d := sf.Dim
	if len(powers) < d {
		return nil, false
	}
	// A[row][col] = coordinate `row` of α^col; full rank ⟺ α primitive.
	A := make([][]*big.Rat, d)
	for r := 0; r < d; r++ {
		A[r] = make([]*big.Rat, d)
		for c := 0; c < d; c++ {
			if r < len(powers[c]) && powers[c][r] != nil {
				A[r][c] = new(big.Rat).Set(powers[c][r])
			} else {
				A[r][c] = new(big.Rat)
			}
		}
	}
	if !ratMatrixFullRank(A) {
		return nil, false
	}
	return func(u []*big.Rat) ([]*big.Rat, bool) {
		return solveRationalLinearSystem(A, u)
	}, true
}

// ratMatrixFullRank reports whether the square rational matrix A has full rank (exact Gaussian
// elimination).
func ratMatrixFullRank(A [][]*big.Rat) bool {
	n := len(A)
	M := make([][]*big.Rat, n)
	for i := range A {
		M[i] = make([]*big.Rat, n)
		for j := range A[i] {
			M[i][j] = new(big.Rat).Set(A[i][j])
		}
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for r := col; r < n; r++ {
			if M[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot == -1 {
			return false
		}
		M[col], M[pivot] = M[pivot], M[col]
		inv := new(big.Rat).Inv(M[col][col])
		for r := col + 1; r < n; r++ {
			if M[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Mul(M[r][col], inv)
			for c := col; c < n; c++ {
				M[r][c] = new(big.Rat).Sub(M[r][c], new(big.Rat).Mul(f, M[col][c]))
			}
		}
	}
	return true
}

// ratCoeffsToPolyMV builds Σ_i coeffs[i]·zVar^i as a PolyMV.
func ratCoeffsToPolyMV(coeffs []*big.Rat, zVar string) *polynomial.PolyMV {
	out := polynomial.NewPolyConst(big.NewRat(0, 1))
	zPow := polynomial.NewPolyConst(big.NewRat(1, 1))
	z := polynomial.NewPolyVar(zVar)
	for i, c := range coeffs {
		if c != nil && c.Sign() != 0 {
			out = out.Add(polynomial.NewPolyConst(c).Mul(zPow))
		}
		if i < len(coeffs)-1 {
			zPow = zPow.Mul(z)
		}
	}
	return out
}

// emissionRootVar picks the RootSum variable, avoiding the extension's variables.
func emissionRootVar(ext *AlgebraicExtension) string {
	for _, cand := range []string{"z", "zk", "zres"} {
		if cand != ext.BaseVar && cand != ext.ExtVar {
			return cand
		}
	}
	return "zroot"
}

// ecFactorToModelArgument pulls one Miller factor on E back to the original
// y^3=M(x) function field. toPoly converts a K-coordinate vector into its exact
// polynomial representative in the RootSum parameter (or a rational constant for K=Q).
//
// Denominators introduced by the squared/cubic birational maps are retained as
// RationalFunc coefficients. Dropping them would alter dlog(factor), so preserving the
// quotient is part of the exact Trager principal-generator certificate.
func ecFactorToModelArgument(
	factor ecFactorK,
	model *genus1WeierstrassModel,
	ext *AlgebraicExtension,
	toPoly func([]*big.Rat) (*polynomial.PolyMV, bool),
) (*polynomial.PolyOverField, bool) {
	if model == nil || ext == nil || toPoly == nil {
		return nil, false
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar(ext.BaseVar)
	yOne := polynomial.NewRationalOne()

	var x0Poly, lamPoly, cPoly *polynomial.PolyMV
	var ok bool
	if factor.Vertical {
		x0Poly, ok = toPoly(factor.X0)
		if !ok {
			return nil, false
		}
	} else {
		lamPoly, ok = toPoly(factor.Lam)
		if !ok {
			return nil, false
		}
		cPoly, ok = toPoly(factor.C)
		if !ok {
			return nil, false
		}
	}

	switch model.kind {
	case g1ModelDirect:
		if factor.Vertical {
			return polynomial.NewPolyOverFieldMonomial(ext.ExtVar, yOne, 1).
				Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x0Poly.Neg(), one))), true
		}
		constPart := x.Add(polynomial.NewPolyConst(model.shift)).Sub(cPoly)
		arg := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(constPart, one))
		if !lamPoly.IsZero() {
			arg = arg.Add(polynomial.NewPolyOverFieldMonomial(
				ext.ExtVar,
				polynomial.NewRationalFunc(lamPoly.Neg(), one),
				1,
			))
		}
		return arg, true

	case g1ModelSquared:
		M, okM := extensionRadicand(ext)
		if !okM || M == nil || M.IsZero() {
			return nil, false
		}
		q := x.Mul(x).
			Add(x.Mul(polynomial.NewPolyConst(model.qb))).
			Add(polynomial.NewPolyConst(model.qc))
		if factor.Vertical {
			return polynomial.NewPolyOverFieldMonomial(
				ext.ExtVar,
				polynomial.NewRationalFunc(q, M),
				2,
			).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x0Poly.Neg(), one))), true
		}
		constPart := x.Add(polynomial.NewPolyConst(model.shift)).Sub(cPoly)
		arg := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(constPart, one))
		if !lamPoly.IsZero() {
			arg = arg.Add(polynomial.NewPolyOverFieldMonomial(
				ext.ExtVar,
				polynomial.NewRationalFunc(lamPoly.Neg().Mul(q), M),
				2,
			))
		}
		return arg, true

	case g1ModelCubic:
		xp := x.Sub(polynomial.NewPolyConst(model.cr))
		fourC := new(big.Rat).Mul(big.NewRat(4, 1), model.cC)
		yScale := model.yScale
		if yScale == nil || yScale.Sign() == 0 {
			yScale = big.NewRat(1, 1)
		}
		yCoeff := new(big.Rat).Quo(fourC, yScale)
		if factor.Vertical {
			return polynomial.NewPolyOverFieldMonomial(
				ext.ExtVar,
				polynomial.NewRationalFunc(polynomial.NewPolyConst(yCoeff), xp),
				1,
			).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x0Poly.Neg(), one))), true
		}
		inner := polynomial.NewPolyConst(new(big.Rat).Mul(big.NewRat(2, 1), model.cC)).
			Add(xp.Mul(polynomial.NewPolyConst(model.cB)))
		constRF := polynomial.NewRationalFunc(
			inner.Mul(polynomial.NewPolyConst(fourC)),
			xp,
		).Sub(polynomial.NewRationalFunc(cPoly, one))
		arg := polynomial.NewPolyOverFieldConst(constRF)
		if !lamPoly.IsZero() {
			arg = arg.Add(polynomial.NewPolyOverFieldMonomial(
				ext.ExtVar,
				polynomial.NewRationalFunc(
					lamPoly.Mul(polynomial.NewPolyConst(new(big.Rat).Neg(yCoeff))),
					xp,
				),
				1,
			))
		}
		return arg, true

	case g1ModelCubicOverK:
		// The cubic map with r, B, C in a number field (cubicModelOverK): X = kappa·y/x',
		// Y = (eta0 + eta1·x')/x', x' = x − r. Every model constant is an element of the residue
		// field, so it is carried into the RootSum parameter by the same toPoly as the factor's own
		// coordinates: x' then depends on z, and so do the denominators below.
		cm := model.cubicK
		if cm == nil {
			return nil, false
		}
		rP, ok1 := toPoly(cm.r)
		kP, ok2 := toPoly(cm.kappa)
		e0P, ok3 := toPoly(cm.eta0)
		e1P, ok4 := toPoly(cm.eta1)
		if !ok1 || !ok2 || !ok3 || !ok4 {
			return nil, false
		}
		xp := x.Sub(rP)
		if factor.Vertical {
			return polynomial.NewPolyOverFieldMonomial(
				ext.ExtVar,
				polynomial.NewRationalFunc(kP, xp),
				1,
			).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x0Poly.Neg(), one))), true
		}
		constRF := polynomial.NewRationalFunc(e0P.Add(e1P.Mul(xp)), xp).
			Sub(polynomial.NewRationalFunc(cPoly, one))
		arg := polynomial.NewPolyOverFieldConst(constRF)
		if !lamPoly.IsZero() {
			arg = arg.Add(polynomial.NewPolyOverFieldMonomial(
				ext.ExtVar,
				polynomial.NewRationalFunc(lamPoly.Mul(kP).Neg(), xp),
				1,
			))
		}
		return arg, true

	case g1ModelSqrtCubic:
		// y^2 = monic cubic is ALREADY a Weierstrass curve, so the birational map is just the
		// depressing shift: X = x + shift, Y = y (weierstrassSqrtCubicModel).
		//
		// The three models above all describe a CUBIC radical y^3 = M and use the SWAPPED map
		// X = y, Y = x + shift. Reusing any of them here would pull a Miller factor back through
		// the wrong coordinates; this case exists because there is no substitution that repairs
		// that. Concretely, on y^2 = x^3 + 1 (shift = 0) a vertical factor is a function of x
		// alone and a line factor is linear in y — the opposite of the direct model.
		// A non-monic radicand is normalised by X = s*x, Y = s*y (coordScale) before the
		// depressing shift; s = 1 for a monic radicand, leaving both branches unchanged.
		s := model.modelCoordScale()
		xShifted := x.Mul(polynomial.NewPolyConst(s)).Add(polynomial.NewPolyConst(model.shift))
		if factor.Vertical {
			// X - X0  ->  (s*x + shift) - X0.
			constPart := xShifted.Sub(x0Poly)
			return polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(constPart, one)), true
		}
		// Y - (lam*X + c)  ->  s*y - (lam*(s*x + shift) + c).
		lin := lamPoly.Mul(xShifted).Add(cPoly)
		return polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
			polynomial.NewRationalFunc(yOne.Num.Mul(polynomial.NewPolyConst(s)), yOne.Den), 1).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(lin.Neg(), one))), true
	}
	return nil, false
}

// compactECFactorsK combines identical normalized Miller factors and cancels
// opposite exponents before any function-field arithmetic. MillerGeneratorOverK
// normalizes every line as Y-lambda*X-c and every vertical as X-x0, so equal
// coordinate vectors represent exactly the same function, not merely associates.
func ecFactorKVectorKey(v []*big.Rat) string {
	key := ""
	for _, c := range v {
		if c == nil {
			key += "0;"
			continue
		}
		key += c.RatString() + ";"
	}
	return key
}

func ecFactorKKey(f ecFactorK) string {
	if f.Vertical {
		return "V|" + ecFactorKVectorKey(f.X0)
	}
	return "L|" + ecFactorKVectorKey(f.Lam) + "|" + ecFactorKVectorKey(f.C)
}

func compactECFactorsK(factors []ecFactorK) []ecFactorK {
	type entry struct {
		factor ecFactorK
		exp    int
	}

	byKey := make(map[string]*entry, len(factors))
	var keys []string
	for _, factor := range factors {
		if factor.Exp == 0 {
			continue
		}
		key := ecFactorKKey(factor)
		if current, ok := byKey[key]; ok {
			current.exp += factor.Exp
			continue
		}
		byKey[key] = &entry{factor: factor, exp: factor.Exp}
		keys = append(keys, key)
	}
	out := make([]ecFactorK, 0, len(keys))
	for _, key := range keys {
		current := byKey[key]
		if current.exp == 0 {
			continue
		}
		current.factor.Exp = current.exp
		out = append(out, current.factor)
	}
	return out
}

// kVecAddScaled adds scale*src into dst, componentwise over ℚ.
func kVecAddScaled(dst, src []*big.Rat, scale *big.Rat) {
	for i := range dst {
		if i >= len(src) || src[i] == nil || src[i].Sign() == 0 {
			continue
		}
		dst[i].Add(dst[i], new(big.Rat).Mul(src[i], scale))
	}
}

// kGeneratorVectors returns the tower generators a_1,…,a_n of K as coordinate vectors, by
// locating the basis monomial that is exactly a_i^1. These generate K over ℚ by construction,
// so some ℚ-linear combination of them is a primitive element (Primitive Element Theorem).
func kGeneratorVectors(sf *polynomial.SplitField) [][]*big.Rat {
	n := len(sf.Vars)
	out := make([][]*big.Rat, 0, n)
	for i := 0; i < n; i++ {
		for m, mono := range sf.Monos {
			if m >= sf.Dim || len(mono) != n || mono[i] != 1 {
				continue
			}
			pure := true
			for j := 0; j < n; j++ {
				if j != i && mono[j] != 0 {
					pure = false
					break
				}
			}
			if !pure {
				continue
			}
			v := make([]*big.Rat, sf.Dim)
			for k := range v {
				v[k] = new(big.Rat)
			}
			v[m] = new(big.Rat).SetInt64(1)
			out = append(out, v)
			break
		}
	}
	return out
}

// kPrimitiveElement searches for a primitive element θ of K and returns it with its power basis
// α^0..α^d and the solver expressing any u ∈ K as u = Σ_i c_i·θ^i.
//
// WHY THIS EXISTS (Trager, Ch. 6 p.281). The log term is "associated with each element of a
// Q-basis for the residues" and is a function in K'(x,y); Trager imposes no condition that a
// residue be a primitive element of K. Our RootSum encoding, however, used the residue itself as
// the sum parameter, which forces primitivity and made every residue generating a proper
// subfield unrepresentable. Choosing the parameter to be a primitive θ — which exists by the
// Primitive Element Theorem, K being a finite separable extension of ℚ — removes that
// restriction while keeping the sum over exactly the [K:ℚ] embeddings, since deg(minpoly θ) = d.
//
// The search tries each generator alone and then small integer combinations. Non-primitive
// combinations lie in the finitely many proper subfields of K, so a small box suffices in
// practice; the routine declines rather than looping if the box is exhausted.
func kPrimitiveElement(sf *polynomial.SplitField) ([]*big.Rat, [][]*big.Rat, func([]*big.Rat) ([]*big.Rat, bool), bool) {
	d := sf.Dim
	if d < 1 {
		return nil, nil, nil, false
	}
	attempt := func(theta []*big.Rat) ([][]*big.Rat, func([]*big.Rat) ([]*big.Rat, bool), bool) {
		if theta == nil || sf.IsZeroVec(theta) {
			return nil, nil, false
		}
		powers, ok := kPowers(sf, theta, d)
		if !ok {
			return nil, nil, false
		}
		express, ok := kPowerBasisSolver(sf, powers)
		if !ok {
			return nil, nil, false
		}
		return powers, express, true
	}

	gens := kGeneratorVectors(sf)
	for _, g := range gens {
		if powers, express, ok := attempt(g); ok {
			return g, powers, express, true
		}
	}
	if len(gens) == 0 {
		return nil, nil, nil, false
	}

	// Odometer over coefficient tuples in [0,bound]^n, skipping the all-zero tuple.
	const bound = 6
	coeffs := make([]int, len(gens))
	for {
		k := len(coeffs) - 1
		for k >= 0 {
			coeffs[k]++
			if coeffs[k] <= bound {
				break
			}
			coeffs[k] = 0
			k--
		}
		if k < 0 {
			return nil, nil, nil, false
		}
		theta := make([]*big.Rat, d)
		for i := range theta {
			theta[i] = new(big.Rat)
		}
		for i, c := range coeffs {
			if c == 0 {
				continue
			}
			kVecAddScaled(theta, gens[i], new(big.Rat).SetInt64(int64(c)))
		}
		if powers, express, ok := attempt(theta); ok {
			return theta, powers, express, true
		}
	}
}

// kMinimalPolyFromPowers builds the degree-d monic polynomial satisfied by the element whose
// power basis produced express: z^d - Σ_i c_i z^i where θ^d = Σ_i c_i·θ^i.
func kMinimalPolyFromPowers(
	express func([]*big.Rat) ([]*big.Rat, bool),
	powers [][]*big.Rat,
	d int,
	zVar string,
	oneRF *polynomial.RationalFunc,
) (*polynomial.PolyOverField, []*big.Rat, bool) {
	if d >= len(powers) {
		return nil, nil, false
	}
	aCoeffs, ok := express(powers[d])
	if !ok {
		return nil, nil, false
	}
	P := polynomial.NewPolyOverFieldMonomial(zVar, oneRF, d)
	for i, ai := range aCoeffs {
		if ai == nil || ai.Sign() == 0 {
			continue
		}
		P = P.Sub(polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalConst(ai), i))
	}
	return P, aCoeffs, true
}

// polyOverFieldDegreeOrMinus1 reports p's degree, or -1 for nil (diagnostics only).
func polyOverFieldDegreeOrMinus1(p *polynomial.PolyOverField) int {
	if p == nil {
		return -1
	}
	return p.Degree()
}

// ratCoeffsToPolyOverField builds Σ_i c_i·zVar^i.
func ratCoeffsToPolyOverField(c []*big.Rat, zVar string) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for i, ci := range c {
		if ci == nil || ci.Sign() == 0 {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalConst(ci), i))
	}
	return out
}

// kTrace returns Tr_{K/ℚ}(α) = Σ_σ σ(α), computed exactly as the trace of the ℚ-linear
// multiplication map x ↦ α·x on the coordinate basis. For a finite separable extension this
// equals the sum of α's conjugates, which is what a RootSum with a z-free argument collapses to.
//
// The bare-z path reads the same quantity off the minimal polynomial's z^{d-1} coefficient, but
// that shortcut is only valid when α is primitive (deg minpoly = d); the multiplication-matrix
// trace is correct for every α, primitive or not.
func kTrace(sf *polynomial.SplitField, alpha []*big.Rat) (*big.Rat, bool) {
	d := sf.Dim
	tr := new(big.Rat)
	for k := 0; k < d; k++ {
		e := make([]*big.Rat, d)
		for i := range e {
			e[i] = new(big.Rat)
		}
		e[k] = new(big.Rat).SetInt64(1)
		prod, ok := sf.Mul(alpha, e)
		if !ok {
			return nil, false
		}
		if k < len(prod) && prod[k] != nil {
			tr.Add(tr, prod[k])
		}
	}
	return tr, true
}

// emitElementaryGeneratorLogTermsOverK builds the RootSum LogTerms for a certified elementary
// generator artifact over a common residue field of dimension > 1.
// ok=false is a typed decline (e.g. a non-primitive coefficient value); the caller preserves the
// constructed-generator evidence exactly as before.
func emitElementaryGeneratorLogTermsOverK(
	latticeBundle *CommonResidueLatticeCertification,
	elementaryBundle *ElementaryGeneratorCertification,
	basis *IntegralBasis,
	model *genus1WeierstrassModel,
) ([]LogTerm, string, bool, error) {
	sf := latticeBundle.Field.SF
	ext := basis.Extension
	d := sf.Dim
	if d < 2 || model == nil {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	// Trager Ch. 6 p.281 wants ONE term per ℚ-basis element of the residues, not one per Miller
	// factor. That emission is implemented and validated (elementary_generator_reduce.go) but is
	// off by default on cost: it passes the exact derivative gate, at roughly 8x the runtime of
	// the factored emission below. See reducedGeneratorEmissionEnabled for the full statement.
	if reducedGeneratorEmissionEnabled() {
		return emitElementaryGeneratorLogTermsOverKReduced(latticeBundle, elementaryBundle, basis, model)
	}
	zVar := emissionRootVar(ext)
	oneRF := polynomial.NewRationalConst(big.NewRat(1, 1))

	type weightedFactor struct {
		factor        ecFactorK
		alpha         []*big.Rat
		contributions [][]*big.Rat
	}
	byFactor := make(map[string]*weightedFactor)
	var factorOrder []string
	for _, gen := range elementaryBundle.Generators {
		if gen.Gen == nil || gen.Order == nil || gen.Scale == nil || gen.Order.Sign() <= 0 || gen.Scale.Sign() <= 0 {
			return nil, "", false, fmt.Errorf("emitElementaryGeneratorLogTermsOverK: invalid elementary generator data")
		}
		if len(gen.BasisValue) != d {
			return nil, "", false, fmt.Errorf("emitElementaryGeneratorLogTermsOverK: basis value dimension mismatch")
		}
		// w = b_j/(n_j·s_j) as a K-coordinate vector.
		den := new(big.Int).Mul(gen.Order, gen.Scale)
		w := kVecScale(new(big.Rat).SetFrac(big.NewInt(1), den), gen.BasisValue)

		// Preserve the certified Miller generator in factored logarithmic form:
		//
		//   (b_j/(n_j*s_j)) dlog(prod_f f^e_f)
		//       = sum_f (e_f*b_j/(n_j*s_j)) dlog(f).
		//
		// Aggregate equal factors across every lattice direction before emission.
		// This is exact trace linearity:
		// Tr(alpha*log(f))+Tr(beta*log(f)) = Tr((alpha+beta)*log(f)).
		for _, factor := range compactECFactorsK(gen.Gen.Factors) {
			if factor.Exp == 0 {
				continue
			}
			alpha := kVecScale(big.NewRat(int64(factor.Exp), int64(d)), w)
			key := ecFactorKKey(factor)
			if current, ok := byFactor[key]; ok {
				current.alpha = kVecAdd(current.alpha, alpha)
				current.contributions = append(current.contributions, alpha)
				continue
			}
			byFactor[key] = &weightedFactor{
				factor:        factor,
				alpha:         alpha,
				contributions: [][]*big.Rat{alpha},
			}
			factorOrder = append(factorOrder, key)
		}
	}

	var terms []LogTerm
	// The primitive element depends only on K, so search for it at most once and share it
	// across every factor that needs the generalized coefficient.
	var (
		primPowers  [][]*big.Rat
		primExpress func([]*big.Rat) ([]*big.Rat, bool)
		primTried   bool
		primOK      bool
	)
	ensurePrimitive := func() bool {
		if !primTried {
			primTried = true
			_, primPowers, primExpress, primOK = kPrimitiveElement(sf)
		}
		return primOK
	}

	for _, key := range factorOrder {
		weighted := byFactor[key]
		if weighted == nil || sf.IsZeroVec(weighted.alpha) {
			continue
		}
		alphas := [][]*big.Rat{weighted.alpha}
		combinedPowers, combinedOK := kPowers(sf, weighted.alpha, d)
		if combinedOK {
			_, combinedOK = kPowerBasisSolver(sf, combinedPowers)
		}
		if !combinedOK {
			alphas = weighted.contributions
		}

		for _, alpha := range alphas {
			if sf.IsZeroVec(alpha) {
				continue
			}
			powers, okP := kPowers(sf, alpha, d)
			if !okP {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			var (
				P         *polynomial.PolyOverField
				express   func([]*big.Rat) ([]*big.Rat, bool)
				rootCoeff *polynomial.PolyOverField
			)
			traceAlpha := new(big.Rat)

			if solver, okB := kPowerBasisSolver(sf, powers); okB {
				// α is a primitive element: Trager's normalized form Σ_{P(z)=0} z·log(v),
				// with P the minimal polynomial of α. Unchanged from the original path.
				express = solver
				var aCoeffs []*big.Rat
				var okA bool
				P, aCoeffs, okA = kMinimalPolyFromPowers(express, powers, d, zVar, oneRF)
				if !okA {
					return nil, ElementaryGeneratorStatusUnsupported, false, nil
				}
				if d-1 < len(aCoeffs) && aCoeffs[d-1] != nil {
					traceAlpha.Set(aCoeffs[d-1])
				}
			} else {
				// α generates a PROPER SUBFIELD of K, so it cannot serve as the RootSum
				// parameter. Trager (Ch. 6 p.281) attaches a log term to each element of a
				// Q-basis for the residues with no primitivity condition, so reparameterize
				// by a primitive θ and carry the residue as c(z), c(θ) = α. The sum still
				// runs over all d embeddings because deg(minpoly θ) = d = [K:Q].
				if !ensurePrimitive() {
					return nil, ElementaryGeneratorStatusUnsupported, false, nil
				}
				express = primExpress
				var okA bool
				P, _, okA = kMinimalPolyFromPowers(express, primPowers, d, zVar, oneRF)
				if !okA {
					return nil, ElementaryGeneratorStatusUnsupported, false, nil
				}
				cCoeffs, okC := express(alpha)
				if !okC {
					return nil, ElementaryGeneratorStatusUnsupported, false, nil
				}
				rootCoeff = ratCoeffsToPolyOverField(cCoeffs, zVar)
				tr, okTr := kTrace(sf, alpha)
				if !okTr {
					return nil, ElementaryGeneratorStatusUnsupported, false, nil
				}
				traceAlpha.Set(tr)
			}
			zFree := true
			toZPoly := func(u []*big.Rat) (*polynomial.PolyMV, bool) {
				c, ok := express(u)
				if !ok {
					return nil, false
				}
				for i := 1; i < len(c); i++ {
					if c[i] != nil && c[i].Sign() != 0 {
						zFree = false
						break
					}
				}
				return ratCoeffsToPolyMV(c, zVar), true
			}
			arg, okArg := ecFactorToModelArgument(weighted.factor, model, ext, toZPoly)
			if !okArg {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			factorValue := NewAlgebraicFunction(arg, ext)
			if zFree {
				if traceAlpha.Sign() != 0 {
					terms = append(terms, LogTerm{
						Coeff:    polynomial.NewRationalConst(traceAlpha),
						Argument: factorValue,
					})
				}
				continue
			}
			// rootCoeff is nil on the primitive-α path, which keeps the bare-z meaning.
			mrlDebugf("emitOverK term: vertical=%v exp=%d rootCoeffDeg=%d Pdeg=%d",
				weighted.factor.Vertical, weighted.factor.Exp, polyOverFieldDegreeOrMinus1(rootCoeff), P.Degree())
			terms = append(terms, LogTerm{CoeffPoly: P, AlgArgument: factorValue.Rep, RootCoeffPoly: rootCoeff})
		}
	}
	if len(terms) == 0 {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	return terms, ElementaryGeneratorStatusEmitted, true, nil
}
