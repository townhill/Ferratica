// algebraic/log_part_verify.go
//
// Exact derivative verification for the constructed logarithmic part (plan R3.2/R1.4).
//
// After Hermite reduction the remaining integral is elementary iff it equals a sum of
// logarithms, so the construction is CORRECT iff
//
//	d/dx [ Σ_i c_i·log(u_i) + Σ_j Σ_{P_j(α)=0} c_j(α)·log(v_j(x,y;α)) ] = h
//
// holds exactly in the function field. Rational-coefficient terms contribute c·u'/u.
// Algebraic-coefficient terms contribute the TRACE over the residue field K = Q[z]/(P):
//
//	Tr_{K/Q}( c(z) · v'(x,y;z) · v(x,y;z)^{-1} mod (F, P) )
//
// where c(z) is LogTerm.RootCoeffPoly and defaults to the bare root z when nil (Trager's
// normalized form). A non-trivial c(z) arises when the residue generates a proper subfield of
// K and the sum must therefore be parameterized by a primitive element instead.
//
// computed symbolically: v^{-1} via extended gcd against the minimal polynomial (z rides
// along as a constant of the derivation), the product reduced mod F and mod P, and the
// trace taken coefficient-wise with the power sums of P's roots (Newton's identities).
//
// This is the global soundness gate the residue construction needs: a log part that fails
// it would integrate to something whose derivative is NOT the integrand (the ywmd class of
// false elementaries). Verification has three outcomes: VERIFIED (exact equality),
// MISMATCH (exact inequality — the construction is unsound/incomplete for this input), and
// UNABLE (a term shape or reduction step is unsupported; callers keep their previous
// behavior, so the gate only ever ratchets soundness up).
package algebraic

import (
	"fmt"
	"math/big"
	"sync/atomic"
	"time"

	"ferratica/polynomial"
)

// residueRootPowerSums returns the power sums p_k = Σ_α α^k (k = 0..upTo) of the roots of
// P, via Newton's identities. P must have constant rational coefficients in its variable.
func residueRootPowerSums(P *polynomial.PolyOverField, upTo int) ([]*big.Rat, error) {
	if P == nil || P.Degree() < 1 {
		return nil, fmt.Errorf("residueRootPowerSums: invalid polynomial")
	}
	m := P.Degree()
	// Extract rational coefficients c_0..c_m.
	coeffs := make([]*big.Rat, m+1)
	for i := range coeffs {
		coeffs[i] = new(big.Rat)
	}
	get := func(rf *polynomial.RationalFunc) (*big.Rat, bool) {
		if rf == nil || rf.IsZero() {
			return new(big.Rat), true
		}
		return ratFromConstRationalFunc(rf)
	}
	if P.Const != nil {
		c, ok := get(P.Const)
		if !ok {
			return nil, fmt.Errorf("residueRootPowerSums: non-constant coefficient")
		}
		coeffs[0] = c
	}
	for t := P.Head; t != nil; t = t.Next {
		c, ok := get(t.Coeff)
		if !ok {
			return nil, fmt.Errorf("residueRootPowerSums: non-constant coefficient")
		}
		if t.Exp >= 0 && t.Exp <= m {
			coeffs[t.Exp].Add(coeffs[t.Exp], c)
		}
	}
	lead := coeffs[m]
	if lead.Sign() == 0 {
		return nil, fmt.Errorf("residueRootPowerSums: zero leading coefficient")
	}
	// Monic normalization: e_i = (-1)^i * c_{m-i}/c_m are the elementary symmetric values.
	// Newton: p_k = e_1*p_{k-1} - e_2*p_{k-2} + ... + (-1)^{k-1}*k*e_k (k <= m)
	//         p_k = e_1*p_{k-1} - e_2*p_{k-2} + ... + (-1)^{m-1}*e_m*p_{k-m} (k > m)
	e := make([]*big.Rat, m+1)
	e[0] = big.NewRat(1, 1)
	for i := 1; i <= m; i++ {
		v := new(big.Rat).Quo(coeffs[m-i], lead)
		if i%2 == 1 {
			v.Neg(v)
		}
		e[i] = v
	}
	if upTo < 0 {
		upTo = 0
	}
	p := make([]*big.Rat, upTo+1)
	p[0] = new(big.Rat).SetInt64(int64(m))
	// p_k = Σ_{i=1}^{min(k-1,m)} (-1)^{i-1} e_i p_{k-i} + [k<=m] (-1)^{k-1} k e_k
	// (the i = k term of the convolution is REPLACED by k·e_k, not added alongside it).
	for k := 1; k <= upTo; k++ {
		sum := new(big.Rat)
		limit := k - 1
		if limit > m {
			limit = m
		}
		for i := 1; i <= limit; i++ {
			term := new(big.Rat).Mul(e[i], p[k-i])
			if i%2 == 0 {
				term.Neg(term)
			}
			sum.Add(sum, term)
		}
		if k <= m {
			extra := new(big.Rat).Mul(new(big.Rat).SetInt64(int64(k)), e[k])
			if k%2 == 0 {
				extra.Neg(extra)
			}
			sum.Add(sum, extra)
		}
		p[k] = sum
	}
	return p, nil
}

// traceRationalFuncOverP reduces a coefficient (a rational function possibly involving the
// residue variable zVar) modulo P(z) and takes its trace over K = Q[z]/(P) using the
// supplied power sums, returning a rational function free of zVar.
func traceRationalFuncOverP(
	c *polynomial.RationalFunc,
	P *polynomial.PolyOverField,
	zVar string,
	sums []*big.Rat,
) (*polynomial.RationalFunc, error) {
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	// Canonicalize before doing any work in K. AlgebraicFunction Mul/Scale/Inv build their
	// coefficients by cross multiplication and never reduce, so the G = z·v'·v⁻¹ handed to us
	// carries numerator and denominator sharing a large common factor — in the cubic-radical
	// case a degree-32 denominator in x with fifty-digit integer coefficients, against a
	// genuine size of a few terms. Inverting that unreduced denominator is what made the
	// residue-field arithmetic explode: the multiplication matrix inherits its entry degrees,
	// and the determinant multiplies them by n. One GCD here is bounded and shrinks every
	// downstream operation.
	c = c.Simplify()
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	// Reduce mod P. MultiplyInK reduces its product; multiplying by 1 reduces c. When the
	// denominator involves z it must be inverted in K first.
	reduced := c
	if polyMVContainsVar(c.Den, zVar) {
		denInv, err := polynomial.InvertInK(
			polynomial.NewRationalFunc(c.Den, polynomial.NewPolyConst(big.NewRat(1, 1))), P, zVar)
		if err != nil {
			return nil, fmt.Errorf("traceRationalFuncOverP: denominator not invertible mod P: %w", err)
		}
		numRF := polynomial.NewRationalFunc(c.Num, polynomial.NewPolyConst(big.NewRat(1, 1)))
		reduced = polynomial.MultiplyInK(numRF, denInv, P, zVar)
	} else {
		reduced = polynomial.MultiplyInK(c, polynomial.NewRationalOne(), P, zVar)
	}
	if reduced == nil {
		return nil, fmt.Errorf("traceRationalFuncOverP: reduction failed")
	}
	if !polyMVContainsVar(reduced.Num, zVar) && !polyMVContainsVar(reduced.Den, zVar) {
		// z-free: trace is just multiplication by the field degree p_0 = deg P.
		return reduced.Mul(polynomial.NewRationalConst(new(big.Rat).Set(sums[0]))).Simplify(), nil
	}
	if polyMVContainsVar(reduced.Den, zVar) {
		return nil, fmt.Errorf("traceRationalFuncOverP: residual z in denominator after reduction")
	}
	// Decompose the numerator by powers of z and contract with the power sums.
	numZ, err := polynomial.PolyMVToPolyOverFieldByVar(reduced.Num, zVar)
	if err != nil {
		return nil, fmt.Errorf("traceRationalFuncOverP: decomposition failed: %w", err)
	}
	out := polynomial.NewRationalZero()
	addPiece := func(coeff *polynomial.RationalFunc, exp int) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		if exp >= len(sums) {
			return fmt.Errorf("traceRationalFuncOverP: z-degree %d exceeds power-sum table", exp)
		}
		piece := coeff.Mul(polynomial.NewRationalConst(new(big.Rat).Set(sums[exp])))
		out = out.Add(piece)
		return nil
	}
	if numZ.Const != nil && !numZ.Const.IsZero() {
		if err := addPiece(numZ.Const, 0); err != nil {
			return nil, err
		}
	}
	for t := numZ.Head; t != nil; t = t.Next {
		if err := addPiece(t.Coeff, t.Exp); err != nil {
			return nil, err
		}
	}
	den := polynomial.NewRationalFunc(reduced.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return out.Div(den).Simplify(), nil
}

// reducePolyOverFieldCoeffsModulo reduces every coefficient of p in
// K(x) = Q(x)[z]/(P). The y-polynomial structure is unchanged.
//
// Log arguments live in the compositum K(x,y). AlgebraicFunction arithmetic reduces in y
// but cannot know that z is algebraic, so determinants used for y-inversion may contain
// powers of z well above deg(P). Delaying the z-reduction until after multiplying dv by
// v^{-1} is mathematically unnecessary and causes severe coefficient growth. Since the
// quotient map Q(x)[z] -> K(x) is a field homomorphism, reducing every coefficient before
// and after the y-product is exact.
// The optional field bounds the CONSTANT's degree during the modular inversion inside kArith.
// It matters only when P's coefficients lie in an algebraic extension K; without it the
// multiplication matrix accumulates powers of K's generator without bound (0e20, gap G8).
func reducePolyOverFieldCoeffsModulo(
	p *polynomial.PolyOverField,
	P *polynomial.PolyOverField,
	zVar string,
	fields ...*polynomial.DifferentialField,
) (*polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	k := &kArith{P: P, zVar: zVar, constField: coefficientFieldArg(fields)}
	out := polynomial.NewPolyOverFieldZero()
	apply := func(c *polynomial.RationalFunc, exp int) error {
		if c == nil || c.IsZero() {
			return nil
		}
		reduced := k.red(c)
		if reduced == nil {
			return fmt.Errorf("coefficient at degree %d is not defined in Q(%s)", exp, zVar)
		}
		if exp == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(reduced))
		} else {
			out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, reduced, exp))
		}
		return nil
	}
	if err := apply(p.Const, 0); err != nil {
		return nil, err
	}
	for term := p.Head; term != nil; term = term.Next {
		if err := apply(term.Coeff, term.Exp); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// multiplyPolyOverFieldCoeffsModulo multiplies a and b in
//
//	Q(x)[z,y]/(P(z), minimal(y)).
//
// PolyOverField.Mul only knows the y-relation. If its RationalFunc coefficients
// contain z-dependent denominators, multiplying first in Q(x,z) cross-multiplies
// those denominators before the relation P(z)=0 is used. The result is exact but
// can be exponentially larger than its class in the quotient field. Reducing
// after every coefficient operation is the canonical tensor-product arithmetic.
func multiplyPolyOverFieldCoeffsModulo(
	a, b, minimal, P *polynomial.PolyOverField,
	yVar, zVar string,
) (*polynomial.PolyOverField, error) {
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	if minimal == nil || minimal.IsZero() || minimal.Degree() < 1 {
		return nil, fmt.Errorf("multiplyPolyOverFieldCoeffsModulo: invalid y minimal polynomial")
	}
	k := &kArith{P: P, zVar: zVar}
	toCoeffs := func(p *polynomial.PolyOverField) ([]*polynomial.RationalFunc, error) {
		if p.Var != "" && p.Var != yVar {
			return nil, fmt.Errorf(
				"multiplyPolyOverFieldCoeffsModulo: polynomial variable %q, want %q",
				p.Var, yVar,
			)
		}
		coeffs := make([]*polynomial.RationalFunc, p.Degree()+1)
		for i := range coeffs {
			coeffs[i] = polynomial.NewRationalZero()
		}
		if p.Const != nil && !p.Const.IsZero() {
			coeffs[0] = k.red(p.Const)
			if coeffs[0] == nil {
				return nil, fmt.Errorf("multiplyPolyOverFieldCoeffsModulo: invalid constant coefficient")
			}
		}
		for term := p.Head; term != nil; term = term.Next {
			if term.Exp >= len(coeffs) {
				return nil, fmt.Errorf("multiplyPolyOverFieldCoeffsModulo: invalid term degree %d", term.Exp)
			}
			coeffs[term.Exp] = k.red(term.Coeff)
			if coeffs[term.Exp] == nil {
				return nil, fmt.Errorf(
					"multiplyPolyOverFieldCoeffsModulo: invalid coefficient at degree %d",
					term.Exp,
				)
			}
		}
		return coeffs, nil
	}

	ac, err := toCoeffs(a)
	if err != nil {
		return nil, err
	}
	bc, err := toCoeffs(b)
	if err != nil {
		return nil, err
	}
	product := make([]*polynomial.RationalFunc, len(ac)+len(bc)-1)
	for i := range product {
		product[i] = polynomial.NewRationalZero()
	}
	for i, ai := range ac {
		if ai == nil || ai.IsZero() {
			continue
		}
		for j, bj := range bc {
			if bj == nil || bj.IsZero() {
				continue
			}
			term := k.mul(ai, bj)
			if term == nil {
				return nil, fmt.Errorf(
					"multiplyPolyOverFieldCoeffsModulo: undefined product at degrees %d,%d",
					i, j,
				)
			}
			product[i+j] = k.add(product[i+j], term)
			if product[i+j] == nil {
				return nil, fmt.Errorf(
					"multiplyPolyOverFieldCoeffsModulo: undefined sum at degree %d",
					i+j,
				)
			}
		}
	}

	mc, err := toCoeffs(minimal)
	if err != nil {
		return nil, err
	}
	n := minimal.Degree()
	leadingInv, err := k.inv(mc[n])
	if err != nil {
		return nil, fmt.Errorf("multiplyPolyOverFieldCoeffsModulo: nonunit leading coefficient: %w", err)
	}
	for degree := len(product) - 1; degree >= n; degree-- {
		if product[degree] == nil || product[degree].IsZero() {
			continue
		}
		quotientCoeff := k.mul(product[degree], leadingInv)
		if quotientCoeff == nil {
			return nil, fmt.Errorf(
				"multiplyPolyOverFieldCoeffsModulo: undefined quotient at degree %d",
				degree,
			)
		}
		shift := degree - n
		for i := 0; i < n; i++ {
			correction := k.mul(quotientCoeff, mc[i])
			if correction == nil {
				return nil, fmt.Errorf(
					"multiplyPolyOverFieldCoeffsModulo: undefined reduction at degree %d",
					shift+i,
				)
			}
			product[shift+i] = k.sub(product[shift+i], correction)
			if product[shift+i] == nil {
				return nil, fmt.Errorf(
					"multiplyPolyOverFieldCoeffsModulo: undefined reduced coefficient at degree %d",
					shift+i,
				)
			}
		}
		product[degree] = polynomial.NewRationalZero()
	}

	out := polynomial.NewPolyOverFieldZero()
	for i := 0; i < n && i < len(product); i++ {
		if product[i] == nil || product[i].IsZero() {
			continue
		}
		if i == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(product[i]))
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(yVar, product[i], i))
	}
	return out, nil
}

// invertPolyOverFieldCoeffsModulo computes a^{-1} in
// Q(x)[z,y]/(P(z), minimal(y)) by solving the multiplication matrix of a.
// It deliberately uses kArith for every matrix operation: computing an inverse
// first in Q(x,z)[y] and only then imposing P(z)=0 recreates the coefficient
// explosion this compositum arithmetic is designed to avoid.
//
// The pivot inversions below (kArith.inv -> polynomial.InvertInK) are what swell for a large
// residue field: [K:Q] = 6 with v of x-degree 6 ran 3h39m without finishing its first term
// (Ferratica-32hws). The derivative gate therefore tries algebraicDLogTraceFractionFree
// BEFORE this route, which inverts nothing in K(x) (dlog_trace_fraction_free.go). This function
// remains the fallback for every shape that route declines.
func invertPolyOverFieldCoeffsModulo(
	a, minimal, P *polynomial.PolyOverField,
	yVar, zVar string,
) (*polynomial.PolyOverField, error) {
	if a == nil || a.IsZero() {
		return nil, fmt.Errorf("invertPolyOverFieldCoeffsModulo: division by zero")
	}
	n := minimal.Degree()
	if n < 1 {
		return nil, fmt.Errorf("invertPolyOverFieldCoeffsModulo: invalid y minimal polynomial")
	}
	k := &kArith{P: P, zVar: zVar}
	one := polynomial.NewRationalOne()
	zero := func() *polynomial.RationalFunc { return polynomial.NewRationalZero() }

	matrix := make([][]*polynomial.RationalFunc, n)
	for row := range matrix {
		matrix[row] = make([]*polynomial.RationalFunc, n)
		for col := range matrix[row] {
			matrix[row][col] = zero()
		}
	}
	for col := 0; col < n; col++ {
		basisElem := polynomial.NewPolyOverFieldConst(one)
		if col > 0 {
			basisElem = polynomial.NewPolyOverFieldMonomial(yVar, one, col)
		}
		image, err := multiplyPolyOverFieldCoeffsModulo(a, basisElem, minimal, P, yVar, zVar)
		if err != nil {
			return nil, err
		}
		if image.Const != nil && !image.Const.IsZero() {
			matrix[0][col] = k.red(image.Const)
		}
		for term := image.Head; term != nil; term = term.Next {
			if term.Exp >= n {
				return nil, fmt.Errorf(
					"invertPolyOverFieldCoeffsModulo: unreduced image degree %d",
					term.Exp,
				)
			}
			matrix[term.Exp][col] = k.red(term.Coeff)
		}
	}

	if n > 4 {
		return nil, fmt.Errorf(
			"invertPolyOverFieldCoeffsModulo: genus-one model degree %d exceeds exact field-linear scope",
			n,
		)
	}

	// Inversion in K[y]/(minimal) is the field-linear problem M_a v = e_0,
	// where M_a is multiplication by a in the power basis.  Solve it directly
	// over K with exact Gaussian elimination.  This avoids the coefficient
	// swell and indexing fragility of an explicit adjugate while preserving
	// the same algebraic operation.
	augmented := make([][]*polynomial.RationalFunc, n)
	for row := 0; row < n; row++ {
		augmented[row] = make([]*polynomial.RationalFunc, n+1)
		for col := 0; col < n; col++ {
			augmented[row][col] = k.red(matrix[row][col])
		}
		augmented[row][n] = zero()
	}
	augmented[0][n] = one

	for col := 0; col < n; col++ {
		pivot := col
		for pivot < n && k.isZero(augmented[pivot][col]) {
			pivot++
		}
		if pivot == n {
			return nil, fmt.Errorf("invertPolyOverFieldCoeffsModulo: element is not a unit")
		}
		if pivot != col {
			augmented[pivot], augmented[col] = augmented[col], augmented[pivot]
		}

		pivotInv, err := k.inv(augmented[col][col])
		if err != nil {
			return nil, fmt.Errorf(
				"invertPolyOverFieldCoeffsModulo: pivot %d inverse: %w",
				col,
				err,
			)
		}
		for j := col; j <= n; j++ {
			augmented[col][j] = k.mul(augmented[col][j], pivotInv)
			if augmented[col][j] == nil {
				return nil, fmt.Errorf(
					"invertPolyOverFieldCoeffsModulo: undefined pivot normalization at (%d,%d)",
					col,
					j,
				)
			}
		}

		for row := 0; row < n; row++ {
			if row == col || k.isZero(augmented[row][col]) {
				continue
			}
			factor := augmented[row][col]
			for j := col; j <= n; j++ {
				product := k.mul(factor, augmented[col][j])
				if product == nil {
					return nil, fmt.Errorf(
						"invertPolyOverFieldCoeffsModulo: undefined elimination product at (%d,%d)",
						row,
						j,
					)
				}
				augmented[row][j] = k.sub(augmented[row][j], product)
				if augmented[row][j] == nil {
					return nil, fmt.Errorf(
						"invertPolyOverFieldCoeffsModulo: undefined elimination difference at (%d,%d)",
						row,
						j,
					)
				}
			}
		}
	}

	out := polynomial.NewPolyOverFieldZero()
	for i := 0; i < n; i++ {
		coeff := k.red(augmented[i][n])
		if coeff == nil {
			return nil, fmt.Errorf("invertPolyOverFieldCoeffsModulo: invalid solution coefficient %d", i)
		}
		if coeff.IsZero() {
			continue
		}
		if i == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(coeff))
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(yVar, coeff, i))
	}
	// The field-linear solve is only admissible after an exact unit certificate in
	// K(x)[y]/(minimal, P).  This is not a defensive numerical check: it is the
	// defining algebraic invariant for inversion.  In particular, reductions in
	// the two quotient variables can expose coefficient-domain bugs that a
	// determinant computation alone cannot detect.
	product, err := multiplyPolyOverFieldCoeffsModulo(a, out, minimal, P, yVar, zVar)
	if err != nil {
		return nil, fmt.Errorf("invertPolyOverFieldCoeffsModulo: inverse certificate: %w", err)
	}
	if product.Const == nil || !k.isZero(k.sub(product.Const, polynomial.NewRationalOne())) {
		return nil, fmt.Errorf("invertPolyOverFieldCoeffsModulo: inverse certificate failed at constant coefficient")
	}
	for term := product.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !k.isZero(term.Coeff) {
			return nil, fmt.Errorf(
				"invertPolyOverFieldCoeffsModulo: inverse certificate failed at y degree %d",
				term.Exp,
			)
		}
	}
	return out, nil
}

const maxDirectCompositumDLogDimension = 24

// algebraicDLogTraceByTowerInverse computes
//
//	Tr_{K/Q}(z * D(v)/v),  K = Q(x)[z]/(P),
//
// while preserving the tower K(y)/K. This is the same field operation as the
// flattened compositum solve below, but its only inversion has dimension
// deg_y(F), rather than deg(P)*deg_y(F). Trager's residue-field construction is
// intrinsically towered, so retaining that structure also keeps the exact
// certificate arithmetic at the degrees prescribed by the theorem.
// cPoly is the RootSum coefficient c(z); nil means Trager's normalized c(z) = z. The tower
// inverse itself does not depend on it — dv/v is computed first and the coefficient is applied
// only when the trace is taken — so a generalized coefficient can use this route exactly as the
// bare-z case does.
//
// It matters a great deal that it does. Diverting a generalized coefficient to
// solveAlgebraicDLogTraceOverField was measured at 7.55 s against 573 ms for this route on the
// SAME v and dv: 13.2x, on inputs of identical structural size (4-term numerator, x-degree 1,
// z-degree 3, 17-bit coefficients). Every VerifyAs factor of the compact direct path carries a
// generalized coefficient, so all 29 of them were paying that.
func algebraicDLogTraceByTowerInverse(
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
	cPoly *polynomial.PolyOverField,
) (*AlgebraicFunction, bool, error) {
	if P == nil || v == nil || dv == nil || v.Extension == nil || P.Degree() < 1 || P.Var == "" {
		return nil, false, nil
	}
	ext := v.Extension
	zVar := P.Var
	vRep, err := reducePolyOverFieldCoeffsModulo(v.Rep, P, zVar)
	if err != nil {
		return nil, false, err
	}
	dvRep, err := reducePolyOverFieldCoeffsModulo(dv.Rep, P, zVar)
	if err != nil {
		return nil, false, err
	}
	invRep, err := invertPolyOverFieldCoeffsModulo(
		vRep,
		ext.MinimalPoly,
		P,
		ext.ExtVar,
		zVar,
	)
	if err != nil {
		return nil, false, nil
	}
	quotient, err := multiplyPolyOverFieldCoeffsModulo(
		dvRep,
		invRep,
		ext.MinimalPoly,
		P,
		ext.ExtVar,
		zVar,
	)
	if err != nil {
		return nil, false, err
	}
	sums, err := residueRootPowerSums(P, P.Degree())
	if err != nil {
		return nil, false, err
	}
	k := &kArith{P: P, zVar: zVar}
	// The multiplier is c(z), defaulting to the bare root z.
	mult := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(zVar),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	if cPoly != nil && !cPoly.IsZero() {
		cRF, cErr := polynomial.PolyOverFieldToRationalFuncMultivariate(cPoly)
		if cErr != nil || cRF == nil {
			return nil, false, nil
		}
		mult = cRF
	}
	out := polynomial.NewPolyOverFieldZero()
	addCoeff := func(coeff *polynomial.RationalFunc, yExp int) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		weighted := k.mul(mult, coeff)
		if weighted == nil {
			return fmt.Errorf("algebraicDLogTraceByTowerInverse: undefined z-weighted coefficient")
		}
		traced, err := traceRationalFuncOverP(weighted, P, zVar, sums)
		if err != nil {
			return err
		}
		if traced == nil || traced.IsZero() {
			return nil
		}
		if yExp == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(traced))
		} else {
			out = out.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, traced, yExp))
		}
		return nil
	}
	if err := addCoeff(quotient.Const, 0); err != nil {
		return nil, false, err
	}
	for term := quotient.Head; term != nil; term = term.Next {
		if err := addCoeff(term.Coeff, term.Exp); err != nil {
			return nil, false, err
		}
	}
	return NewAlgebraicFunction(out, ext), true, nil
}

// residueFieldCoordinateVector returns the coefficients of c in the power basis
// 1,z,...,z^(d-1) of Q(x)[z]/(P), each as a RationalFunc in x alone.
func residueFieldCoordinateVector(
	c *polynomial.RationalFunc,
	P *polynomial.PolyOverField,
	zVar string,
) ([]*polynomial.RationalFunc, error) {
	d := P.Degree()
	out := make([]*polynomial.RationalFunc, d)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	if c == nil || c.IsZero() {
		return out, nil
	}
	k := &kArith{P: P, zVar: zVar}
	reduced := k.red(c)
	if reduced == nil {
		return nil, fmt.Errorf("residueFieldCoordinateVector: coefficient is not defined modulo %s", P)
	}
	if polyMVContainsVar(reduced.Den, zVar) {
		return nil, fmt.Errorf("residueFieldCoordinateVector: residual %s in denominator", zVar)
	}
	num, err := polynomial.PolyMVToPolyOverFieldByVar(reduced.Num, zVar)
	if err != nil {
		return nil, fmt.Errorf("residueFieldCoordinateVector: numerator decomposition failed: %w", err)
	}
	den := polynomial.NewRationalFunc(reduced.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
	set := func(exp int, coeff *polynomial.RationalFunc) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		if exp < 0 || exp >= d {
			return fmt.Errorf("residueFieldCoordinateVector: unreduced %s-degree %d", zVar, exp)
		}
		out[exp] = coeff.Div(den).Simplify()
		return nil
	}
	if err := set(0, num.Const); err != nil {
		return nil, err
	}
	for term := num.Head; term != nil; term = term.Next {
		if err := set(term.Exp, term.Coeff); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func compositumCoordinateVector(
	p *polynomial.PolyOverField,
	P *polynomial.PolyOverField,
	zVar, yVar string,
	yDegree int,
) ([]*polynomial.RationalFunc, error) {
	zDegree := P.Degree()
	out := make([]*polynomial.RationalFunc, zDegree*yDegree)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	set := func(yExp int, c *polynomial.RationalFunc) error {
		if c == nil || c.IsZero() {
			return nil
		}
		if yExp < 0 || yExp >= yDegree {
			return fmt.Errorf("compositumCoordinateVector: unreduced %s-degree %d", yVar, yExp)
		}
		coords, err := residueFieldCoordinateVector(c, P, zVar)
		if err != nil {
			return err
		}
		copy(out[yExp*zDegree:(yExp+1)*zDegree], coords)
		return nil
	}
	if p == nil || p.IsZero() {
		return out, nil
	}
	if err := set(0, p.Const); err != nil {
		return nil, err
	}
	for term := p.Head; term != nil; term = term.Next {
		if err := set(term.Exp, term.Coeff); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// solveAlgebraicDLogTrace solves v*G=Dv directly in the finite compositum
//
//	Q(x)[z,y]/(P(z), F(y))
//
// and returns Tr_{Q(z)/Q}(z*G). This is algebraically identical to forming
// z*Dv*v^{-1}, but it avoids constructing the inverse and then multiplying rational
// functions with algebraic coefficients. The multiplication matrix has fixed dimension
// deg(P)*deg(F), and the fraction-free solver keeps every intermediate a minor of that
// matrix.
func solveAlgebraicDLogTrace(
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
) (*AlgebraicFunction, bool, error) {
	return solveAlgebraicDLogTraceOverField(P, v, dv, nil, nil)
}

// solveAlgebraicDLogTraceOverField is the relative-field form of the fixed-dimensional
// compositum solve.  It computes Tr_{K(z)/K}(c(z) D(v)/v) directly, normalizing the matrix over
// K after every Bareiss update.  This avoids first materializing v^{-1} as a large rational
// function and only then discovering, during the final zero check, that almost every term
// cancels by the relations of K.
func solveAlgebraicDLogTraceOverField(
	P *polynomial.PolyOverField,
	v, dv *AlgebraicFunction,
	cPoly *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, bool, error) {
	if P == nil || v == nil || dv == nil || v.Extension == nil {
		return nil, false, nil
	}
	ext := v.Extension
	zDegree := P.Degree()
	yDegree := ext.MinimalPoly.Degree()
	dimension := zDegree * yDegree
	if zDegree < 1 || yDegree < 1 || dimension > maxDirectCompositumDLogDimension {
		return nil, false, nil
	}

	aug := polynomial.NewRFMatrix(dimension, dimension+1)
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar(P.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
	zPowers := make([]*polynomial.RationalFunc, zDegree)
	zPowers[0] = polynomial.NewRationalOne()
	for i := 1; i < zDegree; i++ {
		zPowers[i] = zPowers[i-1].Mul(z)
	}

	column := 0
	for yExp := 0; yExp < yDegree; yExp++ {
		for zExp := 0; zExp < zDegree; zExp++ {
			var basisRep *polynomial.PolyOverField
			if yExp == 0 {
				basisRep = polynomial.NewPolyOverFieldConst(zPowers[zExp])
			} else {
				basisRep = polynomial.NewPolyOverFieldMonomial(ext.ExtVar, zPowers[zExp], yExp)
			}
			product := v.Mul(NewAlgebraicFunction(basisRep, ext))
			coords, err := compositumCoordinateVector(product.Rep, P, P.Var, ext.ExtVar, yDegree)
			if err != nil {
				return nil, false, fmt.Errorf("solveAlgebraicDLogTrace: column %d: %w", column, err)
			}
			for row := 0; row < dimension; row++ {
				aug.Set(row, column, coords[row])
			}
			column++
		}
	}
	rhs, err := compositumCoordinateVector(dv.Rep, P, P.Var, ext.ExtVar, yDegree)
	if err != nil {
		return nil, false, fmt.Errorf("solveAlgebraicDLogTrace: derivative coordinates: %w", err)
	}
	for row := 0; row < dimension; row++ {
		aug.Set(row, dimension, rhs[row])
	}

	var normalizer polynomial.RFNormalizer
	if field != nil {
		normalizer = func(r *polynomial.RationalFunc) *polynomial.RationalFunc {
			normalized, err := kNormalize(r, field)
			if err != nil || normalized == nil {
				return r
			}
			return normalized
		}
	}
	solution, err := polynomial.SolveLinearSystemAugmentedBareissNormalized(aug, normalizer)
	if err != nil {
		return nil, false, fmt.Errorf("solveAlgebraicDLogTrace: quotient solve failed: %w", err)
	}

	coefficient := z
	if cPoly != nil {
		coefficient, err = polynomial.PolyOverFieldToRationalFuncMultivariate(cPoly)
		if err != nil || coefficient == nil {
			return nil, false, nil
		}
	}
	relative := !polyOverFieldCoeffsInQOfVar(P, P.Var)
	var sums []*big.Rat
	var sumsK []*polynomial.RationalFunc
	if relative {
		if field == nil {
			return nil, false, nil
		}
		sumsK, err = residueRootPowerSumsOverK(P, 2*zDegree, field)
	} else {
		sums, err = residueRootPowerSums(P, 2*zDegree)
	}
	if err != nil {
		return nil, false, err
	}

	out := polynomial.NewPolyOverFieldZero()
	for yExp := 0; yExp < yDegree; yExp++ {
		quotientCoeff := polynomial.NewRationalZero()
		for zExp := 0; zExp < zDegree; zExp++ {
			quotientCoeff = quotientCoeff.Add(solution[yExp*zDegree+zExp].Mul(zPowers[zExp]))
		}
		weighted := quotientCoeff.Mul(coefficient)
		var coeff *polynomial.RationalFunc
		if relative {
			coeff, err = traceRationalFuncOverPK(weighted, P, P.Var, sumsK, field)
		} else {
			coeff, err = traceRationalFuncOverP(weighted, P, P.Var, sums)
		}
		if err != nil {
			return nil, false, err
		}
		if coeff.IsZero() {
			continue
		}
		if yExp == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(coeff))
		} else {
			out = out.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, yExp))
		}
	}
	return NewAlgebraicFunction(out, ext), true, nil
}

// algebraicLogTermDerivative computes d/dx of Σ_{P(α)=0} α·log(v(x,y;α)) exactly:
// Tr_{K/Q}(z·v'·v^{-1}) as an algebraic function over Q(x). ok=false (with nil error)
// means the shape is unsupported and the caller cannot verify.
// cPoly generalizes the RootSum coefficient: the term is Σ_{P(z)=0} cPoly(z)·log(v), and a nil
// cPoly means the bare-z coefficient Σ_{P(z)=0} z·log(v). See algebraic.LogTerm.RootCoeffPoly.
func algebraicLogTermDerivative(
	P *polynomial.PolyOverField,
	vPoly *polynomial.PolyOverField,
	cPoly *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, bool, error) {
	if P == nil || P.Degree() < 1 || P.Var == "" || vPoly == nil || vPoly.IsZero() {
		return nil, false, nil
	}
	// A residue polynomial whose coefficients leave Q describes a RELATIVE extension L/K, and the
	// sum then runs over the [L:K] embeddings that FIX K (Bronstein Thm 3.2.4). That needs the
	// coefficient field for its exact normal form; without it the trace is not computable and we
	// decline rather than silently tracing over Q, which would be the wrong trace.
	relative := !polyOverFieldCoeffsInQOfVar(P, P.Var)
	if relative && field == nil {
		return nil, false, nil
	}
	ext := basis.Extension
	zVar := P.Var
	v := NewAlgebraicFunction(vPoly, ext)
	if v.Rep == nil || v.Rep.IsZero() {
		return nil, false, nil
	}
	dv, err := v.Deriv(D)
	if err != nil {
		return nil, false, nil
	}
	if tangent, ok, tangentErr := quadraticTangentLogDerivative(P, vPoly, cPoly, ext, D, field); tangentErr != nil {
		return nil, false, tangentErr
	} else if ok {
		return tangent, true, nil
	}
	// A quadratic RELATIVE residue field (residues in K(sqrt(s)), K carrying parameters) has a
	// closed-form trace (Ferratica-xxwqk); the compositum solve below does not finish there
	// over several symbolic parameters.
	if relative && P.Degree() == 2 {
		if quad, ok := quadraticRootSumLogDerivative(P, vPoly, cPoly, ext, D); ok {
			return quad, true, nil
		}
	}
	// The tower inverse fast path bakes in the bare-z coefficient and a rational residue
	// polynomial. The direct compositum solve below is coefficient-aware and also applies over a
	// relative residue field.
	if !relative {
		// The fraction-free route goes FIRST (Ferratica-32hws): ring operations in
		// Q[x][z]/(P) only, no inversion in K(x), dense Q[x] gcds instead of PolyMVGCD. The tower
		// inverse below swells without bound for [K:Q] = 6 and stays as the fallback for every shape
		// this one declines. Both compute the same element, so the comparison against h is unchanged.
		if ff, ok, ffErr := algebraicDLogTraceFractionFree(P, v, dv, cPoly); ffErr != nil {
			return nil, false, ffErr
		} else if ok {
			return ff, true, nil
		}
		if tower, ok, towerErr := algebraicDLogTraceByTowerInverse(P, v, dv, cPoly); towerErr != nil {
			return nil, false, towerErr
		} else if ok {
			return tower, true, nil
		}
	}
	if relative {
		// The relative twin of the route above: ring operations in K[x][z]/(P) for a quadratic
		// constant field K, so no pivot is inverted in K(x) and no multivariate gcd runs. The
		// elimination below normalizes every entry through kNormalize and divides by every pivot
		// through PolyMVGCD; on x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)) its 14 solves were 5.3 s of an
		// 18 s run. Both compute the same element, and every shape this one declines (more than one
		// algebraic constant, a constant of degree > 2, a symbolic parameter) still reaches it.
		if ff, ok, ffErr := algebraicDLogTraceFractionFreeOverK(P, v, dv, cPoly, field); ffErr != nil {
			return nil, false, ffErr
		} else if ok {
			return ff, true, nil
		}
	}
	if direct, ok, directErr := solveAlgebraicDLogTraceOverField(P, v, dv, cPoly, field); directErr != nil {
		return nil, false, directErr
	} else if ok {
		return direct, true, nil
	}
	vInv, err := v.Inv()
	if err != nil {
		return nil, false, nil
	}
	dvRep, err := reducePolyOverFieldCoeffsModulo(dv.Rep, P, zVar, field)
	if err != nil {
		return nil, false, err
	}
	invRep, err := reducePolyOverFieldCoeffsModulo(vInv.Rep, P, zVar, field)
	if err != nil {
		return nil, false, err
	}
	dv = NewAlgebraicFunction(dvRep, ext)
	vInv = NewAlgebraicFunction(invRep, ext)
	G := dv.Mul(vInv)
	gRep, err := reducePolyOverFieldCoeffsModulo(G.Rep, P, zVar, field)
	if err != nil {
		return nil, false, err
	}
	G = NewAlgebraicFunction(gRep, ext)
	if cPoly == nil {
		zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
		G = G.Scale(zRF)
	} else {
		cRF, cErr := polynomial.PolyOverFieldToRationalFuncMultivariate(cPoly)
		if cErr != nil {
			return nil, false, nil
		}
		G = G.Scale(cRF)
		// Reducing mod P does not change the value at any root of P, and keeps the z-degree
		// inside the range covered by the power sums below.
		scaledRep, sErr := reducePolyOverFieldCoeffsModulo(G.Rep, P, zVar, field)
		if sErr != nil {
			return nil, false, sErr
		}
		G = NewAlgebraicFunction(scaledRep, ext)
	}

	// Power sums of P's roots: rational for an absolute P, K-valued for a relative one.
	var (
		sums  []*big.Rat
		sumsK []*polynomial.RationalFunc
	)
	if relative {
		var kerr error
		if sumsK, kerr = residueRootPowerSumsOverK(P, P.Degree(), field); kerr != nil {
			return nil, false, nil
		}
	} else {
		var qerr error
		if sums, qerr = residueRootPowerSums(P, P.Degree()); qerr != nil {
			return nil, false, nil
		}
	}
	traceCoeff := func(c *polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
		if relative {
			return traceRationalFuncOverPK(c, P, zVar, sumsK, field)
		}
		return traceRationalFuncOverP(c, P, zVar, sums)
	}

	// Trace each y-coefficient of G over K.
	out := polynomial.NewPolyOverFieldZero()
	out = &polynomial.PolyOverField{Var: ext.ExtVar, Head: out.Head, Const: out.Const}
	apply := func(c *polynomial.RationalFunc, exp int) error {
		tr, terr := traceCoeff(c)
		if terr != nil {
			return terr
		}
		if tr == nil || tr.IsZero() {
			return nil
		}
		if exp == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(tr))
			return nil
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, tr, exp))
		return nil
	}
	if G.Rep.Const != nil && !G.Rep.Const.IsZero() {
		if err := apply(G.Rep.Const, 0); err != nil {
			return nil, false, nil
		}
	}
	for t := G.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if err := apply(t.Coeff, t.Exp); err != nil {
			return nil, false, nil
		}
	}
	return NewAlgebraicFunction(out, ext), true, nil
}

// quadraticTangentLogDerivative evaluates the relative trace of the genus-one tangent term
// without constructing an inverse in the four-dimensional compositum.  For
//
//	P(z)=z^2+p,  v=y+zL(x),  c(z)=s*z,  y^2=M(x),
//
// direct conjugate addition gives
//
//	Tr(c D(v)/v) = -s*p(2L'M-LM') / (y (M+pL^2)).
//
// This identity is exact in K(x,y); it is simply the two-term trace written before common
// denominators swell.  The caller still compares the result with the reduced differential in
// the original field.
func quadraticTangentLogDerivative(
	P, argument, cPoly *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, bool, error) {
	line, m, p, ok := quadraticTangentTraceData(P, argument, ext, field)
	if !ok || cPoly == nil || D == nil {
		return nil, false, nil
	}
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar(P.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
	cRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(cPoly)
	if err != nil || cRF == nil {
		return nil, false, nil
	}
	k := &kArith{P: P, zVar: P.Var, constField: field}
	zInv, err := k.inv(z)
	if err != nil {
		return nil, false, err
	}
	scale := k.mul(cRF, zInv)
	if scale == nil || polyMVContainsVar(scale.Num, P.Var) || polyMVContainsVar(scale.Den, P.Var) ||
		!polynomial.IsConstantInField(scale, field) {
		return nil, false, nil
	}
	if dp := D.DerivRationalFunc(p); dp != nil && !polynomial.IsZeroInField(dp, field) {
		return nil, false, nil
	}

	mRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(m)
	if err != nil || mRF == nil {
		return nil, false, nil
	}
	linePrime := D.DerivRationalFunc(line)
	mPrime := D.DerivRationalFunc(mRF)
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	numerator := two.Mul(linePrime).Mul(mRF).Sub(line.Mul(mPrime))
	denominator := mRF.Mul(mRF.Add(p.Mul(line.Mul(line))))
	if denominator == nil || denominator.IsZero() {
		return nil, false, nil
	}
	coeff := p.Neg().Mul(scale).Mul(numerator).Div(denominator)
	if field != nil {
		coeff, err = polynomial.CanonicalizeRationalFuncInConstantField(coeff, field)
		if err != nil || coeff == nil {
			return nil, false, err
		}
		if reduced, reduceErr := polynomial.CancelRationalFuncModuloField(coeff, ext.BaseVar, field); reduceErr == nil && reduced != nil {
			coeff = reduced
		}
	} else {
		coeff = coeff.Simplify()
	}
	rep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, 1)
	return NewAlgebraicFunction(rep, ext), true, nil
}

// coefficientFieldArg extracts the optional coefficient field threaded through the verifier.
// It is variadic so the many existing rational-base call sites stay unchanged; a nil field means
// "absolute (Q) verification", which is exactly their situation.
func coefficientFieldArg(fields []*polynomial.DifferentialField) *polynomial.DifferentialField {
	if len(fields) > 0 {
		return fields[0]
	}
	return nil
}

// logTermDerivativeVia differentiates a term through its VerifyAs representation when one is
// attached, and otherwise through the term itself. The result is the same exact differential
// either way — VerifyAs is only set after an exact equality proof.
func logTermDerivativeVia(term LogTerm, basis *IntegralBasis, D *polynomial.DiffOperator, fields ...*polynomial.DifferentialField) (*AlgebraicFunction, bool, error) {
	return logTermDerivativeViaCtx(nil, term, basis, D, fields...)
}

// logTermDerivativeViaCtx is logTermDerivativeVia with an optional per-verification memo. A nil
// context is exactly the previous behaviour.
func logTermDerivativeViaCtx(ctx *logVerifyContext, term LogTerm, basis *IntegralBasis, D *polynomial.DiffOperator, fields ...*polynomial.DifferentialField) (*AlgebraicFunction, bool, error) {
	if len(term.VerifyAs) == 0 {
		return ctx.dlogOf(term, basis, D, fields...)
	}
	if basis == nil || basis.Extension == nil {
		return nil, false, nil
	}
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	for _, sub := range term.VerifyAs {
		d, ok, err := ctx.dlogOf(sub, basis, D, fields...)
		if err != nil || !ok || d == nil {
			return nil, false, err
		}
		sum = sum.Add(d)
	}
	return sum, true, nil
}

// logTermDerivative computes the exact derivative contribution of one log term.
func logTermDerivative(term LogTerm, basis *IntegralBasis, D *polynomial.DiffOperator, fields ...*polynomial.DifferentialField) (*AlgebraicFunction, bool, error) {
	if term.IsArcsin {
		// d/dx arcsin(v) = v'/sqrt(1-v^2): the square root is not an element of the field,
		// so this shape cannot be differentiated here. Nothing can be concluded about it.
		return nil, false, nil
	}
	if term.IsArctan {
		// d/dx arctan(v) = v'/(1+v^2), and every factor IS in the field, so unlike arcsin
		// this shape is covered by the soundness gate.
		if term.Coeff == nil || term.Argument == nil || term.Argument.Rep == nil || term.Argument.Rep.IsZero() {
			return nil, false, nil
		}
		v := term.Argument
		dv, err := v.Deriv(D)
		if err != nil {
			return nil, false, nil
		}
		one := NewAlgebraicFunction(
			polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), v.Extension)
		denom := one.Add(v.Mul(v))
		if algebraicFunctionIsZero(denom) {
			return nil, false, nil
		}
		denomInv, err := denom.Inv()
		if err != nil {
			return nil, false, nil
		}
		return dv.Mul(denomInv).Scale(term.Coeff), true, nil
	}
	if term.CoeffPoly != nil {
		arg := term.AlgArgument
		if term.Argument != nil && term.Argument.Rep != nil && !term.Argument.Rep.IsZero() {
			arg = term.Argument.Rep
		}
		return algebraicLogTermDerivative(term.CoeffPoly, arg, term.RootCoeffPoly, basis, D, coefficientFieldArg(fields))
	}
	if term.Coeff == nil || term.Argument == nil || term.Argument.Rep == nil || term.Argument.Rep.IsZero() {
		return nil, false, nil
	}
	u := term.Argument
	du, err := u.Deriv(D)
	if err != nil {
		return nil, false, nil
	}
	uInv, err := u.Inv()
	if err != nil {
		return nil, false, nil
	}
	return du.Mul(uInv).Scale(term.Coeff), true, nil
}

// verifyLogPartDerivative checks Σ d/dx(terms) == h exactly.
//
//	verified=true:  exact equality — the log part is certified correct.
//	mismatch=true:  exact inequality — the construction is unsound/incomplete for h.
//	both false:     a term shape or step was unsupported; nothing can be concluded.
func verifyLogPartDerivative(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (verified bool, mismatch bool, err error) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil || D == nil {
		return false, false, nil
	}
	ctx := newLogVerifyContext()
	defer func() { mrlDebugf("dlog memo: %d hits, %d computed", ctx.hits, ctx.misses) }()
	ext := basis.Extension
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for ti, term := range terms {
		termStart := time.Now()
		// A term may carry a proven-equal representation that is cheaper to differentiate;
		// see LogTerm.VerifyAs. The exact comparison against h below is unchanged.
		d, ok, derr := logTermDerivativeViaCtx(ctx, term, basis, D, fields...)
		mrlDebugf("verify term %d/%d in %s (ok=%v err=%v)", ti+1, len(terms), time.Since(termStart), ok, derr)
		if derr != nil || !ok || d == nil {
			return false, false, nil
		}
		sum = sum.Add(d)
	}
	diff := sum.Add(h.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	// Reduce modulo the coefficient field's relations before deciding. Over K = ℚ(α) the residual
	// is zero only after m(α) is applied; the unreduced test rejects correct relative emissions.
	if algebraicFunctionIsZeroInField(diff, fields...) {
		return true, false, nil
	}
	// Diagnostic only: a mismatch that is an exact rational multiple of h is a NORMALIZATION
	// error (a missing 1/d, a double-counted embedding), which is a very different defect from a
	// structurally wrong log argument. Carries no behavior.
	for _, c := range []*big.Rat{
		big.NewRat(1, 2), big.NewRat(2, 1), big.NewRat(1, 3), big.NewRat(3, 1),
		big.NewRat(1, 4), big.NewRat(4, 1), big.NewRat(1, 6), big.NewRat(6, 1),
		big.NewRat(1, 8), big.NewRat(8, 1), big.NewRat(1, 16), big.NewRat(16, 1),
		big.NewRat(-1, 1), big.NewRat(1, 12), big.NewRat(12, 1), big.NewRat(2, 3), big.NewRat(3, 2),
	} {
		if algebraicFunctionIsZeroInField(sum.Add(h.Scale(polynomial.NewRationalConst(new(big.Rat).Neg(c)))), fields...) {
			mrlDebugf("verifyLogPartDerivative: MISMATCH is exactly sum = (%s)*h -- normalization", c.RatString())
			return false, true, nil
		}
	}
	mrlDebugf("verifyLogPartDerivative: MISMATCH not a rational multiple of h (terms=%d)", len(terms))
	return false, true, nil
}

// verifyNativeElementaryGeneratorLogTerms is the Phase-5 local soundness gate for
// Miller/principal-divisor generator emission. A certified generator proves the
// relevant divisor is principal; returning it as an ordinary LogTerm is only sound
// once the represented dlog sum is checked against the current reduced differential.
func verifyNativeElementaryGeneratorLogTerms(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (status string, verified bool, err error) {
	verified, mismatch, err := verifyLogPartDerivative(h, terms, basis, D, fields...)
	if err != nil {
		return "", false, err
	}
	if verified {
		return ElementaryGeneratorStatusEmitted, true, nil
	}
	if mismatch {
		return ElementaryGeneratorStatusMismatch, false, nil
	}
	return ElementaryGeneratorStatusUnverified, false, nil
}

// verifyLogPartDerivativeUnlessProven short-circuits ONLY when the caller holds a capability
// proving this exact obligation is already discharged. It exists so the skip decision is made
// from a capability rather than from a boolean a caller could set on a whim: the argument comes
// from verifiedLogPart.covers, which no code can satisfy without possessing the objects that
// were actually verified.
func verifyLogPartDerivativeUnlessProven(
	proven bool,
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (verified bool, mismatch bool, err error) {
	if proven {
		return true, false, nil
	}
	return verifyLogPartDerivative(h, terms, basis, D, fields...)
}

// certifyNativeElementaryGeneratorLogTerms is verifyNativeElementaryGeneratorLogTerms plus the
// exact-proof capability. It performs the identical proof; the extra return is the capability,
// non-nil only when that proof succeeded.
func certifyNativeElementaryGeneratorLogTerms(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (proof *verifiedLogPart, status string, verified bool, err error) {
	proof, verified, mismatch, err := certifyLogPartDerivative(h, terms, basis, D, fields...)
	if err != nil {
		return nil, "", false, err
	}
	if verified {
		return proof, ElementaryGeneratorStatusEmitted, true, nil
	}
	if mismatch {
		return nil, ElementaryGeneratorStatusMismatch, false, nil
	}
	return nil, ElementaryGeneratorStatusUnverified, false, nil
}

// algebraicFunctionIsZeroInField is algebraicFunctionIsZero with the coefficient field's
// algebraic relations applied BEFORE the test.
//
// WHY THIS IS REQUIRED, NOT A RELAXATION. The coefficients live in K[x] = ℚ[x, α]/(m(α)), not in
// ℚ[x, α]. Simplify() only cancels a gcd over ℚ[x, α], so an element that IS zero in K can survive
// as a nonzero representative — a multiple of m(α) is zero in K and nonzero in ℚ[x, α]. Testing
// the unreduced representative therefore reports "nonzero" for a genuine zero.
//
// This is the same defect G8 already fixed once, on the modular-inversion acceptance test: "the
// invertibility check compares a*inv against 1, which over K holds only after the constant's
// relation applies, so an un-normalized check rejected a correct inverse." The log-part derivative
// gate had the same unreduced acceptance test, and on the 0e20 target it rejected a relative
// emission whose residual is zero in K coefficient-for-coefficient.
//
// FAIL-CLOSED. CertifyZeroInField returns Unknown when the reduction itself fails; that is
// reported here as NOT zero, so a verification can never pass on an uncertified reduction. Only an
// explicit ZeroInFieldZero certificate counts as zero.
func algebraicFunctionIsZeroInField(f *AlgebraicFunction, fields ...*polynomial.DifferentialField) bool {
	var field *polynomial.DifferentialField
	if len(fields) > 0 {
		field = fields[0]
	}
	if field == nil {
		return algebraicFunctionIsZero(f)
	}
	if f == nil || f.Rep == nil {
		return true
	}
	certifiedZero := func(rf *polynomial.RationalFunc) bool {
		if rf == nil {
			return true
		}
		// Fast path: plain reduction modulo the tower's relations settles most coefficients and
		// costs no modular inversion.
		if polynomial.CertifyZeroInField(rf, field).Status == polynomial.ZeroInFieldZero {
			return true
		}
		// Exact path: kNormalize puts the element in its canonical power basis over K, which is
		// what actually decides equality there — plain reduction alone misses K-zeros whose
		// constant is carried under a different variable presentation. It costs a modular
		// inversion, so it runs only after the cheap test has already declined.
		zero, err := kIsZero(rf, field)
		if err != nil {
			return false // fail closed: an undecided coefficient is never treated as zero
		}
		return zero
	}
	if !certifiedZero(f.Rep.Const) {
		return false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if !certifiedZero(t.Coeff) {
			return false
		}
	}
	return true
}

// algebraicFunctionIsZero tests exact zero-ness coefficient-wise with simplification.
func algebraicFunctionIsZero(f *AlgebraicFunction) bool {
	if f == nil || f.Rep == nil {
		return true
	}
	if f.Rep.Const != nil && !f.Rep.Const.Simplify().IsZero() {
		return false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.Simplify().IsZero() {
			return false
		}
	}
	return true
}

// verifiedLogPart is a CAPABILITY, not a flag.
//
// Its existence is itself the proof that verifyLogPartDerivative returned verified=true for
// exactly the terms it owns against exactly the target it owns. It has no exported fields, no
// exported constructor, and the only function that produces a non-nil value is
// certifyLogPartDerivative below — which mints one solely on a successful run of the unchanged
// exact proof. There is deliberately no way to assert "this is verified" without having run the
// verification: no boolean to set, no hash to match, no string to compare.
type verifiedLogPart struct {
	terms  []LogTerm
	target *AlgebraicFunction
}

// certifyLogPartDerivative runs the SAME exact proof as verifyLogPartDerivative and, only when
// that proof succeeds, returns the capability alongside the unchanged verdict.
func certifyLogPartDerivative(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (*verifiedLogPart, bool, bool, error) {
	verified, mismatch, err := verifyLogPartDerivative(h, terms, basis, D, fields...)
	if err != nil || !verified {
		return nil, verified, mismatch, err
	}
	// Own a private copy of the term slice so a later append/reslice by any holder of the
	// original cannot change what this capability claims to have proven.
	owned := make([]LogTerm, len(terms))
	copy(owned, terms)
	return &verifiedLogPart{terms: owned, target: h}, true, false, nil
}

// covers reports whether the completed proof this capability represents IS the obligation
// (h, terms) that a later gate is about to discharge.
//
// Identity, not similarity: the target must be the very object that was proven against, and
// every term must reference the very same immutable polynomial objects — in particular the same
// VerifyAs representation, which is what verifyLogPartDerivative actually differentiates when it
// is present. Anything reconstructed, re-derived or merely equal-looking fails and the caller
// runs the real proof.
func (v *verifiedLogPart) covers(h *AlgebraicFunction, terms []LogTerm) bool {
	if v == nil || h == nil || v.target != h || len(v.terms) != len(terms) {
		return false
	}
	for i := range terms {
		if !sameLogTermIdentity(v.terms[i], terms[i]) {
			return false
		}
	}
	return true
}

// sameLogTermIdentity compares the exact objects a proof depends on. Pointer identity is the
// point: it establishes that these are the same immutable values that were differentiated, which
// is strictly stronger than structural equality and cannot be satisfied by a rebuilt term.
func sameLogTermIdentity(a, b LogTerm) bool {
	if a.IsArcsin != b.IsArcsin ||
		a.Coeff != b.Coeff ||
		a.Argument != b.Argument ||
		a.CoeffPoly != b.CoeffPoly ||
		a.AlgArgument != b.AlgArgument ||
		a.RootCoeffPoly != b.RootCoeffPoly ||
		len(a.VerifyAs) != len(b.VerifyAs) {
		return false
	}
	for i := range a.VerifyAs {
		if !sameLogTermIdentity(a.VerifyAs[i], b.VerifyAs[i]) {
			return false
		}
	}
	return true
}

// logTermsCarryVerifyAs reports whether any term has a VerifyAs list, i.e. is differentiated
// through that representation instead of through its own argument (a term without one cannot have
// nested VerifyAs terms, so the top level is enough). The exact
// proof a verifiedLogPart records covers that representation, not the printed argument, so it can
// stand in for a second differentiation of the printed terms only when none of them has one.
func logTermsCarryVerifyAs(terms []LogTerm) bool {
	for _, t := range terms {
		if len(t.VerifyAs) > 0 {
			return true
		}
	}
	return false
}

// verifiedLogPartReuses counts how often a completed proof was consumed to SKIP recomputing the
// derivative of its terms (the quadratic trace completion in integrateWithFieldTracedRouted), so a
// test can prove that the reuse happened without timing anything.
var verifiedLogPartReuses atomic.Int64

// proofSink lets a caller of the log-part construction receive the exact-proof capability the
// producing route established, without changing IntegrateLogPart's public signature. A nil sink
// simply discards it, so every existing caller keeps today's behaviour.
type proofSink struct{ proof *verifiedLogPart }

func (s *proofSink) set(p *verifiedLogPart) {
	if s != nil {
		s.proof = p
	}
}

func (s *proofSink) get() *verifiedLogPart {
	if s == nil {
		return nil
	}
	return s.proof
}

// logVerifyContext memoizes the exact logarithmic derivative of a differentiated term for the
// lifetime of ONE verifyLogPartDerivative invocation.
//
// dlog(f) = f'/f does not depend on how many times f occurs, so a factor appearing in more than
// one VerifyAs list costs one exact derivative-and-inversion, not several. On
// ∫(1-x³)^(1/3)/(1-x+x²)dx the 29 VerifyAs occurrences reduce to 26 distinct factors, and the
// three repeats were measured at roughly 20 s of a 115 s verifier call.
//
// Scoped to one call: no package state, no cross-integral reuse, no locking, and the memo dies
// with the proof it served.
type logVerifyContext struct {
	buckets map[string][]dlogMemoEntry
	hits    int
	misses  int
}

type dlogMemoEntry struct {
	term LogTerm
	val  *AlgebraicFunction
	ok   bool
}

func newLogVerifyContext() *logVerifyContext {
	return &logVerifyContext{buckets: map[string][]dlogMemoEntry{}}
}

// dlogKey is a BUCKET hint only. Reuse is never decided by it: a bucket hit is followed by an
// exact structural equality test, so a collision costs a comparison and can never yield a wrong
// derivative.
func dlogKey(t LogTerm) string {
	s := ""
	if t.CoeffPoly != nil {
		s += t.CoeffPoly.String()
	}
	s += "|"
	if t.RootCoeffPoly != nil {
		s += t.RootCoeffPoly.String()
	}
	s += "|"
	if t.Coeff != nil {
		s += t.Coeff.String()
	}
	s += "|"
	if t.AlgArgument != nil {
		s += t.AlgArgument.String()
	}
	s += "|"
	if t.Argument != nil && t.Argument.Rep != nil {
		s += t.Argument.Rep.String()
	}
	return s
}

// exactSameDifferentiatedTerm decides reuse. Every component is compared by exact algebraic
// difference, never by rendered text, so two terms are treated as the same factor only when
// they are the same mathematical object.
func exactSameDifferentiatedTerm(a, b LogTerm) bool {
	if a.IsArcsin != b.IsArcsin || len(a.VerifyAs) != len(b.VerifyAs) {
		return false
	}
	if !exactSamePolyOverField(a.CoeffPoly, b.CoeffPoly) ||
		!exactSamePolyOverField(a.AlgArgument, b.AlgArgument) ||
		!exactSamePolyOverField(a.RootCoeffPoly, b.RootCoeffPoly) {
		return false
	}
	if (a.Coeff == nil) != (b.Coeff == nil) {
		return false
	}
	if a.Coeff != nil && !a.Coeff.Sub(b.Coeff).IsZero() {
		return false
	}
	if (a.Argument == nil) != (b.Argument == nil) {
		return false
	}
	if a.Argument != nil {
		if a.Argument.Extension != b.Argument.Extension {
			return false // different curve context: never share arithmetic
		}
		if !exactSamePolyOverField(a.Argument.Rep, b.Argument.Rep) {
			return false
		}
	}
	for i := range a.VerifyAs {
		if !exactSameDifferentiatedTerm(a.VerifyAs[i], b.VerifyAs[i]) {
			return false
		}
	}
	return true
}

func exactSamePolyOverField(a, b *polynomial.PolyOverField) bool {
	if (a == nil) != (b == nil) {
		return false
	}
	if a == nil {
		return true
	}
	if a == b {
		return true
	}
	return a.Sub(b).IsZero()
}

// dlogOf returns the exact derivative contribution of one differentiated term, computing it at
// most once per distinct factor within this verification.
func (c *logVerifyContext) dlogOf(
	term LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (*AlgebraicFunction, bool, error) {
	if c == nil {
		return logTermDerivative(term, basis, D, fields...)
	}
	key := dlogKey(term)
	for _, e := range c.buckets[key] {
		if exactSameDifferentiatedTerm(e.term, term) {
			c.hits++
			return e.val, e.ok, nil
		}
	}
	c.misses++
	val, ok, err := logTermDerivative(term, basis, D, fields...)
	if err != nil {
		return nil, false, err
	}
	c.buckets[key] = append(c.buckets[key], dlogMemoEntry{term: term, val: val, ok: ok})
	return val, ok, nil
}
