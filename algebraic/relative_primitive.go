package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Phases 3-4 of implementation_plan_relative_residue_field_emission_and_verification.md: a
// certified primitive element for L/K, its minimal polynomial over K, and the coordinate map
// that expresses any element of L as a K-polynomial in it.
//
// The absolute analogue (kPrimitiveElement in elementary_generator_emission_k.go) searches for a
// theta with L = Q(theta) and produces a minimal polynomial of degree [L:Q]. Emitting with that
// makes the RootSum run over all [L:Q] embeddings, including those that move the coefficient
// field -- an absolute trace, which is the defect measured by
// TestEmittedDerivativeIsAbsoluteTraceInvariant. The relative version below produces a theta with
// L = K(theta) and a minimal polynomial of degree [L:K] whose coefficients lie in K, so the sum
// runs over exactly the embeddings that FIX K, as Bronstein Thm 3.2.4 requires.
//
// K-arithmetic reuses L's own certified arithmetic: phi(K) is a subfield of L, so sf.Mul and
// sf.Inv are already the right operations on K-elements represented as L-coordinate vectors. That
// avoids a second, parallel number-field implementation.

// baseCoords returns u's coordinates over the power basis 1, alpha, ..., alpha^{BaseDegree-1},
// or ok=false when u does not lie in phi(K). Relies on w_1 = 1 (see relativeCandidateElements).
func (r *RelativeResidueField) baseCoords(u []*big.Rat) ([]*big.Rat, bool) {
	coords, ok := r.KCoordinates(u)
	if !ok {
		return nil, false
	}
	for j := 1; j < len(coords); j++ {
		for _, v := range coords[j] {
			if v != nil && v.Sign() != 0 {
				return nil, false
			}
		}
	}
	return coords[0], true
}

// kElemFromBaseCoords rebuilds an element of phi(K) from its power-basis coordinates.
func (r *RelativeResidueField) kElemFromBaseCoords(c []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, r.AbsoluteDegree)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, ci := range c {
		if ci == nil || ci.Sign() == 0 || i >= len(r.BasePowers) {
			continue
		}
		kVecAddScaled(out, r.BasePowers[i], ci)
	}
	return out
}

// KElemToRationalFunc renders an element of phi(K) as a RationalFunc in the constant's variable,
// i.e. as sum_i c_i * alpha^i. This is how a K-coefficient reaches a PolyOverField.
func (r *RelativeResidueField) KElemToRationalFunc(u []*big.Rat) (*polynomial.RationalFunc, bool) {
	c, ok := r.baseCoords(u)
	if !ok {
		return nil, false
	}
	constVar := r.Emb.ConstVar
	if constVar == "" {
		return nil, false
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	alpha := polynomial.NewRationalFunc(polynomial.NewPolyVar(constVar), one)
	out := polynomial.NewRationalZero()
	pow := polynomial.NewRationalOne()
	for i := range c {
		if c[i] != nil && c[i].Sign() != 0 {
			out = out.Add(pow.Mul(polynomial.NewRationalConst(new(big.Rat).Set(c[i]))))
		}
		if i+1 < len(c) {
			pow = pow.Mul(alpha)
		}
	}
	return out, true
}

// solveOverK solves the m x m system A c = b, where every entry lies in phi(K) and is carried as
// an L-coordinate vector. Ordinary Gaussian elimination, with K-arithmetic supplied by L.
// ok=false when A is singular over K, which is exactly the statement that the supposed basis is
// not one.
func (r *RelativeResidueField) solveOverK(A [][][]*big.Rat, b [][]*big.Rat) ([][]*big.Rat, bool) {
	m := len(A)
	if m == 0 || len(b) != m {
		return nil, false
	}
	sf := r.SF
	// Work on copies.
	M := make([][][]*big.Rat, m)
	rhs := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		if len(A[i]) != m {
			return nil, false
		}
		M[i] = make([][]*big.Rat, m)
		for j := 0; j < m; j++ {
			M[i][j] = append([]*big.Rat(nil), A[i][j]...)
		}
		rhs[i] = append([]*big.Rat(nil), b[i]...)
	}

	for col := 0; col < m; col++ {
		pivot := -1
		for row := col; row < m; row++ {
			if !sf.IsZeroVec(M[row][col]) {
				pivot = row
				break
			}
		}
		if pivot == -1 {
			return nil, false
		}
		M[col], M[pivot] = M[pivot], M[col]
		rhs[col], rhs[pivot] = rhs[pivot], rhs[col]

		inv, ok := sf.Inv(M[col][col])
		if !ok {
			return nil, false
		}
		for j := col; j < m; j++ {
			p, okMul := sf.Mul(inv, M[col][j])
			if !okMul {
				return nil, false
			}
			M[col][j] = p
		}
		p, okMul := sf.Mul(inv, rhs[col])
		if !okMul {
			return nil, false
		}
		rhs[col] = p

		for row := 0; row < m; row++ {
			if row == col || sf.IsZeroVec(M[row][col]) {
				continue
			}
			f := M[row][col]
			for j := col; j < m; j++ {
				t, okT := sf.Mul(f, M[col][j])
				if !okT {
					return nil, false
				}
				M[row][j] = kVecSub(M[row][j], t)
			}
			t, okT := sf.Mul(f, rhs[col])
			if !okT {
				return nil, false
			}
			rhs[row] = kVecSub(rhs[row], t)
		}
	}
	return rhs, true
}

// relativePowers returns theta^0 .. theta^n as L-coordinate vectors.
func (r *RelativeResidueField) relativePowers(theta []*big.Rat, n int) ([][]*big.Rat, bool) {
	out := make([][]*big.Rat, 0, n+1)
	cur := r.SF.One()
	out = append(out, cur)
	for i := 1; i <= n; i++ {
		next, ok := r.SF.Mul(cur, theta)
		if !ok {
			return nil, false
		}
		out = append(out, next)
		cur = next
	}
	return out, true
}

// relativePowerMatrix builds the [L:K] x [L:K] matrix over K whose column i is the K-coordinate
// vector of theta^i. theta is primitive for L/K exactly when this matrix is invertible over K.
func (r *RelativeResidueField) relativePowerMatrix(powers [][]*big.Rat) ([][][]*big.Rat, bool) {
	m := r.RelativeDegree
	A := make([][][]*big.Rat, m)
	for row := 0; row < m; row++ {
		A[row] = make([][]*big.Rat, m)
	}
	for col := 0; col < m; col++ {
		coords, ok := r.KCoordinates(powers[col])
		if !ok {
			return nil, false
		}
		for row := 0; row < m; row++ {
			A[row][col] = r.kElemFromBaseCoords(coords[row])
		}
	}
	return A, true
}

// RelativePrimitiveElement finds theta with L = K(theta), returning theta, its powers
// theta^0..theta^{[L:K]}, and a solver expressing any u in L as sum_i c_i theta^i with c_i in K
// (each c_i returned as an L-vector inside phi(K)).
//
// Candidates are the relative basis elements first, then small integer combinations of them. By
// the primitive element theorem such a theta exists; non-primitive combinations lie in the
// finitely many intermediate fields of L/K, so a small box suffices in practice. The search
// declines rather than looping when the box is exhausted, and never returns an uncertified theta:
// acceptance IS invertibility of the power matrix over K.
func (r *RelativeResidueField) RelativePrimitiveElement() ([]*big.Rat, [][]*big.Rat, func([]*big.Rat) ([][]*big.Rat, bool), bool) {
	m := r.RelativeDegree
	if m < 1 {
		return nil, nil, nil, false
	}
	attempt := func(theta []*big.Rat) ([][]*big.Rat, func([]*big.Rat) ([][]*big.Rat, bool), bool) {
		if theta == nil || r.SF.IsZeroVec(theta) {
			return nil, nil, false
		}
		powers, ok := r.relativePowers(theta, m)
		if !ok {
			return nil, nil, false
		}
		A, ok := r.relativePowerMatrix(powers)
		if !ok {
			return nil, nil, false
		}
		// Invertibility test: solve against the identity's coordinate vector. A singular A makes
		// solveOverK fail, which is precisely "theta is not primitive for L/K".
		probe, ok := r.kCoordsAsKElems(r.SF.One())
		if !ok {
			return nil, nil, false
		}
		if _, ok := r.solveOverK(A, probe); !ok {
			return nil, nil, false
		}
		express := func(u []*big.Rat) ([][]*big.Rat, bool) {
			b, ok := r.kCoordsAsKElems(u)
			if !ok {
				return nil, false
			}
			return r.solveOverK(A, b)
		}
		return powers, express, true
	}

	for _, w := range r.RelativeBasis {
		if powers, express, ok := attempt(w); ok {
			return w, powers, express, true
		}
	}
	const bound = 6
	coeffs := make([]int, len(r.RelativeBasis))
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
		theta := make([]*big.Rat, r.AbsoluteDegree)
		for i := range theta {
			theta[i] = new(big.Rat)
		}
		for i, c := range coeffs {
			if c == 0 {
				continue
			}
			kVecAddScaled(theta, r.RelativeBasis[i], new(big.Rat).SetInt64(int64(c)))
		}
		if powers, express, ok := attempt(theta); ok {
			return theta, powers, express, true
		}
	}
}

// kCoordsAsKElems returns u's K-coordinates with each component rebuilt as an element of phi(K).
func (r *RelativeResidueField) kCoordsAsKElems(u []*big.Rat) ([][]*big.Rat, bool) {
	coords, ok := r.KCoordinates(u)
	if !ok {
		return nil, false
	}
	out := make([][]*big.Rat, len(coords))
	for j, c := range coords {
		out[j] = r.kElemFromBaseCoords(c)
	}
	return out, true
}

// RelativeMinimalPolynomial returns the minimal polynomial of theta over K, as a monic
// PolyOverField of degree [L:K] in zVar whose coefficients are K-valued RationalFuncs.
//
// It is obtained from theta^{[L:K]} expressed in the power basis: if
// theta^m = sum_{i<m} a_i theta^i then P(z) = z^m - sum_{i<m} a_i z^i.
func (r *RelativeResidueField) RelativeMinimalPolynomial(
	powers [][]*big.Rat,
	express func([]*big.Rat) ([][]*big.Rat, bool),
	zVar string,
) (*polynomial.PolyOverField, error) {
	m := r.RelativeDegree
	if m < 1 || len(powers) <= m || express == nil {
		return nil, fmt.Errorf("RelativeMinimalPolynomial: incomplete power basis")
	}
	a, ok := express(powers[m])
	if !ok {
		return nil, fmt.Errorf("RelativeMinimalPolynomial: theta^%d is not expressible over K", m)
	}
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	P := polynomial.NewPolyOverFieldMonomial(zVar, one, m)
	for i := 0; i < m && i < len(a); i++ {
		if r.SF.IsZeroVec(a[i]) {
			continue
		}
		coeff, okC := r.KElemToRationalFunc(a[i])
		if !okC {
			return nil, fmt.Errorf("RelativeMinimalPolynomial: coefficient %d does not lie in K", i)
		}
		P = P.Sub(polynomial.NewPolyOverFieldMonomial(zVar, coeff, i))
	}
	return P, nil
}

// kCoeffsToPolyOverField builds sum_i c_i * zVar^i as a PolyOverField whose coefficients are
// K-valued RationalFuncs. This is how a relative RootSum coefficient c(z) in K[z] is rendered.
func (r *RelativeResidueField) kCoeffsToPolyOverField(c [][]*big.Rat, zVar string) (*polynomial.PolyOverField, bool) {
	out := polynomial.NewPolyOverFieldZero()
	for i, ci := range c {
		if ci == nil || r.SF.IsZeroVec(ci) {
			continue
		}
		rf, ok := r.KElemToRationalFunc(ci)
		if !ok {
			return nil, false
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(zVar, rf, i))
	}
	return out, true
}

// kCoeffsToPolyMV builds sum_i c_i * zVar^i as a PolyMV in the variables {zVar, constVar}.
//
// A K-coefficient c_i = sum_j b_ij alpha^j contributes the monomials b_ij * constVar^j * zVar^i,
// all with rational coefficients, so the result is an ordinary multivariate polynomial over Q in
// two variables. That is exactly the representation the log argument needs: substituting a root
// of the relative minimal polynomial for zVar leaves constVar in place as the coefficient field.
func (r *RelativeResidueField) kCoeffsToPolyMV(c [][]*big.Rat, zVar string) (*polynomial.PolyMV, bool) {
	constVar := r.Emb.ConstVar
	if constVar == "" {
		return nil, false
	}
	out := polynomial.NewPolyConst(big.NewRat(0, 1))
	z := polynomial.NewPolyVar(zVar)
	alpha := polynomial.NewPolyVar(constVar)

	zPow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for i, ci := range c {
		if ci != nil && !r.SF.IsZeroVec(ci) {
			b, ok := r.baseCoords(ci)
			if !ok {
				return nil, false
			}
			aPow := polynomial.NewPolyConst(big.NewRat(1, 1))
			for j := range b {
				if b[j] != nil && b[j].Sign() != 0 {
					out = out.Add(polynomial.NewPolyConst(new(big.Rat).Set(b[j])).Mul(aPow).Mul(zPow))
				}
				if j+1 < len(b) {
					aPow = aPow.Mul(alpha)
				}
			}
		}
		if i+1 < len(c) {
			zPow = zPow.Mul(z)
		}
	}
	return out, true
}

// RelativeTrace returns Tr_{L/K}(u), computed as the trace of the K-linear multiplication map
// x -> u*x on the certified K-basis. For a separable extension this equals the sum of u's
// conjugates over the embeddings FIXING K -- which is the whole point: Tr_{L/Q} would instead sum
// over embeddings that move the coefficient field.
func (r *RelativeResidueField) RelativeTrace(u []*big.Rat) ([]*big.Rat, bool) {
	acc := make([]*big.Rat, r.BaseDegree)
	for i := range acc {
		acc[i] = new(big.Rat)
	}
	for j, w := range r.RelativeBasis {
		prod, ok := r.SF.Mul(u, w)
		if !ok {
			return nil, false
		}
		coords, ok := r.KCoordinates(prod)
		if !ok {
			return nil, false
		}
		for i := 0; i < r.BaseDegree && i < len(coords[j]); i++ {
			if coords[j][i] != nil {
				acc[i].Add(acc[i], coords[j][i])
			}
		}
	}
	return r.kElemFromBaseCoords(acc), true
}
