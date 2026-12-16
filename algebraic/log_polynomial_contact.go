package algebraic

import (
	"ferratica/polynomial"
	"math/big"
)

// polynomialContactBranchLine lifts the local branch to y+z*L(x), z^2=-p.
// Trager Ch.5 pp.271-272 identifies logarithmic residues with divisor orders;
// p.277 uses the norm to determine the finite zero support. In the space where
// L has no larger pole at infinity than y, deg(L)<=floor(deg(M)/2), matching
// M+p*L^2 at rho recursively determines every coefficient of L. These are
// exact local coefficients, not a numerical approximation: the complete norm
// is then checked, and the caller verifies the complete differential.
func polynomialContactBranchLine(m *polynomial.PolyOverField, p, c0, rho, affine *polynomial.RationalFunc, field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	if m == nil || m.Degree() < 4 || p == nil || c0 == nil || polynomial.IsZeroInField(c0, field) {
		return nil, false
	}
	mRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(m)
	if err != nil {
		return nil, false
	}
	canonical := func(r *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
		v, e := polynomial.CanonicalizeRationalFuncInConstantField(r, field)
		return v, e == nil && v != nil
	}
	// Keep the established affine generator whenever its finite support suffices.
	if contactNormHasOnlySelectedPole(mRF, p, affine, rho, m, field) {
		return nil, false
	}
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar(m.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
	delta := x.Sub(rho)
	line := c0
	power := polynomial.NewRationalOne()
	coeffs := []*polynomial.RationalFunc{c0}
	derivative := m
	factorial := big.NewInt(1)
	denominator := p.Mul(c0).Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))
	for n := 1; n <= m.Degree()/2; n++ {
		derivative = formalDerivativePolyOverField(derivative)
		factorial.Mul(factorial, big.NewInt(int64(n)))
		mn, e := evalPolyOverFieldAtRF(derivative, m.Var, rho)
		if e != nil {
			return nil, false
		}
		mn = mn.Mul(polynomial.NewRationalConst(new(big.Rat).SetFrac(big.NewInt(1), factorial)))
		convolution := polynomial.NewRationalZero()
		for j := 1; j < n; j++ {
			convolution = convolution.Add(coeffs[j].Mul(coeffs[n-j]))
		}
		cn, ok := canonical(mn.Add(p.Mul(convolution)).Neg().Div(denominator))
		if !ok {
			return nil, false
		}
		coeffs = append(coeffs, cn)
		power = power.Mul(delta)
		line, ok = canonical(line.Add(cn.Mul(power)))
		if !ok {
			return nil, false
		}
		if n >= 2 && contactNormHasOnlySelectedPole(mRF, p, line, rho, m, field) {
			return line, true
		}
	}
	return nil, false
}

// The only allowed finite norm zeros besides rho are branch points M=0.
// At those points L=0 too, so the conjugate logarithms' residues cancel.
func contactNormHasOnlySelectedPole(mRF, p, line, rho *polynomial.RationalFunc, m *polynomial.PolyOverField, field *polynomial.DifferentialField) bool {
	norm, err := polynomial.CanonicalizeRationalFuncInConstantField(mRF.Add(p.Mul(line.Mul(line))), field)
	if err != nil || norm == nil || norm.IsZero() || polyMVContainsVar(norm.Den, m.Var) {
		return false
	}
	remaining := polynomial.PolyMVToPolyOverField(norm.Num, m.Var)
	factor := polynomial.NewPolyOverFieldVar(m.Var).Sub(polynomial.NewPolyOverFieldConst(rho))
	order := 0
	for remaining.Degree() > 0 {
		q, r, e := polynomial.PolyDivideModuloField(remaining, factor, field)
		if e != nil || q == nil || r == nil {
			return false
		}
		if !r.IsZero() {
			break
		}
		order++
		remaining = q
	}
	if order < 2 {
		return false
	}
	for remaining.Degree() > 0 {
		g, e := polynomial.PolyGCDModuloField(remaining, m, field)
		if e != nil || g == nil || g.Degree() <= 0 {
			return false
		}
		q, r, e := polynomial.PolyDivideModuloField(remaining, g, field)
		if e != nil || q == nil || r == nil || !r.IsZero() {
			return false
		}
		remaining = q
	}
	return true
}
