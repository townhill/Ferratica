package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// SqrtTower models a multiquadratic Liouvillian extension of the base field:
//
//	K ⊂ K(α1) ⊂ K(α1,α2) ⊂ ...
//
// where αi^2 = Δi and each Δi lies in the prefix tower K(α1,...,α_{i-1}).
//
// Elements are represented on the basis { ∏_{i∈S} αi } for S ⊆ {1..k},
// with coefficients in the base rational function field.
type SqrtTower struct {
	BaseVar string
	D       *polynomial.DiffOperator

	// Deltas[i] is Δ_{i+1}, stored as an element in the prefix tower.
	Deltas []*SqrtTowerElem
	// Lambdas[i] is λ_{i+1} = D(Δ)/(2Δ), stored as an element in the prefix tower.
	Lambdas []*SqrtTowerElem

	// prefixes[k] points to the canonical prefix tower of length k.
	prefixes []*SqrtTower
}

func NewSqrtTower(baseVar string, D *polynomial.DiffOperator) (*SqrtTower, error) {
	if baseVar == "" {
		return nil, fmt.Errorf("NewSqrtTower: empty base variable")
	}
	if D == nil {
		return nil, fmt.Errorf("NewSqrtTower: nil derivation")
	}
	t := &SqrtTower{
		BaseVar: baseVar,
		D:       D,
		Deltas:  nil,
		Lambdas: nil,
	}
	t.prefixes = []*SqrtTower{t}
	return t, nil
}

func (t *SqrtTower) Dim() int {
	if t == nil {
		return 0
	}
	return 1 << len(t.Deltas)
}

func (t *SqrtTower) Adjoin(delta *polynomial.RationalFunc) (*SqrtTower, bool, error) {
	if t == nil {
		return nil, false, fmt.Errorf("SqrtTower.Adjoin: nil tower")
	}
	delta = valueOrZero(delta).Simplify()
	if delta.IsZero() {
		return nil, false, fmt.Errorf("SqrtTower.Adjoin: delta is zero")
	}

	elem := NewSqrtTowerElemFromRF(t, delta)
	return t.AdjoinElem(elem)
}

// AdjoinElem adjoins a new quadratic generator with square Δ in the current tower.
// The delta element must live in the current tower.
func (t *SqrtTower) AdjoinElem(delta *SqrtTowerElem) (*SqrtTower, bool, error) {
	if t == nil {
		return nil, false, fmt.Errorf("SqrtTower.AdjoinElem: nil tower")
	}
	if delta == nil {
		return nil, false, fmt.Errorf("SqrtTower.AdjoinElem: nil delta")
	}
	if delta.Tower != t {
		return nil, false, fmt.Errorf("SqrtTower.AdjoinElem: delta must belong to the current tower")
	}
	if delta.IsZero() {
		return nil, false, fmt.Errorf("SqrtTower.AdjoinElem: delta is zero")
	}
	delta = delta.Copy().Simplify()

	// For base-only towers with base-only delta, preserve the squareclass checks.
	if t.isBaseOnlyTower() && isBaseOnly(delta) {
		deltaRF := valueOrZero(delta.coeffs[0])
		deltaNorm, key := normalizeDelta(deltaRF)
		if t.isRepresentableInTowerBase(deltaNorm) {
			return t, false, nil
		}
		for _, d := range t.Deltas {
			if d == nil || !isBaseOnly(d) {
				continue
			}
			dRF := valueOrZero(d.coeffs[0])
			_, dKey := normalizeDelta(dRF)
			if dKey == key {
				return t, false, nil
			}
			quotient := deltaNorm.Div(dRF).Simplify()
			if isSquareInBase(quotient) {
				return t, false, nil
			}
		}
	}

	// Compute lambda = D(delta)/(2*delta).
	dDelta, err := delta.Deriv()
	if err != nil {
		return nil, false, err
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	halfElem := NewSqrtTowerElemFromRF(t, half)
	lambda, err := dDelta.Div(delta)
	if err != nil {
		return nil, false, err
	}
	lambda, err = lambda.Mul(halfElem)
	if err != nil {
		return nil, false, err
	}

	out := &SqrtTower{
		BaseVar: t.BaseVar,
		D:       t.D,
		Deltas:  append(append([]*SqrtTowerElem{}, t.Deltas...), delta),
		Lambdas: append(append([]*SqrtTowerElem{}, t.Lambdas...), lambda),
	}
	if t.prefixes != nil {
		out.prefixes = append(append([]*SqrtTower{}, t.prefixes...), out)
	} else {
		out.prefixes = []*SqrtTower{out}
	}
	return out, true, nil
}

// normalizeDelta returns the squareclass representative of a rational function.
// In K*/(K*)², the squareclass of n/d equals the squareclass of n*d (since n/d = (n*d)/(d²)).
// We extract squarefree kernels of both and multiply them together.
// This ensures Δ and c²Δ map to the same canonical form, and also x and 1/x map to x.
func normalizeDelta(r *polynomial.RationalFunc) (*polynomial.RationalFunc, string) {
	if r == nil || r.IsZero() {
		return polynomial.NewRationalZero(), "0"
	}
	r = r.Simplify()

	// Extract squarefree kernels of numerator and denominator
	numKernel := squarefreeKernel(r.Num)
	denKernel := squarefreeKernel(r.Den)

	// The squareclass of n/d equals the squareclass of n*d
	// So we multiply the kernels and normalize to a polynomial over 1
	product := numKernel.Mul(denKernel)
	product = product.PrimitivePart()

	// Normalize sign: ensure positive leading coefficient
	if product.Sign() < 0 {
		product = product.Neg()
	}
	if product.IsZero() || product.IsOne() {
		// If the product is 1, the original was a square; represent as constant 1
		return polynomial.NewRationalOne(), "1"
	}

	result := polynomial.NewRationalFunc(product, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return result, result.String()
}

// squarefreeKernel extracts the squarefree part of a polynomial.
// Given p = c * p1 * p2^2 * p3^3 * ..., returns p1 * p3 * ... (odd-exponent factors).
// Uses Yun's algorithm.
func squarefreeKernel(p *polynomial.PolyMV) *polynomial.PolyMV {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyZero()
	}
	if p.IsConstant() {
		// For simplest result, treat constants as units (ignore squares in constants for now,
		// or handle signs).
		if p.Const.Sign() < 0 {
			return polynomial.NewPolyConst(big.NewRat(-1, 1))
		}
		return polynomial.NewPolyConst(big.NewRat(1, 1))
	}

	// 1. P' = deriv(P)
	pPrime := polyMVDeriv(p)
	if pPrime.IsZero() {
		return polynomial.NewPolyConst(big.NewRat(1, 1))
	}

	// 2. G = gcd(P, P')
	g := polynomial.PolyMVGCD(p, pPrime)

	// 3. C = P / G
	c, err := polynomial.PolyMVExactDiv(p, g)
	if err != nil {
		// Fallback
		return p.PrimitivePart()
	}

	// 4. D = P' / G - deriv(C)
	pPrimeOverG, err := polynomial.PolyMVExactDiv(pPrime, g)
	if err != nil {
		return p.PrimitivePart()
	}
	diffC := polyMVDeriv(c)
	d := pPrimeOverG.Sub(diffC)

	res := polynomial.NewPolyConst(big.NewRat(1, 1))
	i := 1

	for !c.IsConstant() {
		// Si = gcd(C, D)
		si := polynomial.PolyMVGCD(c, d)

		// Accumulate odd factors
		if i%2 == 1 {
			res = res.Mul(si)
		}

		// C = C / Si
		cNew, err := polynomial.PolyMVExactDiv(c, si)
		if err != nil {
			break
		}
		c = cNew

		// D = D / Si - deriv(C)
		dOverSi, err := polynomial.PolyMVExactDiv(d, si)
		if err != nil {
			break
		}
		diffC = polyMVDeriv(c)
		d = dOverSi.Sub(diffC)

		i++
	}

	// Normalize sign
	if res.Sign() < 0 {
		res = res.Neg()
	}
	return res
}

// polyMVDeriv computes the derivative of a PolyMV with respect to its main variable.
func polyMVDeriv(p *polynomial.PolyMV) *polynomial.PolyMV {
	if p == nil || p.IsZero() || p.IsConstant() {
		return polynomial.NewPolyZero()
	}

	result := polynomial.NewPolyZero()
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp > 0 && t.Coeff != nil && !t.Coeff.IsZero() {
			// d/dx (c * x^n) = n * c * x^(n-1)
			newCoeff := t.Coeff.Mul(polynomial.NewPolyConst(big.NewRat(int64(t.Exp), 1)))
			if t.Exp == 1 {
				result = result.Add(newCoeff)
			} else {
				term := polynomial.NewPolyMVTerm(p.Var, t.Exp-1).Mul(newCoeff)
				result = result.Add(term)
			}
		}
	}
	return result
}

// isSquareInBase checks if r is a perfect square in the base field K = Q(x).
// A rational function is a square iff both numerator and denominator have even
// multiplicities for all irreducible factors.
func isSquareInBase(r *polynomial.RationalFunc) bool {
	if r == nil || r.IsZero() {
		return true // 0 is trivially 0^2
	}
	r = r.Simplify()

	// Check if squarefree kernels are both constants (meaning all factors have even multiplicity)
	numKernel := squarefreeKernel(r.Num)
	denKernel := squarefreeKernel(r.Den)

	// If both kernels are ±1, the original is a perfect square
	return numKernel.IsConstant() && denKernel.IsConstant() &&
		numKernel.Const.Num().CmpAbs(big.NewInt(1)) == 0 &&
		denKernel.Const.Num().CmpAbs(big.NewInt(1)) == 0 &&
		numKernel.Const.Denom().Cmp(big.NewInt(1)) == 0 &&
		denKernel.Const.Denom().Cmp(big.NewInt(1)) == 0
}

func (t *SqrtTower) isBaseOnlyTower() bool {
	if t == nil {
		return true
	}
	for _, d := range t.Deltas {
		if d == nil || !isBaseOnly(d) {
			return false
		}
	}
	return true
}

func (t *SqrtTower) baseDeltas() []*polynomial.RationalFunc {
	if t == nil || len(t.Deltas) == 0 {
		return nil
	}
	out := make([]*polynomial.RationalFunc, len(t.Deltas))
	for i, d := range t.Deltas {
		if d == nil || len(d.coeffs) == 0 {
			out[i] = polynomial.NewRationalZero()
			continue
		}
		out[i] = valueOrZero(d.coeffs[0])
	}
	return out
}

// isRepresentableInTowerBase checks if √Δ is already representable in a base-only tower.
// This is true if Δ / (product of some subset of existing Δᵢ) is a square in the base field.
func (t *SqrtTower) isRepresentableInTowerBase(delta *polynomial.RationalFunc) bool {
	if t == nil || delta == nil || delta.IsZero() {
		return false
	}
	if !t.isBaseOnlyTower() {
		return false
	}

	// Normalize delta to squareclass representative
	deltaN, _ := normalizeDelta(delta)

	// Check if delta itself is a square (mask = 0)
	if isSquareInBase(deltaN) {
		return true
	}

	deltas := t.baseDeltas()
	n := 1 << len(deltas)
	for mask := 1; mask < n; mask++ {
		prod := polynomial.NewRationalOne()
		for i := 0; i < len(deltas); i++ {
			if (mask>>i)&1 == 1 {
				prod = prod.Mul(deltas[i])
			}
		}
		if prod.IsZero() {
			continue
		}
		quotient := deltaN.Div(prod).Simplify()
		if isSquareInBase(quotient) {
			return true
		}
	}

	return false
}

// SqrtTowerElem is an element of the multiquadratic tower.
// coeffs[mask] multiplies the basis monomial ∏_{i∈mask} α_i.
type SqrtTowerElem struct {
	Tower  *SqrtTower
	coeffs []*polynomial.RationalFunc
}

func NewSqrtTowerElemZero(t *SqrtTower) *SqrtTowerElem {
	n := 1
	if t != nil {
		n = t.Dim()
	}
	c := make([]*polynomial.RationalFunc, n)
	for i := range c {
		c[i] = polynomial.NewRationalZero()
	}
	return &SqrtTowerElem{Tower: t, coeffs: c}
}

func NewSqrtTowerElemFromRF(t *SqrtTower, r *polynomial.RationalFunc) *SqrtTowerElem {
	e := NewSqrtTowerElemZero(t)
	e.coeffs[0] = valueOrZero(r)
	return e
}

func (e *SqrtTowerElem) Copy() *SqrtTowerElem {
	if e == nil {
		return nil
	}
	out := &SqrtTowerElem{Tower: e.Tower, coeffs: make([]*polynomial.RationalFunc, len(e.coeffs))}
	for i := range e.coeffs {
		out.coeffs[i] = valueOrZero(e.coeffs[i])
	}
	return out
}

func (e *SqrtTowerElem) IsZero() bool {
	if e == nil {
		return true
	}
	for _, c := range e.coeffs {
		if c != nil && !c.IsZero() {
			return false
		}
	}
	return true
}

func (e *SqrtTowerElem) Simplify() *SqrtTowerElem {
	if e == nil {
		return nil
	}
	for i := range e.coeffs {
		e.coeffs[i] = valueOrZero(e.coeffs[i]).Simplify()
	}
	return e
}

func (e *SqrtTowerElem) Add(f *SqrtTowerElem) (*SqrtTowerElem, error) {
	if e == nil {
		return f.Copy(), nil
	}
	if f == nil {
		return e.Copy(), nil
	}
	if e.Tower != f.Tower {
		return nil, fmt.Errorf("SqrtTowerElem.Add: mismatched towers")
	}
	out := NewSqrtTowerElemZero(e.Tower)
	for i := range out.coeffs {
		out.coeffs[i] = valueOrZero(e.coeffs[i]).Add(valueOrZero(f.coeffs[i]))
	}
	return out.Simplify(), nil
}

func (e *SqrtTowerElem) Sub(f *SqrtTowerElem) (*SqrtTowerElem, error) {
	if f == nil {
		return e.Copy(), nil
	}
	neg := f.Neg()
	return e.Add(neg)
}

func (e *SqrtTowerElem) Neg() *SqrtTowerElem {
	if e == nil {
		return nil
	}
	out := NewSqrtTowerElemZero(e.Tower)
	for i := range out.coeffs {
		out.coeffs[i] = valueOrZero(e.coeffs[i]).Neg()
	}
	return out
}

func (e *SqrtTowerElem) Mul(f *SqrtTowerElem) (*SqrtTowerElem, error) {
	if e == nil || e.IsZero() || f == nil || f.IsZero() {
		return NewSqrtTowerElemZero(e.Tower), nil
	}
	if e.Tower != f.Tower {
		return nil, fmt.Errorf("SqrtTowerElem.Mul: mismatched towers")
	}
	t := e.Tower
	if t == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Mul: missing tower")
	}
	k := len(t.Deltas)
	if k == 0 {
		if len(e.coeffs) == 0 || len(f.coeffs) == 0 {
			return nil, fmt.Errorf("SqrtTowerElem.Mul: empty coefficients")
		}
		return NewSqrtTowerElemFromRF(t, valueOrZero(e.coeffs[0]).Mul(valueOrZero(f.coeffs[0]))), nil
	}

	sub, err := t.Prefix(k - 1)
	if err != nil {
		return nil, err
	}
	u1, v1 := splitTowerElemTop(e, sub, k-1)
	u2, v2 := splitTowerElemTop(f, sub, k-1)

	u1u2, err := u1.Mul(u2)
	if err != nil {
		return nil, err
	}
	v1v2, err := v1.Mul(v2)
	if err != nil {
		return nil, err
	}
	delta := t.Deltas[k-1]
	if delta == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Mul: missing delta for level %d", k-1)
	}
	v1v2Delta, err := v1v2.Mul(delta)
	if err != nil {
		return nil, err
	}
	low, err := u1u2.Add(v1v2Delta)
	if err != nil {
		return nil, err
	}

	u1v2, err := u1.Mul(v2)
	if err != nil {
		return nil, err
	}
	v1u2, err := v1.Mul(u2)
	if err != nil {
		return nil, err
	}
	high, err := u1v2.Add(v1u2)
	if err != nil {
		return nil, err
	}

	return mergeTowerElemTop(low, high, t, k-1).Simplify(), nil
}

func (e *SqrtTowerElem) Inv() (*SqrtTowerElem, error) {
	if e == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Inv: nil element")
	}
	if e.Tower == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Inv: missing tower")
	}
	if e.IsZero() {
		return nil, fmt.Errorf("SqrtTowerElem.Inv: division by zero")
	}

	t := e.Tower
	k := len(t.Deltas)
	if k == 0 {
		if len(e.coeffs) == 0 {
			return nil, fmt.Errorf("SqrtTowerElem.Inv: empty coefficients")
		}
		return NewSqrtTowerElemFromRF(t, valueOrZero(e.coeffs[0]).Inv()), nil
	}

	subTower, err := t.Prefix(k - 1)
	if err != nil {
		return nil, err
	}
	u, v := splitTowerElemTop(e, subTower, k-1)

	u2, err := u.Mul(u)
	if err != nil {
		return nil, err
	}
	v2, err := v.Mul(v)
	if err != nil {
		return nil, err
	}
	delta := t.Deltas[k-1]
	if delta == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Inv: missing delta for level %d", k-1)
	}
	v2Delta, err := v2.Mul(delta)
	if err != nil {
		return nil, err
	}
	denom, err := u2.Sub(v2Delta)
	if err != nil {
		return nil, err
	}
	denomInv, err := denom.Inv()
	if err != nil {
		return nil, err
	}
	denomInvFull := embedPrefixElem(denomInv, t)

	numer := NewSqrtTowerElemZero(t)
	subDim := subTower.Dim()
	for mask := 0; mask < subDim; mask++ {
		numer.coeffs[mask] = valueOrZero(u.coeffs[mask])
		numer.coeffs[mask|(1<<(k-1))] = valueOrZero(v.coeffs[mask]).Neg()
	}
	numer = numer.Simplify()

	return numer.Mul(denomInvFull)
}

func (e *SqrtTowerElem) Div(f *SqrtTowerElem) (*SqrtTowerElem, error) {
	if f == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Div: nil divisor")
	}
	inv, err := f.Inv()
	if err != nil {
		return nil, err
	}
	return e.Mul(inv)
}

func (e *SqrtTowerElem) Deriv() (*SqrtTowerElem, error) {
	if e == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Deriv: nil element")
	}
	if e.Tower == nil || e.Tower.D == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Deriv: missing tower/derivation")
	}
	if e.IsZero() {
		return NewSqrtTowerElemZero(e.Tower), nil
	}

	t := e.Tower
	k := len(t.Deltas)
	if k == 0 {
		if len(e.coeffs) == 0 {
			return nil, fmt.Errorf("SqrtTowerElem.Deriv: empty coefficients")
		}
		dc := t.D.DerivRationalFunc(valueOrZero(e.coeffs[0]))
		return NewSqrtTowerElemFromRF(t, valueOrZero(dc)), nil
	}

	sub, err := t.Prefix(k - 1)
	if err != nil {
		return nil, err
	}
	u, v := splitTowerElemTop(e, sub, k-1)

	du, err := u.Deriv()
	if err != nil {
		return nil, err
	}
	dv, err := v.Deriv()
	if err != nil {
		return nil, err
	}
	lambda := t.Lambdas[k-1]
	if lambda == nil {
		return nil, fmt.Errorf("SqrtTowerElem.Deriv: missing lambda for level %d", k-1)
	}
	vLambda, err := v.Mul(lambda)
	if err != nil {
		return nil, err
	}
	dvPlus, err := dv.Add(vLambda)
	if err != nil {
		return nil, err
	}

	return mergeTowerElemTop(du, dvPlus, t, k-1).Simplify(), nil
}

func (t *SqrtTower) Prefix(k int) (*SqrtTower, error) {
	if t == nil {
		return nil, fmt.Errorf("SqrtTower.Prefix: nil tower")
	}
	if k < 0 || k > len(t.Deltas) {
		return nil, fmt.Errorf("SqrtTower.Prefix: invalid prefix length %d", k)
	}
	if k == len(t.Deltas) {
		return t, nil
	}
	if t.prefixes != nil && k < len(t.prefixes) {
		return t.prefixes[k], nil
	}
	out := &SqrtTower{
		BaseVar: t.BaseVar,
		D:       t.D,
		Deltas:  append([]*SqrtTowerElem{}, t.Deltas[:k]...),
		Lambdas: append([]*SqrtTowerElem{}, t.Lambdas[:k]...),
	}
	out.prefixes = []*SqrtTower{out}
	return out, nil
}

func splitTowerElemTop(e *SqrtTowerElem, subTower *SqrtTower, idx int) (*SqrtTowerElem, *SqrtTowerElem) {
	u := NewSqrtTowerElemZero(subTower)
	v := NewSqrtTowerElemZero(subTower)
	subDim := subTower.Dim()
	for mask := 0; mask < subDim; mask++ {
		u.coeffs[mask] = valueOrZero(e.coeffs[mask])
		v.coeffs[mask] = valueOrZero(e.coeffs[mask|(1<<idx)])
	}
	return u, v
}

func mergeTowerElemTop(u, v *SqrtTowerElem, full *SqrtTower, idx int) *SqrtTowerElem {
	out := NewSqrtTowerElemZero(full)
	if full == nil {
		return out
	}
	subDim := 1
	if full != nil {
		subDim = full.Dim() >> 1
	}
	if u != nil {
		for mask := 0; mask < subDim && mask < len(u.coeffs); mask++ {
			out.coeffs[mask] = valueOrZero(u.coeffs[mask])
		}
	}
	if v != nil {
		for mask := 0; mask < subDim && mask < len(v.coeffs); mask++ {
			out.coeffs[mask|(1<<idx)] = valueOrZero(v.coeffs[mask])
		}
	}
	return out.Simplify()
}

func embedPrefixElem(e *SqrtTowerElem, full *SqrtTower) *SqrtTowerElem {
	if e == nil {
		return NewSqrtTowerElemZero(full)
	}
	out := NewSqrtTowerElemZero(full)
	for mask := 0; mask < len(e.coeffs); mask++ {
		out.coeffs[mask] = valueOrZero(e.coeffs[mask])
	}
	return out.Simplify()
}
