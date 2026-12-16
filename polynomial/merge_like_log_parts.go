package polynomial

import "math/big"

// mergeLikeLogParts collects the RootSum terms Σ_{s(z)=0} z·log(A(x,z)) of a LogPart list that are
// rational multiples of one another (Ferratica-aszb9).
//
// Why a plain "equal fields" test is not enough. A LogPart has no coefficient field: its
// coefficient is the root z of CoeffPoly, so c·L cannot be written by summing a number. Yet
// partial fractions of one denominator routinely produce the SAME function under different
// residue polynomials. In Bronstein Ex 2.2.1 the pieces are
//
//	Σ_{8z²+1=0} z·log(1−2zx),  Σ_{32z²+121=0} z·log(−4zx−11),  Σ_{32z²+81=0} z·log(−4zx+9),
//
// which are 1·L, −(11/2)·L and (9/2)·L for L = the first term, and sum to 0.
//
// The identity. Let L₁ = Σ_{s₁(z)=0} z·log A₁(z) and let L₂ = Σ_{s₂(w)=0} w·log A₂(w). Suppose a
// rational k ≠ 0 satisfies
//
//	(a) s₂(w) is a rational multiple of s₁(w/k)   (so the roots of s₂ are exactly k·z, z a root of s₁), and
//	(b) A₂(k·z) = λ·A₁(z) identically, with λ a nonzero rational constant (free of x and z).
//
// Re-indexing w = k·z gives L₂ = Σ_z k·z·log(λ·A₁(z)) = k·L₁ + k·log(λ)·Σ_z z, and the last term is
// a constant of integration (it does not involve x), so d/dx L₂ = k·d/dx L₁ exactly. A group
// L₁, L₂, …, Lₘ therefore equals κ·L₁ + const with κ = 1 + Σ kᵢ, and κ·L₁ is again a RootSum:
// Σ_{s'(u)=0} u·log A'(u) with u = κ·z, s'(u) = κⁿ·s₁(u/κ) and A'(u) = A₁(u/κ). When κ = 0 the
// whole group vanishes up to a constant and is dropped.
//
// Soundness. Every test is exact rational arithmetic: (a) compares coefficients as big.Rat, (b) is
// the exact polynomial identity A₂(k z) − λ A₁(z) = 0. Nothing is decided numerically. A pair that
// satisfies neither is left alone, which under-merges and is sound. The merge is deliberately
// restricted to a plain RootSum over Q (CoeffPoly of degree ≥ 2 with rational coefficients, no
// RootCoeffPoly / AlgebraicCoeff / Explicit* flags, not an arctan LogPart): for those the identity
// above is the whole story. Degree-1 residues (rational coefficients) are already collected at
// display time by simplifyAndCombineLogPartsForDisplay and are not touched.
//
// The input slice and its terms are never modified; a merged term is a fresh LogPart placed where
// the first member of its group stood.
func mergeLikeLogParts(parts []LogPart) []LogPart {
	if len(parts) < 2 {
		return parts
	}
	n := len(parts)
	used := make([]bool, n)
	replacement := make(map[int]*LogPart)
	dropped := make(map[int]bool)
	for i := 0; i < n; i++ {
		if used[i] {
			continue
		}
		base, ok := newRootSumShape(parts[i])
		if !ok {
			continue
		}
		kappa := big.NewRat(1, 1)
		var group []int
		for j := i + 1; j < n; j++ {
			if used[j] {
				continue
			}
			k, ok := base.scalarMultipleOf(parts[j])
			if !ok {
				continue
			}
			kappa.Add(kappa, k)
			group = append(group, j)
		}
		if len(group) == 0 {
			continue
		}
		used[i] = true
		for _, j := range group {
			used[j] = true
			dropped[j] = true
		}
		if kappa.Sign() == 0 {
			dropped[i] = true
			continue
		}
		merged, ok := base.scaled(kappa, parts[i])
		if !ok {
			// Could not rebuild the scaled RootSum: undo the grouping and keep the originals.
			used[i] = false
			for _, j := range group {
				used[j] = false
				delete(dropped, j)
			}
			continue
		}
		replacement[i] = &merged
	}
	if len(replacement) == 0 && len(dropped) == 0 {
		return parts
	}
	out := make([]LogPart, 0, n)
	for i, lp := range parts {
		if dropped[i] {
			continue
		}
		if r := replacement[i]; r != nil {
			out = append(out, *r)
			continue
		}
		out = append(out, lp)
	}
	return out
}

// rootSumShape is the data of an eligible plain RootSum LogPart.
type rootSumShape struct {
	zVar   string
	coeffs []*big.Rat // coeffs[j] = coefficient of z^j in CoeffPoly; len = degree+1
	arg    *PolyOverField
	// j0 is the largest j < degree with coeffs[j] != 0; ok guarantees it exists.
	j0 int
}

// newRootSumShape returns the shape of lp when it is an eligible plain RootSum over Q.
func newRootSumShape(lp LogPart) (*rootSumShape, bool) {
	if lp.RootCoeffPoly != nil || lp.AlgebraicCoeff != nil || lp.IsArctan ||
		lp.ExplicitQuadratic || lp.ExplicitRootPair || lp.ExplicitRootPairConstantNorm {
		return nil, false
	}
	if lp.CoeffPoly == nil || lp.ArgPoly == nil || lp.ArgPoly.IsZero() {
		return nil, false
	}
	if !isZVariable(lp.CoeffPoly.Var) || lp.CoeffPoly.Degree() < 2 {
		return nil, false
	}
	if lp.ArgPoly.Var == lp.CoeffPoly.Var {
		return nil, false
	}
	coeffs, ok := polyOverFieldRationalCoeffs(lp.CoeffPoly)
	if !ok {
		return nil, false
	}
	deg := len(coeffs) - 1
	j0 := -1
	for j := deg - 1; j >= 0; j-- {
		if coeffs[j].Sign() != 0 {
			j0 = j
			break
		}
	}
	if j0 < 0 || coeffs[deg].Sign() == 0 {
		return nil, false
	}
	return &rootSumShape{zVar: lp.CoeffPoly.Var, coeffs: coeffs, arg: lp.ArgPoly, j0: j0}, true
}

// scalarMultipleOf returns the rational k with other = k·(this) + const, or ok = false when other
// does not satisfy (a) and (b) of the identity in mergeLikeLogParts for any rational k.
func (s *rootSumShape) scalarMultipleOf(other LogPart) (*big.Rat, bool) {
	o, ok := newRootSumShape(other)
	if !ok || o.zVar != s.zVar || len(o.coeffs) != len(s.coeffs) {
		return nil, false
	}
	deg := len(s.coeffs) - 1
	// (a) k^m = (o_{j0}/o_deg) / (s_{j0}/s_deg) with m = deg - j0, read off the first lower
	// coefficient that is nonzero in s.
	if o.coeffs[s.j0].Sign() == 0 {
		return nil, false
	}
	ratio := new(big.Rat).Quo(o.coeffs[s.j0], o.coeffs[deg])
	ratio.Quo(ratio, new(big.Rat).Quo(s.coeffs[s.j0], s.coeffs[deg]))
	for _, k := range ratRoots(ratio, deg-s.j0) {
		if !s.proportionalAfterScaling(o.coeffs, k) {
			continue
		}
		if !s.argScalesToConstantMultiple(o.arg, k) {
			continue
		}
		return k, true
	}
	return nil, false
}

// proportionalAfterScaling checks (a): other(w) is a rational multiple of s(w/k), i.e. for all j
// other_j · s_deg = s_j · k^(deg-j) · other_deg (the leading coefficient of k^deg·s(w/k) is s_deg).
func (s *rootSumShape) proportionalAfterScaling(other []*big.Rat, k *big.Rat) bool {
	deg := len(s.coeffs) - 1
	for j := 0; j <= deg; j++ {
		lhs := new(big.Rat).Mul(other[j], s.coeffs[deg])
		rhs := new(big.Rat).Mul(s.coeffs[j], ratPow(k, deg-j))
		rhs.Mul(rhs, other[deg])
		if lhs.Cmp(rhs) != 0 {
			return false
		}
	}
	return true
}

// argScalesToConstantMultiple checks (b): otherArg(k·z) = λ·arg(z) for a nonzero rational λ.
func (s *rootSumShape) argScalesToConstantMultiple(otherArg *PolyOverField, k *big.Rat) bool {
	scaled, ok := substituteZScaled(otherArg, s.zVar, k)
	if !ok || scaled == nil || scaled.IsZero() {
		return false
	}
	lam := scaled.LeadingCoeff().Div(s.arg.LeadingCoeff()).Simplify()
	lamRat := extractConstantRational(lam)
	if lamRat == nil || lamRat.Sign() == 0 {
		return false
	}
	diff := scaled.Sub(s.arg.Mul(NewPolyOverFieldConst(NewRationalConst(lamRat))))
	return diff.IsZero()
}

// scaled builds κ·L for L = the RootSum of this shape: CoeffPoly κⁿ·s(u/κ), ArgPoly A(u/κ).
// The result keeps every other field of orig (there are none that matter for an eligible term).
func (s *rootSumShape) scaled(kappa *big.Rat, orig LogPart) (LogPart, bool) {
	deg := len(s.coeffs) - 1
	scaledCoeffs := make([]*big.Rat, deg+1)
	for j := 0; j <= deg; j++ {
		scaledCoeffs[j] = new(big.Rat).Mul(s.coeffs[j], ratPow(kappa, deg-j))
	}
	coeffPoly := polyOverFieldFromRationalCoeffs(s.zVar, scaledCoeffs)
	inv := new(big.Rat).Inv(kappa)
	arg, ok := substituteZScaled(s.arg, s.zVar, inv)
	if !ok || arg == nil || arg.IsZero() || coeffPoly == nil {
		return LogPart{}, false
	}
	out := orig
	out.CoeffPoly = coeffPoly
	out.ArgPoly = arg
	return out, true
}

// substituteZScaled returns p with every occurrence of the variable zVar replaced by k·zVar,
// applied to the coefficients of p (which are rational functions in zVar and other symbols).
func substituteZScaled(p *PolyOverField, zVar string, k *big.Rat) (out *PolyOverField, ok bool) {
	defer func() {
		if recover() != nil {
			out, ok = nil, false
		}
	}()
	kz := NewRationalFunc(NewPolyVar(zVar).Mul(NewPolyConst(k)), polyOne)
	sub := func(c *RationalFunc) *RationalFunc {
		if c == nil {
			return c
		}
		return substituteVarInRationalFunc(c, zVar, kz).Simplify()
	}
	return mapPolyOverFieldCoeffs(p, sub), true
}

// mapPolyOverFieldCoeffs applies f to every coefficient of p and rebuilds the polynomial.
func mapPolyOverFieldCoeffs(p *PolyOverField, f func(*RationalFunc) *RationalFunc) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return p
	}
	out := NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		out = out.Add(NewPolyOverFieldConst(f(p.Const)))
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c := f(t.Coeff)
		if c == nil || c.IsZero() {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return out
}

// polyOverFieldRationalCoeffs returns the dense coefficient list of p (index = exponent) when
// every coefficient is a rational constant.
func polyOverFieldRationalCoeffs(p *PolyOverField) ([]*big.Rat, bool) {
	p = normalizePolyOverFieldInput(p)
	deg := p.Degree()
	if deg < 0 {
		return nil, false
	}
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	if p.Const != nil && !p.Const.IsZero() {
		c := extractConstantRational(p.Const)
		if c == nil {
			return nil, false
		}
		out[0].Set(c)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c := extractConstantRational(t.Coeff)
		if c == nil || t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		out[t.Exp].Set(c)
	}
	return out, true
}

// polyOverFieldFromRationalCoeffs builds Σ coeffs[j]·v^j.
func polyOverFieldFromRationalCoeffs(v string, coeffs []*big.Rat) *PolyOverField {
	out := NewPolyOverFieldZero()
	for j, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(v, NewRationalConst(c), j))
	}
	return out
}

// ratRoots returns every rational k with k^m = r (none, one, or two for even m).
func ratRoots(r *big.Rat, m int) []*big.Rat {
	if m < 1 || r.Sign() == 0 {
		return nil
	}
	neg := r.Sign() < 0
	if neg && m%2 == 0 {
		return nil
	}
	num := new(big.Int).Abs(r.Num())
	den := new(big.Int).Set(r.Denom())
	rn, ok1 := intRoot(num, m)
	rd, ok2 := intRoot(den, m)
	if !ok1 || !ok2 {
		return nil
	}
	k := new(big.Rat).SetFrac(rn, rd)
	if neg {
		k.Neg(k)
	}
	out := []*big.Rat{k}
	if m%2 == 0 {
		out = append(out, new(big.Rat).Neg(k))
	}
	return out
}

// intRoot returns the exact m-th root of the non-negative integer n, if it is an integer.
func intRoot(n *big.Int, m int) (*big.Int, bool) {
	if n.Sign() == 0 {
		return new(big.Int), true
	}
	lo := big.NewInt(1)
	hi := new(big.Int).Set(n)
	exp := big.NewInt(int64(m))
	for lo.Cmp(hi) <= 0 {
		mid := new(big.Int).Add(lo, hi)
		mid.Rsh(mid, 1)
		p := new(big.Int).Exp(mid, exp, nil)
		switch p.Cmp(n) {
		case 0:
			return mid, true
		case -1:
			lo = new(big.Int).Add(mid, big.NewInt(1))
		default:
			hi = new(big.Int).Sub(mid, big.NewInt(1))
		}
	}
	return nil, false
}
