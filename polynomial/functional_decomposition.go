package polynomial

import (
	"fmt"
	"math/big"
)

// FunctionalDecomposition stores a normal decomposition f = g(h).
//
// Normal means:
// - g and h are monic
// - h(0) = 0
// - deg(g) = r, deg(h) = n/r
//
// Source: Modern Computer Algebra, Algorithm 20.4.
type FunctionalDecomposition struct {
	G *PolyOverField
	H *PolyOverField
}

// FunctionalDecomposePolyOverField computes a normal decomposition f = g(h)
// with deg(g)=r, if it exists.
func FunctionalDecomposePolyOverField(f *PolyOverField, r int, varName string) (*FunctionalDecomposition, bool, error) {
	f = normalizePolyOverFieldInput(f)
	if f == nil || f.IsZero() {
		return nil, false, fmt.Errorf("functional decomposition: input polynomial must be non-zero")
	}
	if varName == "" {
		if f.Var != "" {
			varName = f.Var
		} else {
			varName = "x"
		}
	}

	n := f.Degree()
	if n <= 3 || r <= 1 || r >= n || n%r != 0 {
		return nil, false, nil
	}
	if !f.LeadingCoeff().Simplify().IsOne() {
		return nil, false, fmt.Errorf("functional decomposition: input must be monic")
	}

	s := n / r
	fStar := reversePolyOverField(f, n, varName)
	hStar, ok, err := functionalSeriesRootPolyOverField(fStar, r, s, varName)
	if err != nil {
		return nil, false, err
	}
	if !ok {
		return nil, false, nil
	}

	h := normalizePolyOverFieldInput(reversePolyOverField(hStar, s, varName))
	if h == nil || h.IsZero() || h.Degree() != s || !h.LeadingCoeff().Simplify().IsOne() {
		return nil, false, nil
	}
	if h.Const != nil && !h.Const.IsZero() {
		return nil, false, nil
	}

	coeffs, lead, ok, err := functionalHAdicExpansionPolyOverField(f, h, r)
	if err != nil {
		return nil, false, err
	}
	if !ok || lead == nil || !lead.Simplify().IsOne() {
		return nil, false, nil
	}

	g := NewPolyOverFieldMonomial(varName, rationalOne, r)
	for i := 0; i < r; i++ {
		if coeffs[i] == nil || coeffs[i].IsZero() {
			continue
		}
		g = g.Add(NewPolyOverFieldMonomial(varName, coeffs[i], i))
	}
	g = normalizePolyOverFieldInput(g)

	check := composePolyOverField(g, h, varName).Sub(f)
	if !check.IsZero() {
		return nil, false, nil
	}
	return &FunctionalDecomposition{G: g, H: h}, true, nil
}

func functionalSeriesRootPolyOverField(fStar *PolyOverField, r, s int, varName string) (*PolyOverField, bool, error) {
	if fStar == nil || fStar.IsZero() || r <= 1 || s <= 0 {
		return nil, false, nil
	}
	target := polyTruncateXk(fStar, s, varName)
	if target.Const == nil || !target.Const.Simplify().IsOne() {
		return nil, false, nil
	}

	h := NewPolyOverFieldConst(rationalOne)
	m := 1
	rConst := NewRationalConst(new(big.Rat).SetInt64(int64(r)))
	for m < s {
		next := m << 1
		if next > s {
			next = s
		}

		hPowR, err := polyPow(h, r)
		if err != nil {
			return nil, false, err
		}
		delta := polyTruncateXk(hPowR.Sub(polyTruncateXk(target, next, varName)), next, varName)

		hPowRm1, err := polyPow(h, r-1)
		if err != nil {
			return nil, false, err
		}
		denom := polyTruncateXk(hPowRm1.Mul(NewPolyOverFieldConst(rConst)), next, varName)
		invDenom, ok, err := invertSeriesPolyOverField(denom, next, varName)
		if err != nil {
			return nil, false, err
		}
		if !ok {
			return nil, false, nil
		}

		correction := polyTruncateXk(delta.Mul(invDenom), next, varName)
		h = polyTruncateXk(h.Sub(correction), next, varName)
		m = next
	}

	hPowR, err := polyPow(h, r)
	if err != nil {
		return nil, false, err
	}
	if !polyTruncateXk(hPowR.Sub(target), s, varName).IsZero() {
		return nil, false, nil
	}
	return polyTruncateXk(h, s, varName), true, nil
}

func invertSeriesPolyOverField(d *PolyOverField, k int, varName string) (*PolyOverField, bool, error) {
	if d == nil || d.IsZero() || k <= 0 {
		return nil, false, nil
	}
	d = polyTruncateXk(d, k, varName)
	if d.Const == nil || d.Const.IsZero() {
		return nil, false, nil
	}
	if d.Degree() <= 0 {
		inv, err := d.Const.InvSafe()
		if err != nil {
			return nil, false, err
		}
		return NewPolyOverFieldConst(inv), true, nil
	}

	cInv, err := d.Const.InvSafe()
	if err != nil {
		return nil, false, err
	}
	dScaled := polyTruncateXk(d.Mul(NewPolyOverFieldConst(cInv)), k, varName)
	invScaled, ok := polyInverseModXkNewton(dScaled, k, varName)
	if !ok {
		return nil, false, nil
	}
	inv := polyTruncateXk(invScaled.Mul(NewPolyOverFieldConst(cInv)), k, varName)
	return inv, true, nil
}

func functionalHAdicExpansionPolyOverField(f, h *PolyOverField, r int) ([]*RationalFunc, *RationalFunc, bool, error) {
	all, err := GeneralizedTaylorHAdicExpansion(f, h)
	if err != nil {
		return nil, nil, false, err
	}
	if len(all) != r+1 {
		return nil, nil, false, nil
	}

	coeffs := make([]*RationalFunc, r)
	for i := 0; i < r; i++ {
		term := normalizePolyOverFieldInput(all[i])
		if term == nil || term.IsZero() {
			coeffs[i] = rationalZero
			continue
		}
		if term.Head != nil || term.Const == nil {
			return nil, nil, false, nil
		}
		coeffs[i] = term.Const.Simplify()
	}
	leadTerm := normalizePolyOverFieldInput(all[r])
	if leadTerm == nil || leadTerm.IsZero() || leadTerm.Head != nil || leadTerm.Const == nil {
		return nil, nil, false, nil
	}
	return coeffs, leadTerm.Const.Simplify(), true, nil
}

func polyOverFieldCoeffAt(p *PolyOverField, exp int) *RationalFunc {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return rationalZero
	}
	if exp == 0 {
		if p.Const == nil {
			return rationalZero
		}
		return p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == exp {
			return t.Coeff
		}
		if t.Exp < exp {
			break
		}
	}
	return rationalZero
}

func composePolyOverField(g, h *PolyOverField, varName string) *PolyOverField {
	g = normalizePolyOverFieldInput(g)
	h = normalizePolyOverFieldInput(h)
	if g == nil || g.IsZero() {
		return NewPolyOverFieldZero()
	}
	acc := NewPolyOverFieldZero()
	for i := g.Degree(); i >= 0; i-- {
		acc = acc.Mul(h)
		coeff := polyOverFieldCoeffAt(g, i)
		if coeff != nil && !coeff.IsZero() {
			acc = acc.Add(NewPolyOverFieldConst(coeff))
		}
	}
	if varName != "" && acc.Var == "" && !acc.IsZero() {
		acc.Var = varName
	}
	return normalizePolyOverFieldInput(acc)
}

// FunctionalDecomposeModP computes a normal decomposition f = g(h) over F_p.
func FunctionalDecomposeModP(f *PolyModP, r int) (*PolyModP, *PolyModP, bool, error) {
	if f == nil || f.IsZero() {
		return nil, nil, false, fmt.Errorf("functional decomposition mod p: input polynomial must be non-zero")
	}
	n := f.Degree()
	if n <= 3 || r <= 1 || r >= n || n%r != 0 {
		return nil, nil, false, nil
	}
	if f.LeadingCoeff().Cmp(big.NewInt(1)) != 0 {
		return nil, nil, false, fmt.Errorf("functional decomposition mod p: input must be monic")
	}
	if new(big.Int).Mod(big.NewInt(int64(r)), f.P).Sign() == 0 {
		return nil, nil, false, fmt.Errorf("functional decomposition mod p: characteristic must be coprime to r")
	}

	s := n / r
	fStar := reversePolyModP(f, n)
	hStar, ok, err := functionalSeriesRootModP(fStar, r, s)
	if err != nil {
		return nil, nil, false, err
	}
	if !ok {
		return nil, nil, false, nil
	}
	h := reversePolyModP(hStar, s)
	if h.IsZero() || h.Degree() != s || h.LeadingCoeff().Cmp(big.NewInt(1)) != 0 || polyModPCoeffAt(h, 0).Sign() != 0 {
		return nil, nil, false, nil
	}

	coeffs, lead, ok, err := functionalHAdicExpansionModP(f, h, r)
	if err != nil {
		return nil, nil, false, err
	}
	if !ok || lead.Cmp(big.NewInt(1)) != 0 {
		return nil, nil, false, nil
	}

	gCoeffs := make([]*big.Int, r+1)
	for i := range gCoeffs {
		gCoeffs[i] = big.NewInt(0)
	}
	for i := 0; i < r; i++ {
		gCoeffs[i] = new(big.Int).Set(coeffs[i])
	}
	gCoeffs[r] = big.NewInt(1)
	g := NewPolyModP(gCoeffs, f.P)

	check := composePolyModP(g, h)
	if !functionalPolyModPEqual(check, f) {
		return nil, nil, false, nil
	}
	return g, h, true, nil
}

func functionalSeriesRootModP(fStar *PolyModP, r, s int) (*PolyModP, bool, error) {
	if fStar == nil || fStar.IsZero() || r <= 1 || s <= 0 {
		return nil, false, nil
	}
	target := polyModPTruncateXk(fStar, s)
	if polyModPCoeffAt(target, 0).Cmp(big.NewInt(1)) != 0 {
		return nil, false, nil
	}

	h := NewPolyModP([]*big.Int{big.NewInt(1)}, fStar.P)
	m := 1
	rMod := new(big.Int).Mod(big.NewInt(int64(r)), fStar.P)
	for m < s {
		next := m << 1
		if next > s {
			next = s
		}
		hPowR := polyModPPowTrunc(h, r, next)
		delta, err := hPowR.Sub(polyModPTruncateXk(target, next))
		if err != nil {
			return nil, false, err
		}
		delta = polyModPTruncateXk(delta, next)

		hPowRm1 := polyModPPowTrunc(h, r-1, next)
		denom := polyModPScale(hPowRm1, rMod)
		denom = polyModPTruncateXk(denom, next)
		invDenom, ok := polyModPSeriesInverse(denom, next)
		if !ok {
			return nil, false, nil
		}
		correction, err := delta.Mul(invDenom)
		if err != nil {
			return nil, false, err
		}
		correction = polyModPTruncateXk(correction, next)
		h, err = h.Sub(correction)
		if err != nil {
			return nil, false, err
		}
		h = polyModPTruncateXk(h, next)
		m = next
	}

	hPowR := polyModPPowTrunc(h, r, s)
	if !functionalPolyModPEqual(polyModPTruncateXk(hPowR, s), polyModPTruncateXk(target, s)) {
		return nil, false, nil
	}
	return polyModPTruncateXk(h, s), true, nil
}

func functionalHAdicExpansionModP(f, h *PolyModP, r int) ([]*big.Int, *big.Int, bool, error) {
	coeffs := make([]*big.Int, r)
	cur := NewPolyModP(cloneBigIntSlice(f.Coeffs), f.P)
	for i := 0; i < r; i++ {
		q, rem, err := cur.Div(h)
		if err != nil {
			return nil, nil, false, err
		}
		if rem.Degree() > 0 {
			return nil, nil, false, nil
		}
		coeffs[i] = polyModPCoeffAt(rem, 0)
		cur = q
	}
	if cur.Degree() > 0 {
		return nil, nil, false, nil
	}
	return coeffs, polyModPCoeffAt(cur, 0), true, nil
}

func polyModPPowTrunc(p *PolyModP, exp, k int) *PolyModP {
	if exp < 0 {
		return NewPolyModP(nil, p.P)
	}
	if exp == 0 {
		return NewPolyModP([]*big.Int{big.NewInt(1)}, p.P)
	}
	result := NewPolyModP([]*big.Int{big.NewInt(1)}, p.P)
	base := polyModPTruncateXk(p, k)
	e := exp
	for e > 0 {
		if e&1 == 1 {
			prod, _ := result.Mul(base)
			result = polyModPTruncateXk(prod, k)
		}
		e >>= 1
		if e > 0 {
			sq, _ := base.Mul(base)
			base = polyModPTruncateXk(sq, k)
		}
	}
	return polyModPTruncateXk(result, k)
}

func polyModPSeriesInverse(d *PolyModP, k int) (*PolyModP, bool) {
	if d == nil || d.IsZero() || k <= 0 {
		return nil, false
	}
	d = polyModPTruncateXk(d, k)
	c0 := polyModPCoeffAt(d, 0)
	if c0.Sign() == 0 {
		return nil, false
	}
	invC0 := new(big.Int).ModInverse(c0, d.P)
	if invC0 == nil {
		return nil, false
	}
	if d.Degree() <= 0 {
		return NewPolyModP([]*big.Int{invC0}, d.P), true
	}

	dScaled := polyModPScale(d, invC0)
	dScaled = polyModPTruncateXk(dScaled, k)
	g := NewPolyModP([]*big.Int{big.NewInt(1)}, d.P)
	two := NewPolyModP([]*big.Int{big.NewInt(2)}, d.P)
	m := 1
	for m < k {
		next := m << 1
		if next > k {
			next = k
		}
		dg, _ := dScaled.Mul(g)
		dg = polyModPTruncateXk(dg, next)
		twoMinus, _ := two.Sub(dg)
		twoMinus = polyModPTruncateXk(twoMinus, next)
		newG, _ := g.Mul(twoMinus)
		g = polyModPTruncateXk(newG, next)
		m = next
	}
	g = polyModPTruncateXk(g, k)
	return polyModPScale(g, invC0), true
}

func polyModPTruncateXk(p *PolyModP, k int) *PolyModP {
	if p == nil || p.IsZero() || k <= 0 {
		return NewPolyModP(nil, p.P)
	}
	if len(p.Coeffs) <= k {
		return NewPolyModP(cloneBigIntSlice(p.Coeffs), p.P)
	}
	coeffs := make([]*big.Int, k)
	for i := 0; i < k; i++ {
		coeffs[i] = polyModPCoeffAt(p, i)
	}
	return NewPolyModP(coeffs, p.P)
}

func reversePolyModP(p *PolyModP, n int) *PolyModP {
	if p == nil || p.IsZero() || n < 0 {
		return NewPolyModP(nil, p.P)
	}
	coeffs := make([]*big.Int, n+1)
	for i := 0; i <= n; i++ {
		coeffs[i] = big.NewInt(0)
	}
	for i, c := range p.Coeffs {
		if c == nil || c.Sign() == 0 || i > n {
			continue
		}
		coeffs[n-i] = modP(c, p.P)
	}
	return NewPolyModP(coeffs, p.P)
}

func polyModPScale(p *PolyModP, scalar *big.Int) *PolyModP {
	if p == nil {
		return nil
	}
	if scalar == nil {
		return NewPolyModP(cloneBigIntSlice(p.Coeffs), p.P)
	}
	return p.Scale(modP(scalar, p.P))
}

func composePolyModP(g, h *PolyModP) *PolyModP {
	if g == nil || h == nil {
		return nil
	}
	acc := NewPolyModP(nil, g.P)
	for i := g.Degree(); i >= 0; i-- {
		acc, _ = acc.Mul(h)
		if i < len(g.Coeffs) && g.Coeffs[i] != nil && g.Coeffs[i].Sign() != 0 {
			acc, _ = acc.Add(NewPolyModP([]*big.Int{g.Coeffs[i]}, g.P))
		}
	}
	return acc
}

func functionalPolyModPEqual(a, b *PolyModP) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.P.Cmp(b.P) != 0 {
		return false
	}
	aN := NewPolyModP(cloneBigIntSlice(a.Coeffs), a.P)
	bN := NewPolyModP(cloneBigIntSlice(b.Coeffs), b.P)
	if len(aN.Coeffs) != len(bN.Coeffs) {
		return false
	}
	for i := range aN.Coeffs {
		if modP(aN.Coeffs[i], aN.P).Cmp(modP(bN.Coeffs[i], bN.P)) != 0 {
			return false
		}
	}
	return true
}
