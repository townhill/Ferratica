package algebraic

// kFunc: a function on the ORIGINAL curve with coefficients in K.
//
//	f = ( N_0(x) + N_1(x)·y + … + N_{n-1}(x)·y^{n-1} ) / D(x),   N_r ∈ K[x], D ∈ ℚ[x]
//
// This is the natural shape of a direct Riemann–Roch solution: the candidate span is
// {b_j·x^k / D}, so a nullspace vector IS the coefficient list of the numerator, indexed by
// (basis element, x-power). Reconstruction is therefore pure re-indexing — no expansion, no
// denominator clearing, no cross-multiplication — which is what keeps the measurement honest:
// any size the generator has is its own, not an artifact of assembling it.
//
// AlgebraicFunction cannot hold this: its coefficients are ℚ-rational functions, and these are
// K-elements. Rather than force K into that representation, kFunc keeps K-elements as the
// coordinate vectors the exactField abstraction already uses.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/polynomial"
)

type kFunc struct {
	K   exactField
	N   [][][]*big.Rat // N[r][k] = coefficient of x^k in N_r, as a K-element
	Den []*big.Rat     // D(x): rational coefficient of x^k at index k
}

// candidateIndex records which basis element and x-power a matrix column corresponds to, so a
// nullspace coordinate maps back to its algebraic basis element structurally rather than by
// re-deriving or parsing anything.
type candidateIndex struct {
	BasisElem int
	XPower    int
}

func kfDegX(K exactField, p [][]*big.Rat) int {
	for i := len(p) - 1; i >= 0; i-- {
		if p[i] != nil && !K.IsZero(p[i]) {
			return i
		}
	}
	return -1
}

func ratSliceDeg(p []*big.Rat) int {
	for i := len(p) - 1; i >= 0; i-- {
		if p[i] != nil && p[i].Sign() != 0 {
			return i
		}
	}
	return -1
}

// reconstructKFunc rebuilds f = Σ_i c_i·b_i / D from the nullspace vector and the exact
// column→basis mapping.
//
// ok=false when a basis element carries its own denominator, which would break the "one common
// denominator" structure; that is reported rather than papered over by cross-multiplying.
func reconstructKFunc(
	K exactField,
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	cols []candidateIndex,
	vec [][]*big.Rat,
	den *polynomial.PolyOverField,
) (*kFunc, bool) {
	if len(cols) != len(vec) {
		return nil, false
	}
	n := ext.MinimalPoly.Degree()
	maxX := 0
	for _, c := range cols {
		if c.XPower > maxX {
			maxX = c.XPower
		}
	}
	// Basis elements may themselves be polynomials in y with x-polynomial coefficients.
	maxBasisDegX := 0
	for _, b := range basis.Elements {
		if b == nil || b.Rep == nil {
			continue
		}
		visit := func(rf *polynomial.RationalFunc) bool {
			if rf == nil || rf.IsZero() {
				return true
			}
			if rf.Den == nil || !rf.Den.IsOne() {
				return false // basis element with its own denominator: out of this structure
			}
			cs, ok := polyMVConstCoeffsInVar(rf.Num, ext.BaseVar)
			if !ok {
				return false
			}
			if d := ratSliceDeg(cs); d > maxBasisDegX {
				maxBasisDegX = d
			}
			return true
		}
		if !visit(b.Rep.Const) {
			return nil, false
		}
		for t := b.Rep.Head; t != nil; t = t.Next {
			if !visit(t.Coeff) {
				return nil, false
			}
		}
	}

	width := maxX + maxBasisDegX + 1
	N := make([][][]*big.Rat, n)
	for r := range N {
		N[r] = make([][]*big.Rat, width)
		for k := range N[r] {
			N[r][k] = K.Zero()
		}
	}

	for i, col := range cols {
		c := vec[i]
		if c == nil || K.IsZero(c) {
			continue
		}
		b := basis.Elements[col.BasisElem]
		add := func(rf *polynomial.RationalFunc, yExp int) bool {
			if rf == nil || rf.IsZero() {
				return true
			}
			if rf.Den == nil || !rf.Den.IsOne() {
				return false
			}
			cs, ok := polyMVConstCoeffsInVar(rf.Num, ext.BaseVar)
			if !ok {
				return false
			}
			for k, q := range cs {
				if q == nil || q.Sign() == 0 {
					continue
				}
				v, ok := K.Mul(c, K.FromRat(q))
				if !ok {
					return false
				}
				idx := k + col.XPower
				if yExp >= n || idx >= width {
					return false
				}
				N[yExp][idx] = K.Add(N[yExp][idx], v)
			}
			return true
		}
		if !add(b.Rep.Const, 0) {
			return nil, false
		}
		for t := b.Rep.Head; t != nil; t = t.Next {
			if !add(t.Coeff, t.Exp) {
				return nil, false
			}
		}
	}

	// The denominator is shared by the whole candidate space and stays rational.
	denCoeffs := []*big.Rat{big.NewRat(1, 1)}
	if den != nil && !den.IsZero() && !den.IsOne() {
		cs, ok := polyOverFieldRationalCoeffs(den)
		if !ok {
			return nil, false
		}
		denCoeffs = cs
	}
	return &kFunc{K: K, N: N, Den: denCoeffs}, true
}

// polyOverFieldRationalCoeffs reads a ℚ-coefficient polynomial into a dense slice.
func polyOverFieldRationalCoeffs(p *polynomial.PolyOverField) ([]*big.Rat, bool) {
	d := p.Degree()
	if d < 0 {
		return nil, false
	}
	out := make([]*big.Rat, d+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	if p.Const != nil && !p.Const.IsZero() {
		c, ok := rationalFuncConstant(p.Const)
		if !ok {
			return nil, false
		}
		out[0].Set(c)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := rationalFuncConstant(t.Coeff)
		if !ok || t.Exp > d {
			return nil, false
		}
		out[t.Exp].Set(c)
	}
	return out, true
}

// expandKFunc gives the exact Laurent coefficients of f along the branch.
func (b *branchOverK) expandKFunc(f *kFunc, terms int) ([][]*big.Rat, int, bool) {
	if f == nil || terms < 1 {
		return nil, 0, false
	}
	K := b.K
	if terms > b.Terms {
		terms = b.Terms
	}
	type ls struct {
		shift int
		s     fSeries
	}
	mulL := func(p, q ls) (ls, bool) {
		m, ok := seriesMulF(K, p.s, q.s, terms)
		if !ok {
			return ls{}, false
		}
		return ls{shift: p.shift + q.shift, s: m}, true
	}
	addL := func(p, q ls) ls {
		sh := p.shift
		if q.shift > sh {
			sh = q.shift
		}
		align := func(x ls) fSeries {
			o := seriesZeroF(K, terms)
			for i := 0; i < terms; i++ {
				if j := i - (sh - x.shift); j >= 0 && j < len(x.s) {
					o[i] = x.s[j]
				}
			}
			return o
		}
		return ls{shift: sh, s: seriesAddF(K, align(p), align(q), terms)}
	}
	// A K[x]-polynomial as a local series.
	kPolyToLS := func(coeffs [][]*big.Rat) (ls, bool) {
		d := kfDegX(K, coeffs)
		if d < 0 {
			return ls{shift: 0, s: seriesZeroF(K, terms)}, true
		}
		s := seriesZeroF(K, terms)
		if b.AtInf {
			for k := 0; k <= d; k++ {
				if coeffs[k] == nil || K.IsZero(coeffs[k]) {
					continue
				}
				if e := d - k; e < terms {
					s[e] = K.Add(s[e], coeffs[k])
				}
			}
			return ls{shift: d, s: s}, true
		}
		for k := 0; k <= d; k++ {
			if coeffs[k] == nil || K.IsZero(coeffs[k]) {
				continue
			}
			for i := 0; i <= k && i < terms; i++ {
				rp, ok := kPowOverField(K, b.Rho, k-i)
				if !ok {
					return ls{}, false
				}
				bc := K.FromRat(new(big.Rat).SetInt(binomialInt(k, i)))
				v, ok := K.Mul(coeffs[k], rp)
				if !ok {
					return ls{}, false
				}
				v, ok = K.Mul(v, bc)
				if !ok {
					return ls{}, false
				}
				s[i] = K.Add(s[i], v)
			}
		}
		return ls{shift: 0, s: s}, true
	}
	ratPolyToLS := func(coeffs []*big.Rat) (ls, bool) {
		lifted := make([][]*big.Rat, len(coeffs))
		for i, c := range coeffs {
			lifted[i] = K.FromRat(c)
		}
		return kPolyToLS(lifted)
	}

	yL := ls{shift: b.Scale, s: b.Y}
	acc := ls{shift: 0, s: seriesZeroF(K, terms)}
	for r := range f.N {
		term, ok := kPolyToLS(f.N[r])
		if !ok {
			return nil, 0, false
		}
		for i := 0; i < r; i++ {
			term, ok = mulL(term, yL)
			if !ok {
				return nil, 0, false
			}
		}
		acc = addL(acc, term)
	}
	den, ok := ratPolyToLS(f.Den)
	if !ok {
		return nil, 0, false
	}
	lead := -1
	for i := 0; i < len(den.s); i++ {
		if !K.IsZero(den.s[i]) {
			lead = i
			break
		}
	}
	if lead < 0 {
		return nil, 0, false
	}
	sh := seriesZeroF(K, terms)
	for i := 0; i+lead < len(den.s) && i < terms; i++ {
		sh[i] = den.s[i+lead]
	}
	inv, ok := seriesInvF(K, sh, terms)
	if !ok {
		return nil, 0, false
	}
	out, ok := mulL(acc, ls{shift: -(den.shift - lead), s: inv})
	if !ok {
		return nil, 0, false
	}
	return out.s, -out.shift, true
}

// valuationKFunc is the exact v_P(f).
func (b *branchOverK) valuationKFunc(f *kFunc, terms int) (int, bool) {
	cs, low, ok := b.expandKFunc(f, terms)
	if !ok {
		return 0, false
	}
	for i, c := range cs {
		if !b.K.IsZero(c) {
			return low + i, true
		}
	}
	return 0, false
}

// normalizeByKStar scales f by u ∈ K^× so that the first nonzero coefficient — under the stable
// order (y-degree, then x-degree) — becomes 1, then removes the rational content of the whole
// coefficient vector. Both steps are multiplication by a CONSTANT, so the divisor is unchanged.
func normalizeByKStar(f *kFunc) (*kFunc, bool) {
	K := f.K
	var pivot []*big.Rat
	for r := 0; r < len(f.N) && pivot == nil; r++ {
		for k := 0; k < len(f.N[r]); k++ {
			if f.N[r][k] != nil && !K.IsZero(f.N[r][k]) {
				pivot = f.N[r][k]
				break
			}
		}
	}
	if pivot == nil {
		return nil, false
	}
	inv, ok := K.Inv(pivot)
	if !ok {
		return nil, false
	}
	out := &kFunc{K: K, N: make([][][]*big.Rat, len(f.N)), Den: f.Den}
	for r := range f.N {
		out.N[r] = make([][]*big.Rat, len(f.N[r]))
		for k := range f.N[r] {
			if f.N[r][k] == nil || K.IsZero(f.N[r][k]) {
				out.N[r][k] = K.Zero()
				continue
			}
			v, ok := K.Mul(f.N[r][k], inv)
			if !ok {
				return nil, false
			}
			out.N[r][k] = v
		}
	}
	// Rational content: clear denominators, divide by the gcd of numerators. A rational scalar
	// is in K^×, so this too leaves the divisor alone.
	den := big.NewInt(1)
	num := new(big.Int)
	for r := range out.N {
		for k := range out.N[r] {
			for _, c := range out.N[r][k] {
				if c == nil || c.Sign() == 0 {
					continue
				}
				g := new(big.Int).GCD(nil, nil, den, c.Denom())
				den.Div(den, g)
				den.Mul(den, c.Denom())
				num.GCD(nil, nil, num, new(big.Int).Abs(c.Num()))
			}
		}
	}
	if num.Sign() != 0 && den.Sign() != 0 {
		scale := new(big.Rat).SetFrac(den, num)
		if scale.Cmp(big.NewRat(1, 1)) != 0 {
			sv := K.FromRat(scale)
			for r := range out.N {
				for k := range out.N[r] {
					if K.IsZero(out.N[r][k]) {
						continue
					}
					v, ok := K.Mul(out.N[r][k], sv)
					if !ok {
						return nil, false
					}
					out.N[r][k] = v
				}
			}
		}
	}
	return out, true
}

// ---------- measurement and rendering ----------

type kFuncProfile struct {
	DegX          []int // per y-degree
	Terms         []int // nonzero x-monomials per y-degree
	DenDeg        int
	NonRationalK  int // coefficients needing more than the first power-basis coordinate
	MaxKSupport   int // largest number of nonzero K-coordinates in any coefficient
	TotalRatCoord int // total nonzero rational coordinates across all coefficients
	Chars         int
}

func profileKFunc(f *kFunc, sf *polynomial.SplitField) kFuncProfile {
	K := f.K
	p := kFuncProfile{DenDeg: ratSliceDeg(f.Den)}
	for r := range f.N {
		p.DegX = append(p.DegX, kfDegX(K, f.N[r]))
		cnt := 0
		for k := range f.N[r] {
			c := f.N[r][k]
			if c == nil || K.IsZero(c) {
				continue
			}
			cnt++
			support := 0
			for i, v := range c {
				if v != nil && v.Sign() != 0 {
					support++
					if i > 0 {
						// beyond the rational coordinate
					}
				}
			}
			p.TotalRatCoord += support
			if support > p.MaxKSupport {
				p.MaxKSupport = support
			}
			nonRat := false
			for i := 1; i < len(c); i++ {
				if c[i] != nil && c[i].Sign() != 0 {
					nonRat = true
				}
			}
			if nonRat {
				p.NonRationalK++
			}
		}
		p.Terms = append(p.Terms, cnt)
	}
	p.Chars = len(renderKFunc(f, sf))
	return p
}

// renderKFunc prints f in the natural original-curve form, with each K coefficient shown in the
// SplitField's own power basis rather than as a raw coordinate vector.
func renderKFunc(f *kFunc, sf *polynomial.SplitField) string {
	var parts []string
	for r := range f.N {
		var terms []string
		for k := len(f.N[r]) - 1; k >= 0; k-- {
			c := f.N[r][k]
			if c == nil || f.K.IsZero(c) {
				continue
			}
			cs := renderKElem(c, sf)
			switch k {
			case 0:
				terms = append(terms, "("+cs+")")
			case 1:
				terms = append(terms, "("+cs+")*x")
			default:
				terms = append(terms, fmt.Sprintf("(%s)*x^%d", cs, k))
			}
		}
		if len(terms) == 0 {
			continue
		}
		blk := strings.Join(terms, " + ")
		switch r {
		case 0:
			parts = append(parts, "("+blk+")")
		case 1:
			parts = append(parts, "("+blk+")*y")
		default:
			parts = append(parts, fmt.Sprintf("(%s)*y^%d", blk, r))
		}
	}
	num := strings.Join(parts, " + ")
	if num == "" {
		num = "0"
	}
	if d := ratSliceDeg(f.Den); d > 0 {
		var dt []string
		for k := d; k >= 0; k-- {
			if f.Den[k] == nil || f.Den[k].Sign() == 0 {
				continue
			}
			switch k {
			case 0:
				dt = append(dt, f.Den[k].RatString())
			case 1:
				dt = append(dt, f.Den[k].RatString()+"*x")
			default:
				dt = append(dt, fmt.Sprintf("%s*x^%d", f.Den[k].RatString(), k))
			}
		}
		return "(" + num + ") / (" + strings.Join(dt, " + ") + ")"
	}
	return num
}

// renderKElem prints a K coefficient in the SplitField's power basis. sf may be nil for ℚ.
func renderKElem(c []*big.Rat, sf *polynomial.SplitField) string {
	if len(c) == 1 || sf == nil {
		if len(c) == 0 || c[0] == nil {
			return "0"
		}
		return c[0].RatString()
	}
	mv := sf.CoordsToPolyMVExported(c)
	if mv == nil {
		// fall back to the coordinate vector rather than inventing a rendering
		var ss []string
		for _, v := range c {
			ss = append(ss, v.RatString())
		}
		return "[" + strings.Join(ss, ",") + "]"
	}
	return mv.String()
}
