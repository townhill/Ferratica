package algebraic

// A single exact-field abstraction for the local-series machinery.
//
// WHY AN INTERFACE AND NOT A SECOND ALGEBRA SYSTEM. The local expansions at a place need
// coefficients in the residue field K_P = K[c]/(π), where K may be ℚ (the Stage A case) or the
// common residue field of the integrand — the existing SplitField, dimension 6 for GPE6. Those
// two are already representationally identical: both are ℚ-algebras whose elements are dense
// coordinate vectors []*big.Rat, and SplitField already exports Mul, Inv, One, Scalar and
// IsZeroVec. So the smallest sufficient abstraction is one interface that SplitField satisfies
// through a thin adapter, ℚ satisfies trivially, and a residue extension composes over either.
//
// Concretely:
//
//	ratField          K = ℚ                      (Dim 1)
//	splitFieldAdapter K = an existing SplitField  (delegates to its exact arithmetic)
//	resExtField       K[c]/(π) over any of the above, block layout j*base.Dim()+i
//
// Nothing here re-implements SplitField's arithmetic; resExtField's operations bottom out in
// the base field's. That keeps one representation of K in the codebase, which is what the
// existing residue/embedding code depends on.

import (
	"math/big"

	"ferratica/polynomial"
)

// exactField is an exact field whose elements are dense ℚ-coordinate vectors of length Dim.
// Every operation must be exact; no implementation may route through floating point.
type exactField interface {
	Dim() int
	Zero() []*big.Rat
	One() []*big.Rat
	FromRat(r *big.Rat) []*big.Rat
	Add(a, b []*big.Rat) []*big.Rat
	Sub(a, b []*big.Rat) []*big.Rat
	Mul(a, b []*big.Rat) ([]*big.Rat, bool)
	Inv(a []*big.Rat) ([]*big.Rat, bool)
	IsZero(a []*big.Rat) bool
}

// ---------- K = ℚ ----------

type ratField struct{}

func (ratField) Dim() int              { return 1 }
func (ratField) Zero() []*big.Rat      { return []*big.Rat{new(big.Rat)} }
func (ratField) One() []*big.Rat       { return []*big.Rat{big.NewRat(1, 1)} }
func (ratField) FromRat(r *big.Rat) []*big.Rat {
	if r == nil {
		return []*big.Rat{new(big.Rat)}
	}
	return []*big.Rat{new(big.Rat).Set(r)}
}
func (ratField) Add(a, b []*big.Rat) []*big.Rat {
	return []*big.Rat{new(big.Rat).Add(a[0], b[0])}
}
func (ratField) Sub(a, b []*big.Rat) []*big.Rat {
	return []*big.Rat{new(big.Rat).Sub(a[0], b[0])}
}
func (ratField) Mul(a, b []*big.Rat) ([]*big.Rat, bool) {
	return []*big.Rat{new(big.Rat).Mul(a[0], b[0])}, true
}
func (ratField) Inv(a []*big.Rat) ([]*big.Rat, bool) {
	if a[0].Sign() == 0 {
		return nil, false
	}
	return []*big.Rat{new(big.Rat).Inv(a[0])}, true
}
func (ratField) IsZero(a []*big.Rat) bool { return a == nil || a[0].Sign() == 0 }

// ---------- K = an existing SplitField ----------

type splitFieldAdapter struct{ sf *polynomial.SplitField }

func (s splitFieldAdapter) Dim() int         { return s.sf.Dim }
func (s splitFieldAdapter) Zero() []*big.Rat { return s.sf.Scalar(new(big.Rat)) }
func (s splitFieldAdapter) One() []*big.Rat  { return s.sf.One() }
func (s splitFieldAdapter) FromRat(r *big.Rat) []*big.Rat {
	if r == nil {
		return s.sf.Scalar(new(big.Rat))
	}
	return s.sf.Scalar(r)
}
func (s splitFieldAdapter) Add(a, b []*big.Rat) []*big.Rat { return kVecAdd(a, b) }
func (s splitFieldAdapter) Sub(a, b []*big.Rat) []*big.Rat { return kVecSub(a, b) }
func (s splitFieldAdapter) Mul(a, b []*big.Rat) ([]*big.Rat, bool) {
	return s.sf.Mul(a, b)
}
func (s splitFieldAdapter) Inv(a []*big.Rat) ([]*big.Rat, bool) { return s.sf.Inv(a) }
func (s splitFieldAdapter) IsZero(a []*big.Rat) bool           { return s.sf.IsZeroVec(a) }

// ---------- K[c]/(π) over any base ----------

// resExtField is the residue extension base[c]/(π) with π monic of degree deg. An element is
// laid out in blocks: index j*base.Dim()+i is the i-th base coordinate of the coefficient of
// c^j.
type resExtField struct {
	base exactField
	pi   [][]*big.Rat // monic, length deg+1, coefficients in base
	deg  int
}

// newResExtField builds base[c]/(π). π is given by its coefficients in base, lowest first, and
// is normalized monic. ok=false when π is constant or its leading coefficient is not invertible.
func newResExtField(base exactField, pi [][]*big.Rat) (*resExtField, bool) {
	d := len(pi) - 1
	for d >= 0 && base.IsZero(pi[d]) {
		d--
	}
	if d < 1 {
		return nil, false
	}
	leadInv, ok := base.Inv(pi[d])
	if !ok {
		return nil, false
	}
	norm := make([][]*big.Rat, d+1)
	for i := 0; i <= d; i++ {
		v, ok := base.Mul(pi[i], leadInv)
		if !ok {
			return nil, false
		}
		norm[i] = v
	}
	return &resExtField{base: base, pi: norm, deg: d}, true
}

func (f *resExtField) Dim() int { return f.base.Dim() * f.deg }

func (f *resExtField) Zero() []*big.Rat {
	out := make([]*big.Rat, f.Dim())
	for i := range out {
		out[i] = new(big.Rat)
	}
	return out
}

func (f *resExtField) One() []*big.Rat {
	out := f.Zero()
	copy(out[0:f.base.Dim()], f.base.One())
	return out
}

func (f *resExtField) FromRat(r *big.Rat) []*big.Rat {
	out := f.Zero()
	copy(out[0:f.base.Dim()], f.base.FromRat(r))
	return out
}

// gen returns c, the canonical root of π in this extension.
func (f *resExtField) gen() []*big.Rat {
	out := f.Zero()
	if f.deg == 1 {
		// π = c + π₀, so the root is −π₀.
		copy(out[0:f.base.Dim()], f.base.Sub(f.base.Zero(), f.pi[0]))
		return out
	}
	copy(out[f.base.Dim():2*f.base.Dim()], f.base.One())
	return out
}

// block extracts the coefficient of c^j as a base element.
func (f *resExtField) block(a []*big.Rat, j int) []*big.Rat {
	db := f.base.Dim()
	if a == nil || (j+1)*db > len(a) {
		return f.base.Zero()
	}
	return a[j*db : (j+1)*db]
}

func (f *resExtField) setBlock(a []*big.Rat, j int, v []*big.Rat) {
	db := f.base.Dim()
	copy(a[j*db:(j+1)*db], v)
}

func (f *resExtField) Add(a, b []*big.Rat) []*big.Rat {
	out := f.Zero()
	for j := 0; j < f.deg; j++ {
		f.setBlock(out, j, f.base.Add(f.block(a, j), f.block(b, j)))
	}
	return out
}

func (f *resExtField) Sub(a, b []*big.Rat) []*big.Rat {
	out := f.Zero()
	for j := 0; j < f.deg; j++ {
		f.setBlock(out, j, f.base.Sub(f.block(a, j), f.block(b, j)))
	}
	return out
}

func (f *resExtField) Mul(a, b []*big.Rat) ([]*big.Rat, bool) {
	raw := make([][]*big.Rat, 2*f.deg-1)
	for i := range raw {
		raw[i] = f.base.Zero()
	}
	for i := 0; i < f.deg; i++ {
		ai := f.block(a, i)
		if f.base.IsZero(ai) {
			continue
		}
		for j := 0; j < f.deg; j++ {
			bj := f.block(b, j)
			if f.base.IsZero(bj) {
				continue
			}
			p, ok := f.base.Mul(ai, bj)
			if !ok {
				return nil, false
			}
			raw[i+j] = f.base.Add(raw[i+j], p)
		}
	}
	for i := len(raw) - 1; i >= f.deg; i-- {
		if f.base.IsZero(raw[i]) {
			continue
		}
		c := raw[i]
		raw[i] = f.base.Zero()
		for j := 0; j < f.deg; j++ {
			p, ok := f.base.Mul(c, f.pi[j])
			if !ok {
				return nil, false
			}
			raw[i-f.deg+j] = f.base.Sub(raw[i-f.deg+j], p)
		}
	}
	out := f.Zero()
	for j := 0; j < f.deg; j++ {
		f.setBlock(out, j, raw[j])
	}
	return out, true
}

// Inv uses the extended Euclidean algorithm in base[c]; π is irreducible over base, so every
// nonzero element is invertible. A non-invertible pivot is reported rather than approximated.
func (f *resExtField) Inv(a []*big.Rat) ([]*big.Rat, bool) {
	if f.IsZero(a) {
		return nil, false
	}
	deg := func(p [][]*big.Rat) int {
		for i := len(p) - 1; i >= 0; i-- {
			if !f.base.IsZero(p[i]) {
				return i
			}
		}
		return -1
	}
	clone := func(p [][]*big.Rat) [][]*big.Rat {
		out := make([][]*big.Rat, len(p))
		for i := range p {
			out[i] = append([]*big.Rat(nil), p[i]...)
		}
		return out
	}
	r0 := clone(f.pi)
	r1 := make([][]*big.Rat, f.deg)
	for j := 0; j < f.deg; j++ {
		r1[j] = append([]*big.Rat(nil), f.block(a, j)...)
	}
	s0 := [][]*big.Rat{f.base.Zero()}
	s1 := [][]*big.Rat{f.base.One()}

	subShiftScale := func(p, q [][]*big.Rat, k int, s []*big.Rat) ([][]*big.Rat, bool) {
		n := len(p)
		if len(q)+k > n {
			n = len(q) + k
		}
		out := make([][]*big.Rat, n)
		for i := range out {
			if i < len(p) {
				out[i] = append([]*big.Rat(nil), p[i]...)
			} else {
				out[i] = f.base.Zero()
			}
		}
		for i := range q {
			pr, ok := f.base.Mul(q[i], s)
			if !ok {
				return nil, false
			}
			out[i+k] = f.base.Sub(out[i+k], pr)
		}
		return out, true
	}

	for {
		d1 := deg(r1)
		if d1 < 0 {
			return nil, false
		}
		if d1 == 0 {
			break
		}
		d0 := deg(r0)
		if d0 < d1 {
			r0, r1 = r1, r0
			s0, s1 = s1, s0
			continue
		}
		inv, ok := f.base.Inv(r1[d1])
		if !ok {
			return nil, false
		}
		q, ok := f.base.Mul(r0[d0], inv)
		if !ok {
			return nil, false
		}
		nr, ok1 := subShiftScale(r0, r1, d0-d1, q)
		ns, ok2 := subShiftScale(s0, s1, d0-d1, q)
		if !ok1 || !ok2 {
			return nil, false
		}
		if deg(nr) >= d0 {
			return nil, false
		}
		r0, s0 = nr, ns
		r0, r1 = r1, r0
		s0, s1 = s1, s0
	}
	invLead, ok := f.base.Inv(r1[0])
	if !ok {
		return nil, false
	}
	out := f.Zero()
	for j := 0; j < f.deg && j < len(s1); j++ {
		v, ok := f.base.Mul(s1[j], invLead)
		if !ok {
			return nil, false
		}
		f.setBlock(out, j, v)
	}
	return out, true
}

func (f *resExtField) IsZero(a []*big.Rat) bool {
	for j := 0; j < f.deg; j++ {
		if !f.base.IsZero(f.block(a, j)) {
			return false
		}
	}
	return true
}

// ---------- formal series over an exactField ----------

// fSeries is a truncated power series: index i is the coefficient of t^i.
type fSeries [][]*big.Rat

func seriesZeroF(f exactField, n int) fSeries {
	out := make(fSeries, n)
	for i := range out {
		out[i] = f.Zero()
	}
	return out
}

func seriesAddF(f exactField, a, b fSeries, n int) fSeries {
	out := seriesZeroF(f, n)
	for i := 0; i < n; i++ {
		if i < len(a) {
			out[i] = f.Add(out[i], a[i])
		}
		if i < len(b) {
			out[i] = f.Add(out[i], b[i])
		}
	}
	return out
}

func seriesSubF(f exactField, a, b fSeries, n int) fSeries {
	out := seriesZeroF(f, n)
	for i := 0; i < n; i++ {
		if i < len(a) {
			out[i] = f.Add(out[i], a[i])
		}
		if i < len(b) {
			out[i] = f.Sub(out[i], b[i])
		}
	}
	return out
}

func seriesMulF(f exactField, a, b fSeries, n int) (fSeries, bool) {
	out := seriesZeroF(f, n)
	for i := 0; i < len(a) && i < n; i++ {
		if f.IsZero(a[i]) {
			continue
		}
		for j := 0; j < len(b) && i+j < n; j++ {
			if f.IsZero(b[j]) {
				continue
			}
			p, ok := f.Mul(a[i], b[j])
			if !ok {
				return nil, false
			}
			out[i+j] = f.Add(out[i+j], p)
		}
	}
	return out, true
}

// seriesInvF inverts a series whose constant term is a unit.
func seriesInvF(f exactField, a fSeries, n int) (fSeries, bool) {
	if len(a) == 0 || f.IsZero(a[0]) {
		return nil, false
	}
	c0, ok := f.Inv(a[0])
	if !ok {
		return nil, false
	}
	out := seriesZeroF(f, n)
	out[0] = c0
	for i := 1; i < n; i++ {
		acc := f.Zero()
		for j := 1; j <= i && j < len(a); j++ {
			if f.IsZero(a[j]) {
				continue
			}
			p, ok := f.Mul(a[j], out[i-j])
			if !ok {
				return nil, false
			}
			acc = f.Add(acc, p)
		}
		v, ok := f.Mul(c0, acc)
		if !ok {
			return nil, false
		}
		out[i] = f.Sub(f.Zero(), v)
	}
	return out, true
}

// seriesScaleF multiplies every coefficient by a field element.
func seriesScaleF(f exactField, a fSeries, s []*big.Rat, n int) (fSeries, bool) {
	out := seriesZeroF(f, n)
	for i := 0; i < len(a) && i < n; i++ {
		v, ok := f.Mul(a[i], s)
		if !ok {
			return nil, false
		}
		out[i] = v
	}
	return out, true
}

// nullspaceOverField returns a basis of the right nullspace of an m×n matrix over f, by exact
// Gauss–Jordan. The Riemann–Roch constructor needs this over K rather than ℚ as soon as the
// places carry coordinates in a nontrivial coefficient field: the generator's coefficients then
// live in K, so the linear system must be solved there.
func nullspaceOverField(f exactField, rows [][][]*big.Rat, nCols int) ([][][]*big.Rat, bool) {
	m := len(rows)
	if nCols == 0 {
		return nil, true
	}
	M := make([][][]*big.Rat, m)
	for i := range rows {
		M[i] = make([][]*big.Rat, nCols)
		for j := 0; j < nCols; j++ {
			if j < len(rows[i]) && rows[i][j] != nil {
				M[i][j] = rows[i][j]
			} else {
				M[i][j] = f.Zero()
			}
		}
	}
	pivotOf := make([]int, 0, nCols)
	isPivot := make([]bool, nCols)
	r := 0
	for c := 0; c < nCols && r < m; c++ {
		p := -1
		for i := r; i < m; i++ {
			if !f.IsZero(M[i][c]) {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		M[r], M[p] = M[p], M[r]
		inv, ok := f.Inv(M[r][c])
		if !ok {
			return nil, false
		}
		for j := c; j < nCols; j++ {
			v, ok := f.Mul(M[r][j], inv)
			if !ok {
				return nil, false
			}
			M[r][j] = v
		}
		for i := 0; i < m; i++ {
			if i == r || f.IsZero(M[i][c]) {
				continue
			}
			factor := M[i][c]
			for j := c; j < nCols; j++ {
				p, ok := f.Mul(factor, M[r][j])
				if !ok {
					return nil, false
				}
				M[i][j] = f.Sub(M[i][j], p)
			}
		}
		isPivot[c] = true
		pivotOf = append(pivotOf, c)
		r++
	}

	var basis [][][]*big.Rat
	for free := 0; free < nCols; free++ {
		if isPivot[free] {
			continue
		}
		vec := make([][]*big.Rat, nCols)
		for j := range vec {
			vec[j] = f.Zero()
		}
		vec[free] = f.One()
		for ri, pc := range pivotOf {
			vec[pc] = f.Sub(f.Zero(), M[ri][free])
		}
		basis = append(basis, vec)
	}
	return basis, true
}
