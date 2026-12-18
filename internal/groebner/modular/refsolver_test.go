package modular

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"slices"
)

// A reference Buchberger algorithm over any field, for the tests: Gebauer-Möller pair update
// (Becker-Weispfenning UPDATE), normal selection strategy, full reduction with a heap of terms,
// then minimalisation and inter-reduction. Monomials are packed 8 bits per variable (at most 8
// variables, exponents at most 127), and each carries an order key that compares like the order.

type mono uint64

const highBits = 0x8080808080808080

func (a mono) divides(b mono) bool { return (uint64(b)|highBits-uint64(a))&highBits == highBits }

func (a mono) lcm(b mono) mono {
	var out uint64
	for s := 0; s < 64; s += 8 {
		out |= max(uint64(a)>>s&0xff, uint64(b)>>s&0xff) << s
	}
	return mono(out)
}

func (a mono) coprime(b mono) bool {
	for s := 0; s < 64; s += 8 {
		if uint64(a)>>s&0xff != 0 && uint64(b)>>s&0xff != 0 {
			return false
		}
	}
	return true
}

var errRefOverflow = errors.New("reference: exponent or degree too large for the packed monomials")

// order turns packed monomials into order keys.
type order struct {
	nvars int
	lex   bool
}

func (o order) pack(e []uint16) (mono, error) {
	var m uint64
	for i, x := range e {
		if x > 127 {
			return 0, errRefOverflow
		}
		m |= uint64(x) << (8 * i)
	}
	return mono(m), nil
}

func (o order) unpack(m mono) []uint16 {
	e := make([]uint16, o.nvars)
	for i := range e {
		e[i] = uint16(uint64(m) >> (8 * i) & 0xff)
	}
	return e
}

// key: lex is e_0, e_1, … from the top byte down; degrevlex is the degree, then 127 − e_{n−1},
// 127 − e_{n−2}, …, 127 − e_1 (e_0 is fixed by the degree).
func (o order) key(m mono) uint64 {
	e := func(i int) uint64 { return uint64(m) >> (8 * i) & 0xff }
	var k uint64
	if o.lex {
		for i := 0; i < o.nvars; i++ {
			k |= e(i) << (56 - 8*i)
		}
		return k
	}
	var deg uint64
	for i := 0; i < o.nvars; i++ {
		deg += e(i)
	}
	if deg > 255 {
		panic(errRefOverflow)
	}
	k = deg << 56
	for i := 1; i < o.nvars; i++ {
		k |= (127 - e(o.nvars-i)) << (56 - 8*i)
	}
	return k
}

func (o order) cmp(a, b []uint16) int {
	if o.lex {
		return slices.Compare(a, b)
	}
	return degrevlexCmp(a, b)
}

// degrevlexCmp compares in degrevlex with x_0 > x_1 > … (casbench's degrevlex_lt).
func degrevlexCmp(a, b []uint16) int {
	da, db := 0, 0
	for i := range a {
		da += int(a[i])
		db += int(b[i])
	}
	if da != db {
		if da < db {
			return -1
		}
		return 1
	}
	for i := len(a) - 1; i >= 0; i-- {
		if a[i] != b[i] {
			if a[i] > b[i] {
				return -1
			}
			return 1
		}
	}
	return 0
}

type field[C any] interface {
	add(a, b C) C
	mul(a, b C) C
	neg(a C) C
	inv(a C) C
	isZero(a C) bool
}

type gfField struct{ p uint64 }

func (f gfField) add(a, b uint64) uint64 { return (a + b) % f.p }
func (f gfField) mul(a, b uint64) uint64 { return a * b % f.p }
func (f gfField) neg(a uint64) uint64    { return (f.p - a) % f.p }
func (f gfField) inv(a uint64) uint64    { return invMod(a, f.p) }
func (f gfField) isZero(a uint64) bool   { return a == 0 }

type qField struct{}

func (qField) add(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, b) }
func (qField) mul(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }
func (qField) neg(a *big.Rat) *big.Rat    { return new(big.Rat).Neg(a) }
func (qField) inv(a *big.Rat) *big.Rat    { return new(big.Rat).Inv(a) }
func (qField) isZero(a *big.Rat) bool     { return a.Sign() == 0 }

type term[C any] struct {
	m mono
	k uint64
	c C
}

type poly[C any] []term[C] // decreasing keys; the reference keeps every element monic

type ring[C any, F field[C]] struct {
	f   F
	ord order
	all []poly[C]
}

func (r *ring[C, F]) monic(p poly[C]) poly[C] {
	inv := r.f.inv(p[0].c)
	out := make(poly[C], len(p))
	for i, t := range p {
		out[i] = term[C]{t.m, t.k, r.f.mul(t.c, inv)}
	}
	return out
}

// heapItem and termHeap: a max-heap of order keys with their monomials.
type heapItem struct {
	k uint64
	m mono
}

type termHeap []heapItem

func (h *termHeap) push(it heapItem) {
	*h = append(*h, it)
	a := *h
	for i := len(a) - 1; i > 0; {
		p := (i - 1) / 2
		if a[p].k >= a[i].k {
			break
		}
		a[p], a[i] = a[i], a[p]
		i = p
	}
}

func (h *termHeap) pop() heapItem {
	a := *h
	top := a[0]
	last := len(a) - 1
	a[0] = a[last]
	a = a[:last]
	for i := 0; ; {
		l, top := 2*i+1, i
		if l < len(a) && a[l].k > a[top].k {
			top = l
		}
		if l+1 < len(a) && a[l+1].k > a[top].k {
			top = l + 1
		}
		if top == i {
			break
		}
		a[i], a[top] = a[top], a[i]
		i = top
	}
	*h = a
	return top
}

// reduce returns the full normal form of Σ c_i·s_i·p_i (scaled summands) modulo the monic basis
// elements with indices in g.
func (r *ring[C, F]) reduce(sums []scaled[C], g []int) (poly[C], error) {
	acc := map[mono]C{}
	h := termHeap{}
	add := func(m mono, c C) {
		if old, ok := acc[m]; ok {
			acc[m] = r.f.add(old, c)
			return
		}
		acc[m] = c
		h.push(heapItem{r.ord.key(m), m})
	}
	for _, s := range sums {
		for _, t := range s.p {
			m := t.m + s.m
			if (uint64(m) & highBits) != 0 {
				return nil, errRefOverflow
			}
			add(m, r.f.mul(t.c, s.c))
		}
	}
	var out poly[C]
	for len(h) > 0 {
		it := h.pop()
		c := acc[it.m]
		delete(acc, it.m)
		if r.f.isZero(c) {
			continue
		}
		div := -1
		for _, i := range g {
			if r.all[i][0].m.divides(it.m) {
				div = i
				break
			}
		}
		if div < 0 {
			out = append(out, term[C]{it.m, it.k, c})
			continue
		}
		s, q := it.m-r.all[div][0].m, r.f.neg(c)
		for _, t := range r.all[div][1:] {
			m := t.m + s
			if (uint64(m) & highBits) != 0 {
				return nil, errRefOverflow
			}
			add(m, r.f.mul(t.c, q))
		}
	}
	return out, nil
}

type scaled[C any] struct {
	m mono
	c C
	p poly[C]
}

type pair struct {
	i, j int
	lcm  mono
	k    uint64
}

// update is Gebauer-Möller's installation of the criteria (Becker-Weispfenning UPDATE): new pairs
// with h, pruned by the chain and product criteria, old pairs pruned by h, and basis elements
// whose leading monomial h's divides dropped from the active set.
func (r *ring[C, F]) update(g []int, b []pair, h int) ([]int, []pair) {
	lh := r.all[h][0].m
	var c, d []pair
	for _, i := range g {
		l := lh.lcm(r.all[i][0].m)
		c = append(c, pair{i, h, l, r.ord.key(l)})
	}
	for len(c) > 0 {
		p := c[0]
		c = c[1:]
		keep := lh.coprime(r.all[p.i][0].m)
		if !keep {
			keep = true
			for _, q := range append(slices.Clip(c), d...) {
				if q.lcm.divides(p.lcm) {
					keep = false
					break
				}
			}
		}
		if keep {
			d = append(d, p)
		}
	}
	var nb []pair
	for _, p := range b {
		li := lh.lcm(r.all[p.i][0].m)
		lj := lh.lcm(r.all[p.j][0].m)
		if !lh.divides(p.lcm) || li == p.lcm || lj == p.lcm {
			nb = append(nb, p)
		}
	}
	for _, p := range d {
		if !lh.coprime(r.all[p.i][0].m) {
			nb = append(nb, p)
		}
	}
	var ng []int
	for _, i := range g {
		if !lh.divides(r.all[i][0].m) {
			ng = append(ng, i)
		}
	}
	return append(ng, h), nb
}

// groebner returns the reduced Gröbner basis of the input, elements in increasing order.
func (r *ring[C, F]) groebner(ctx context.Context, in []poly[C]) ([]poly[C], error) {
	var g []int
	var b []pair
	for _, f := range in {
		h, err := r.reduce([]scaled[C]{{0, r.f.inv(f[0].c), f}}, g)
		if err != nil {
			return nil, err
		}
		if len(h) > 0 {
			r.all = append(r.all, r.monic(h))
			g, b = r.update(g, b, len(r.all)-1)
		}
	}
	for len(b) > 0 {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		sel := 0
		for i := range b {
			if b[i].k < b[sel].k {
				sel = i
			}
		}
		p := b[sel]
		b = append(b[:sel], b[sel+1:]...)
		fi, fj := r.all[p.i], r.all[p.j]
		var one, minus C = fi[0].c, r.f.neg(fj[0].c) // both 1 and −1 since elements are monic
		h, err := r.reduce([]scaled[C]{{p.lcm - fi[0].m, one, fi}, {p.lcm - fj[0].m, minus, fj}}, g)
		if err != nil {
			return nil, err
		}
		if len(h) > 0 {
			r.all = append(r.all, r.monic(h))
			g, b = r.update(g, b, len(r.all)-1)
		}
	}
	return r.interreduce(g)
}

// interreduce reduces every element of the minimal basis g by the others.
func (r *ring[C, F]) interreduce(g []int) ([]poly[C], error) {
	var out []poly[C]
	for x, i := range g {
		others := slices.Delete(slices.Clone(g), x, x+1)
		f := r.all[i]
		tail, err := r.reduce([]scaled[C]{{0, f[0].c, f[1:]}}, others)
		if err != nil {
			return nil, err
		}
		out = append(out, append(poly[C]{f[0]}, tail...))
	}
	slices.SortFunc(out, func(a, b poly[C]) int {
		switch {
		case a[0].k < b[0].k:
			return -1
		case a[0].k > b[0].k:
			return 1
		}
		return 0
	})
	return out, nil
}

// refSolver is the reference Solver over GF(p).
func refSolver(nvars int, lex bool) Solver {
	ord := order{nvars, lex}
	if nvars > 8 {
		panic("reference: at most 8 variables")
	}
	return func(ctx context.Context, in []ModPoly, p uint32) ([]ModPoly, error) {
		r := &ring[uint64, gfField]{f: gfField{uint64(p)}, ord: ord}
		var polys []poly[uint64]
		for _, f := range in {
			q, err := packPoly(ord, f.Exps, len(f.Coeffs), func(i int) uint64 { return uint64(f.Coeffs[i]) })
			if err != nil {
				return nil, err
			}
			if len(q) > 0 {
				polys = append(polys, q)
			}
		}
		g, err := r.groebner(ctx, polys)
		if err != nil {
			return nil, err
		}
		out := make([]ModPoly, len(g))
		for i, f := range g {
			for _, t := range f {
				out[i].Exps = append(out[i].Exps, ord.unpack(t.m)...)
				out[i].Coeffs = append(out[i].Coeffs, uint32(t.c))
			}
		}
		return out, nil
	}
}

// refBasisQ is the exact reference: the reduced Gröbner basis over Q, computed with big.Rat.
func refBasisQ(in []IntPoly, nvars int, lex bool) ([]RatPoly, error) {
	ord := order{nvars, lex}
	r := &ring[*big.Rat, qField]{ord: ord}
	var polys []poly[*big.Rat]
	for _, f := range in {
		q, err := packPoly(ord, f.Exps, len(f.Coeffs), func(i int) *big.Rat { return new(big.Rat).SetInt(f.Coeffs[i]) })
		if err != nil {
			return nil, err
		}
		if len(q) > 0 {
			polys = append(polys, q)
		}
	}
	g, err := r.groebner(context.Background(), polys)
	if err != nil {
		return nil, err
	}
	out := make([]RatPoly, len(g))
	for i, f := range g {
		for _, t := range f {
			out[i].Exps = append(out[i].Exps, ord.unpack(t.m)...)
			out[i].Coeffs = append(out[i].Coeffs, t.c)
		}
	}
	return out, nil
}

// packPoly converts n terms to the reference representation, in decreasing order.
func packPoly[C any](ord order, exps []uint16, n int, coeff func(i int) C) (poly[C], error) {
	out := make(poly[C], n)
	for i := range out {
		m, err := ord.pack(exps[i*ord.nvars : (i+1)*ord.nvars])
		if err != nil {
			return nil, err
		}
		out[i] = term[C]{m, ord.key(m), coeff(i)}
	}
	slices.SortFunc(out, func(a, b term[C]) int {
		switch {
		case a.k > b.k:
			return -1
		case a.k < b.k:
			return 1
		}
		return 0
	})
	for i := 1; i < len(out); i++ {
		if out[i].k == out[i-1].k {
			return nil, fmt.Errorf("reference: repeated monomial")
		}
	}
	return out, nil
}
