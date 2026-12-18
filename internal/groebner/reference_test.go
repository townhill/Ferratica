package groebner

import (
	"slices"
)

// A reference engine for the tests: plain Buchberger over GF(p) with full reduction, the normal
// selection strategy (a pair of least lcm first) and no pair criteria, then minimalisation and
// inter-reduction. It shares no code with the engine except
// invMod (tested on its own), and orders monomials with its own refCmp.

type refTerm struct {
	e []uint16
	c uint32
}

// refPoly is a polynomial with its terms in decreasing order and nonzero coefficients.
type refPoly []refTerm

type refRing struct {
	ord Order
	p   uint32
	// work counts the terms axpy has merged; past budget (when budget > 0) the reference gives
	// up, so that the cost of a test trial is bounded deterministically.
	work, budget *int
}

func (r refRing) overBudget() bool { return r.budget != nil && *r.budget > 0 && *r.work > *r.budget }

// refCmp compares by the definitions: a graded order compares total degrees first; then Lex and
// DegLex look for the first variable where the exponents differ (the larger exponent wins), and
// DegRevLex for the last nonzero entry of a - b (a negative entry makes a the larger).
func (r refRing) refCmp(a, b []uint16) int {
	if r.ord != Lex {
		da, db := 0, 0
		for v := range a {
			da += int(a[v])
			db += int(b[v])
		}
		if da != db {
			return sign(da - db)
		}
	}
	if r.ord == DegRevLex {
		for v := len(a) - 1; v >= 0; v-- {
			if d := int(a[v]) - int(b[v]); d != 0 {
				return -sign(d)
			}
		}
		return 0
	}
	for v := range a {
		if d := int(a[v]) - int(b[v]); d != 0 {
			return sign(d)
		}
	}
	return 0
}

func sign(x int) int {
	switch {
	case x > 0:
		return 1
	case x < 0:
		return -1
	}
	return 0
}

// fromPoly converts an input polynomial: reduce coefficients, add repeated monomials, sort.
func (r refRing) fromPoly(f Poly, nvars int) refPoly {
	acc := map[string]uint64{}
	exps := map[string][]uint16{}
	for t, c := range f.Coeffs {
		e := f.Exps[t*nvars : t*nvars+nvars]
		k := string(slices.Clone(u16bytes(e)))
		acc[k] = (acc[k] + uint64(c)%uint64(r.p)) % uint64(r.p)
		exps[k] = e
	}
	var out refPoly
	for k, c := range acc {
		if c != 0 {
			out = append(out, refTerm{slices.Clone(exps[k]), uint32(c)})
		}
	}
	slices.SortFunc(out, func(a, b refTerm) int { return -r.refCmp(a.e, b.e) })
	return out
}

func u16bytes(e []uint16) []byte {
	b := make([]byte, 0, 2*len(e))
	for _, x := range e {
		b = append(b, byte(x), byte(x>>8))
	}
	return b
}

// axpy returns f + c*u*g, where u is an exponent vector.
func (r refRing) axpy(f refPoly, c uint32, u []uint16, g refPoly) refPoly {
	if r.work != nil {
		*r.work += len(f) + len(g)
	}
	var out refPoly
	i, j := 0, 0
	for i < len(f) || j < len(g) {
		var ge []uint16
		if j < len(g) {
			ge = make([]uint16, len(u))
			for v := range u {
				ge[v] = u[v] + g[j].e[v]
			}
		}
		switch {
		case j == len(g) || (i < len(f) && r.refCmp(f[i].e, ge) > 0):
			out = append(out, f[i])
			i++
		case i == len(f) || r.refCmp(f[i].e, ge) < 0:
			out = append(out, refTerm{ge, uint32(uint64(c) * uint64(g[j].c) % uint64(r.p))})
			j++
		default:
			s := (uint64(f[i].c) + uint64(c)*uint64(g[j].c)) % uint64(r.p)
			if s != 0 {
				out = append(out, refTerm{f[i].e, uint32(s)})
			}
			i++
			j++
		}
	}
	return out
}

func refDivides(a, b []uint16) bool {
	for v := range a {
		if a[v] > b[v] {
			return false
		}
	}
	return true
}

func refQuotient(a, b []uint16) []uint16 {
	q := make([]uint16, len(a))
	for v := range a {
		q[v] = a[v] - b[v]
	}
	return q
}

func (r refRing) monic(f refPoly) refPoly {
	inv := uint64(invMod(f[0].c, r.p))
	out := make(refPoly, len(f))
	for k, t := range f {
		out[k] = refTerm{t.e, uint32(uint64(t.c) * inv % uint64(r.p))}
	}
	return out
}

// normalForm fully reduces f by the monic polynomials gs.
func (r refRing) normalForm(f refPoly, gs []refPoly) refPoly {
	var rem refPoly
	for len(f) > 0 && !r.overBudget() {
		t := f[0]
		reduced := false
		for _, g := range gs {
			if refDivides(g[0].e, t.e) {
				f = r.axpy(f, r.p-t.c, refQuotient(t.e, g[0].e), g)
				reduced = true
				break
			}
		}
		if !reduced {
			rem = append(rem, t)
			f = f[1:]
		}
	}
	return rem
}

func (r refRing) sPoly(f, g refPoly) refPoly {
	l := make([]uint16, len(f[0].e))
	for v := range l {
		l[v] = max(f[0].e[v], g[0].e[v])
	}
	s := r.axpy(nil, 1, refQuotient(l, f[0].e), f)
	return r.axpy(s, r.p-1, refQuotient(l, g[0].e), g)
}

// referenceBasis returns the reduced Gröbner basis by Buchberger's algorithm, sorted by
// increasing leading monomial; ok is false when it gave up after budget merged terms (budget 0:
// no limit).
func referenceBasis(in []Poly, nvars int, ord Order, p uint32, budget int) (basis []refPoly, ok bool) {
	work := 0
	r := refRing{ord: ord, p: p, work: &work, budget: &budget}
	var gs []refPoly
	for _, f := range in {
		if g := r.fromPoly(f, nvars); len(g) > 0 {
			gs = append(gs, r.monic(g))
		}
	}
	type ij struct {
		i, j int
		lcm  []uint16
	}
	var pairs []ij
	addPairs := func(j int) {
		for i := range j {
			l := make([]uint16, nvars)
			for v := range l {
				l[v] = max(gs[i][0].e[v], gs[j][0].e[v])
			}
			pairs = append(pairs, ij{i, j, l})
		}
	}
	for j := range gs {
		addPairs(j)
	}
	for len(pairs) > 0 {
		if r.overBudget() {
			return nil, false
		}
		// The normal selection strategy: a pair with the least lcm.
		best := 0
		for k := range pairs {
			if r.refCmp(pairs[k].lcm, pairs[best].lcm) < 0 {
				best = k
			}
		}
		pr := pairs[best]
		pairs = slices.Delete(pairs, best, best+1)
		h := r.normalForm(r.sPoly(gs[pr.i], gs[pr.j]), gs)
		if len(h) == 0 {
			continue
		}
		gs = append(gs, r.monic(h))
		addPairs(len(gs) - 1)
	}
	basis = r.reduceBasis(gs)
	return basis, !r.overBudget()
}

// reduceBasis minimalises and inter-reduces a Gröbner basis.
func (r refRing) reduceBasis(gs []refPoly) []refPoly {
	slices.SortStableFunc(gs, func(a, b refPoly) int { return r.refCmp(a[0].e, b[0].e) })
	var minimal []refPoly
	for _, g := range gs {
		keep := true
		for _, h := range minimal {
			if refDivides(h[0].e, g[0].e) {
				keep = false
				break
			}
		}
		if keep {
			minimal = append(minimal, g)
		}
	}
	out := make([]refPoly, len(minimal))
	for k, g := range minimal {
		others := slices.Concat(minimal[:k], minimal[k+1:])
		out[k] = append(refPoly{g[0]}, r.normalForm(g[1:], others)...)
	}
	return out
}

// toPolys converts reference polynomials to the API form.
func toPolys(gs []refPoly) []Poly {
	out := make([]Poly, len(gs))
	for k, g := range gs {
		for _, t := range g {
			out[k].Exps = append(out[k].Exps, t.e...)
			out[k].Coeffs = append(out[k].Coeffs, t.c)
		}
	}
	return out
}
