package modular

import (
	"math/big"
	"slices"
	"sync"
	"sync/atomic"
)

// class accumulates the modular bases that share one leading-monomial sequence.
//
// Each coefficient is in one of two states. Open: vals[j] is its CRT value in [0, M), updated
// incrementally with every prime (MCA §5.4). Settled: rats[j] holds a rational reconstruction that
// agrees with every prime of the class so far; vals[j] is then stale and is no longer updated.
// Instead each new prime checks rats[j] (one word-sized reduction of its numerator and denominator),
// and a disagreement reopens the coefficient, recovering vals[j] = num·den⁻¹ mod M from the cached
// value. This caching is an implementation choice: a reconstruction r/t with |r|, t <= N that is
// still congruent modulo a larger M' is still the unique one for M' (N grows with M, MCA
// Thm 5.26), so it equals what reconstructing again would return.
type class struct {
	nvars  int
	cmp    func(a, b []uint16) int
	lead   []uint16 // leading exponent vectors of the elements, concatenated
	primes []uint64
	m      big.Int // product of primes
	elems  []elemAcc
	par    pool
	tried  bool // reconstruction failed and no prime has been folded in since
	probe  termRef
}

type termRef struct{ elem, term int }

// elemAcc is one element of the basis under construction.
type elemAcc struct {
	exps []uint16   // union of the supports seen, in decreasing order
	vals []big.Int  // CRT value of each open coefficient, in [0, M)
	rats []*big.Rat // reconstruction of each settled coefficient; nil while open
	open int        // number of open coefficients
	den  *big.Int   // lcm of the settled denominators, or nil if not known (see denominator)
}

func newClass(g []ModPoly, nvars int, cmp func(a, b []uint16) int, par pool) *class {
	c := &class{nvars: nvars, cmp: cmp, par: par, probe: termRef{-1, -1}}
	c.lead = make([]uint16, 0, len(g)*nvars)
	for _, f := range g {
		c.lead = append(c.lead, f.Exps[:nvars]...)
	}
	c.elems = make([]elemAcc, len(g))
	return c
}

func (c *class) sameLeads(g []ModPoly, nvars int) bool {
	if len(g) != len(c.elems) {
		return false
	}
	for i, f := range g {
		if !slices.Equal(f.Exps[:nvars], c.lead[i*nvars:(i+1)*nvars]) {
			return false
		}
	}
	return true
}

// primeStep is what folding one prime into a class needs: the modulus M before it and M⁻¹ mod p.
type primeStep struct {
	p     uint64
	mPrev big.Int
	inv   uint64
	basis []ModPoly
}

// fold adds the results, all of this class, to the accumulator. The first prime of a new class
// initializes it; the others are CRT steps, run in parallel over the elements.
func (c *class) fold(results []modResult) {
	if len(c.primes) == 0 {
		c.init(results[0])
		results = results[1:]
	}
	results = c.withoutDenominatorDivisors(results)
	if len(results) == 0 {
		return
	}
	c.tried = false
	steps := make([]primeStep, len(results))
	for i, res := range results {
		s := &steps[i]
		s.p, s.basis = res.p, res.basis
		s.mPrev.Set(&c.m)
		s.inv = invMod(modWords(c.m.Bits(), s.p), s.p)
		c.m.Mul(&c.m, new(big.Int).SetUint64(s.p))
		c.primes = append(c.primes, s.p)
	}
	c.par.forEach(len(c.elems), c.termCount()*len(steps), func(i int, sc *scratch) bool {
		for k := range steps {
			c.elems[i].foldStep(&steps[k], steps[k].basis[i], c.nvars, c.cmp, sc)
		}
		return true
	})
}

// withoutDenominatorDivisors holds out the primes that divide the denominator of a settled
// coefficient. If that reconstruction is right, the prime divides a denominator of G and is
// unlucky by Pauer Prop 6.1 (p.481: a lucky prime is prime to the denominators of G), even though
// its leading monomials agree; folded in, it would make every later reconstruction of that
// coefficient fail, and the class would never stabilise. If the reconstruction is wrong, a good
// prime is lost and nothing else. (A bad prime that arrives before the coefficient is settled is
// not caught: see the package documentation.)
func (c *class) withoutDenominatorDivisors(results []modResult) []modResult {
	kept := make([]modResult, 0, len(results))
	sc := new(scratch)
outer:
	for _, res := range results {
		for i := range c.elems {
			if modWords(c.elems[i].denominator(sc).Bits(), res.p) == 0 {
				continue outer
			}
		}
		kept = append(kept, res)
	}
	return kept
}

func (c *class) init(res modResult) {
	c.primes = append(c.primes, res.p)
	c.m.SetUint64(res.p)
	for i, f := range res.basis {
		e := &c.elems[i]
		e.exps = slices.Clone(f.Exps)
		e.vals = make([]big.Int, len(f.Coeffs))
		e.rats = make([]*big.Rat, len(f.Coeffs))
		e.open = len(f.Coeffs)
		for j, v := range f.Coeffs {
			e.vals[j].SetUint64(uint64(v))
		}
	}
}

func (c *class) termCount() int {
	n := 0
	for i := range c.elems {
		n += len(c.elems[i].exps)
	}
	if c.nvars > 0 {
		n /= c.nvars
	}
	return n
}

// foldStep folds one prime into the element. A monomial missing from g has residue 0 modulo p; a
// monomial new to the element had value 0 modulo every earlier prime, which is what a zero CRT
// value already says.
func (e *elemAcc) foldStep(s *primeStep, g ModPoly, nv int, cmp func(a, b []uint16) int, sc *scratch) {
	if slices.Equal(e.exps, g.Exps) {
		for j, v := range g.Coeffs {
			e.update(j, uint64(v), s, sc)
		}
		return
	}
	res := e.merge(g, nv, cmp)
	for j, v := range res {
		e.update(j, uint64(v), s, sc)
	}
}

// merge replaces the support by its union with g's (two-pointer walk, both decreasing) and returns
// g's residue for every term of the union, 0 where g has none.
func (e *elemAcc) merge(g ModPoly, nv int, cmp func(a, b []uint16) int) []uint32 {
	n0, n1 := len(e.rats), len(g.Coeffs)
	exps := make([]uint16, 0, len(e.exps)+len(g.Exps))
	vals := make([]big.Int, 0, n0+n1)
	rats := make([]*big.Rat, 0, n0+n1)
	res := make([]uint32, 0, n0+n1)
	i, j := 0, 0
	for i < n0 || j < n1 {
		d := 0
		switch {
		case i == n0:
			d = -1
		case j == n1:
			d = 1
		default:
			d = cmp(e.exps[i*nv:(i+1)*nv], g.Exps[j*nv:(j+1)*nv])
		}
		if d >= 0 { // the element's term comes first, or both have it
			exps = append(exps, e.exps[i*nv:(i+1)*nv]...)
			vals = append(vals, e.vals[i]) // a move: the old slice is dropped below
			rats = append(rats, e.rats[i])
			v := uint32(0)
			if d == 0 {
				v = g.Coeffs[j]
				j++
			}
			res = append(res, v)
			i++
			continue
		}
		exps = append(exps, g.Exps[j*nv:(j+1)*nv]...)
		vals = append(vals, big.Int{})
		rats = append(rats, nil)
		res = append(res, g.Coeffs[j])
		e.open++
		j++
	}
	e.exps, e.vals, e.rats = exps, vals, rats
	return res
}

// update folds the residue v of term j modulo s.p: x ← x + M·((v − x)·M⁻¹ mod p) (MCA §5.4).
func (e *elemAcc) update(j int, v uint64, s *primeStep, sc *scratch) {
	p := s.p
	if q := e.rats[j]; q != nil {
		d := modWords(q.Denom().Bits(), p)
		if d != 0 && modInt(q.Num(), p) == d*v%p {
			return
		}
		e.reopen(j, &s.mPrev)
	}
	x := &e.vals[j]
	k := (v + p - modWords(x.Bits(), p)) % p * s.inv % p
	if k != 0 {
		sc.k.SetUint64(k)
		sc.t.Mul(&s.mPrev, &sc.k)
		x.Add(x, &sc.t)
	}
}

// reopen turns a settled coefficient back into an open one: its cached value agreed with every
// prime of mPrev, and its denominator is invertible modulo mPrev (it was coprime to M when it was
// accepted, and every later prime checked it), so num·den⁻¹ mod mPrev is its CRT value.
func (e *elemAcc) reopen(j int, mPrev *big.Int) {
	q := e.rats[j]
	x := &e.vals[j]
	if x.ModInverse(q.Denom(), mPrev) == nil {
		panic("modular: a cached denominator is not invertible modulo the primes it was checked against")
	}
	x.Mul(x, q.Num())
	x.Mod(x, mPrev)
	e.rats[j] = nil
	e.open++
	e.den = nil
}

// scratch holds per-goroutine temporaries.
type scratch struct {
	k, t, y, z big.Int
	r          [4]big.Int
	q, rem     big.Int
}

// defaultSerialBelow is the amount of work (coefficient operations) under which per-element work
// runs on the calling goroutine: starting goroutines would cost more than it saves.
const defaultSerialBelow = 4096

// pool runs per-element work on up to workers goroutines.
type pool struct {
	workers     int
	serialBelow int // run serially when the work (terms, times primes when folding) is smaller
}

// forEach calls f(i, sc) for i in [0, n), on goroutines that take indices one at a time (elements
// differ widely in size). f returns false to stop the loop early; indices not yet started are then
// skipped. It reports whether every call returned true.
func (pl pool) forEach(n, work int, f func(i int, sc *scratch) bool) bool {
	workers := min(pl.workers, n)
	if workers <= 1 || work < pl.serialBelow {
		sc := new(scratch)
		for i := 0; i < n; i++ {
			if !f(i, sc) {
				return false
			}
		}
		return true
	}
	var next atomic.Int64
	var stopped atomic.Bool
	var wg sync.WaitGroup
	var relay panicRelay
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			defer relay.catch(func() { stopped.Store(true) })
			sc := new(scratch)
			for !stopped.Load() {
				i := int(next.Add(1) - 1)
				if i >= n {
					return
				}
				if !f(i, sc) {
					stopped.Store(true)
				}
			}
		}()
	}
	wg.Wait()
	relay.rethrow()
	return !stopped.Load()
}
