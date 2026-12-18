package groebner

// Interned monomials.
//
// A monomial is an int32 id in a monoTable, which stores its exponent vector (uint16 per
// variable), its total degree, a divisibility mask and a hash. The hash is LINEAR in the
// exponents, hash(e) = sum_v e_v * r_v mod 2^64 with fixed pseudo-random r_v, so that
// hash(u*m) = hash(u) + hash(m) and a product can be looked up before its exponents are formed.
// The table is open addressing with linear probing.

// maxDegree is the largest total degree (hence the largest exponent) the engine represents.
const maxDegree = 1<<16 - 1

// monoSpec holds what every table of one computation shares: the number of variables, the hash
// weights and the layout of the divisibility masks. It is never written after newMonoSpec.
type monoSpec struct {
	nvars int
	ord   Order
	rv    []uint64 // hash weight of each variable
	// bitsPerVar > 0: variable v owns mask bits [v*bitsPerVar, (v+1)*bitsPerVar), and bit k of
	// them is set iff e_v > k. bitsPerVar == 0 (more than 64 variables): bit v%64 is set iff
	// e_v > 0. Either way a set bit of mask(a) that is clear in mask(b) is a variable with
	// a_v > b_v, so mask(a) &^ mask(b) != 0 proves that a does not divide b.
	bitsPerVar int
}

func newMonoSpec(nvars int, ord Order) *monoSpec {
	s := &monoSpec{nvars: nvars, ord: ord, rv: make([]uint64, nvars)}
	state := uint64(0x5eed_0f_f4_9b_0e_b1)
	for v := range s.rv {
		s.rv[v] = splitMix64(&state)
	}
	if nvars > 0 && nvars <= 64 {
		s.bitsPerVar = 64 / nvars
	}
	return s
}

// splitMix64 is Steele, Lea and Flood's SplitMix64 generator (OOPSLA 2014), used only to draw
// fixed hash weights.
func splitMix64(state *uint64) uint64 {
	*state += 0x9e3779b97f4a7c15
	z := *state
	z = (z ^ z>>30) * 0xbf58476d1ce4e5b9
	z = (z ^ z>>27) * 0x94d049bb133111eb
	return z ^ z>>31
}

func (s *monoSpec) hash(e []uint16) uint64 {
	var h uint64
	for v, x := range e {
		h += uint64(x) * s.rv[v]
	}
	return h
}

func (s *monoSpec) mask(e []uint16) uint64 {
	var m uint64
	if s.bitsPerVar == 0 {
		for v, x := range e {
			if x > 0 {
				m |= 1 << (uint(v) & 63)
			}
		}
		return m
	}
	b := s.bitsPerVar
	for v, x := range e {
		k := min(int(x), b)
		m |= (uint64(1)<<uint(k) - 1) << uint(v*b)
	}
	return m
}

// cmp returns the sign of a - b in the order; da, db are the total degrees.
func (s *monoSpec) cmp(a []uint16, da int32, b []uint16, db int32) int {
	if s.ord != Lex && da != db {
		if da < db {
			return -1
		}
		return 1
	}
	if s.ord == DegRevLex {
		for v := len(a) - 1; v >= 0; v-- {
			if a[v] != b[v] {
				if a[v] < b[v] {
					return 1
				}
				return -1
			}
		}
		return 0
	}
	for v := range a {
		if a[v] != b[v] {
			if a[v] > b[v] {
				return 1
			}
			return -1
		}
	}
	return 0
}

// monoTable interns monomials. The zero value is not usable; see newMonoTable.
type monoTable struct {
	*monoSpec
	exps   []uint16 // exponents of id at [id*nvars, (id+1)*nvars)
	hashes []uint64
	degs   []int32
	masks  []uint64
	slots  []int32 // id+1 of the monomial in the slot; 0 is empty
	shift  uint    // 64 - log2(len(slots))
	tmp    []uint16
}

func newMonoTable(spec *monoSpec, logSlots uint) *monoTable {
	t := &monoTable{monoSpec: spec, tmp: make([]uint16, spec.nvars)}
	t.slots = make([]int32, 1<<logSlots)
	t.shift = 64 - logSlots
	return t
}

func (t *monoTable) len() int { return len(t.degs) }

func (t *monoTable) exp(id int32) []uint16 {
	n := t.nvars
	return t.exps[int(id)*n : int(id)*n+n : int(id)*n+n]
}

// reset empties the table, keeping its storage.
func (t *monoTable) reset() {
	clear(t.slots)
	t.exps, t.hashes, t.degs, t.masks = t.exps[:0], t.hashes[:0], t.degs[:0], t.masks[:0]
}

// slot maps a hash to its home slot. The multiplication mixes the high bits of the linear hash
// into the top bits, which index the table (Knuth's multiplicative hashing).
func (t *monoTable) slot(h uint64) uint64 { return (h * 0x9e3779b97f4a7c15) >> t.shift }

// find returns the id of the monomial with exponents e and hash h, or -1.
func (t *monoTable) find(e []uint16, h uint64) int32 {
	m := uint64(len(t.slots) - 1)
	for i := t.slot(h); ; i = (i + 1) & m {
		s := t.slots[i]
		if s == 0 {
			return -1
		}
		if id := s - 1; t.hashes[id] == h && equalExps(t.exp(id), e) {
			return id
		}
	}
}

// intern returns the id of the monomial with exponents e (hash h, total degree d), adding it if
// it is new. e is copied.
func (t *monoTable) intern(e []uint16, h uint64, d int32) int32 {
	if id := t.find(e, h); id >= 0 {
		return id
	}
	return t.add(e, h, d)
}

// add appends a monomial known to be absent.
func (t *monoTable) add(e []uint16, h uint64, d int32) int32 {
	id := int32(len(t.degs))
	t.exps = append(t.exps, e...)
	t.hashes = append(t.hashes, h)
	t.degs = append(t.degs, d)
	t.masks = append(t.masks, t.mask(e))
	if 2*len(t.degs) > len(t.slots) {
		t.grow()
	} else {
		t.place(id)
	}
	return id
}

func (t *monoTable) place(id int32) {
	m := uint64(len(t.slots) - 1)
	i := t.slot(t.hashes[id])
	for t.slots[i] != 0 {
		i = (i + 1) & m
	}
	t.slots[i] = id + 1
}

func (t *monoTable) grow() {
	t.slots = make([]int32, 2*len(t.slots))
	t.shift--
	for id := range t.degs {
		t.place(int32(id))
	}
}

// product returns the id of u*m, where u has exponents eu, hash hu and degree du, and m is
// the monomial mid of the table src (which may be t itself). The caller guarantees
// du + deg(m) <= maxDegree, so no exponent sum overflows.
func (t *monoTable) product(eu []uint16, hu uint64, du int32, src *monoTable, mid int32) int32 {
	h := hu + src.hashes[mid]
	em := src.exp(mid)
	m := uint64(len(t.slots) - 1)
	for i := t.slot(h); ; i = (i + 1) & m {
		s := t.slots[i]
		if s == 0 {
			break
		}
		if id := s - 1; t.hashes[id] == h && equalSum(t.exp(id), eu, em) {
			return id
		}
	}
	e := t.tmp
	for v := range e {
		e[v] = eu[v] + em[v]
	}
	return t.add(e, h, du+src.degs[mid])
}

// copyFrom interns into t the monomial id of the table src.
func (t *monoTable) copyFrom(src *monoTable, id int32) int32 {
	return t.intern(src.exp(id), src.hashes[id], src.degs[id])
}

// cmpIDs compares two monomials of the table in the order.
func (t *monoTable) cmpIDs(a, b int32) int {
	return t.cmp(t.exp(a), t.degs[a], t.exp(b), t.degs[b])
}

// divides reports whether the monomial a of table ta divides the monomial b of table tb.
func divides(ta *monoTable, a int32, tb *monoTable, b int32) bool {
	if ta.masks[a]&^tb.masks[b] != 0 || ta.degs[a] > tb.degs[b] {
		return false
	}
	ea, eb := ta.exp(a), tb.exp(b)
	for v := range ea {
		if ea[v] > eb[v] {
			return false
		}
	}
	return true
}

func equalExps(a, b []uint16) bool {
	for v := range a {
		if a[v] != b[v] {
			return false
		}
	}
	return true
}

func equalSum(e, a, b []uint16) bool {
	for v := range e {
		if e[v] != a[v]+b[v] {
			return false
		}
	}
	return true
}

func totalDegree(e []uint16) int {
	d := 0
	for _, x := range e {
		d += int(x)
	}
	return d
}

// lcm interns into t the least common multiple of its monomials a and b. ok is false when its
// total degree exceeds maxDegree.
func (t *monoTable) lcm(a, b int32) (id int32, ok bool) {
	ea, eb, e := t.exp(a), t.exp(b), t.tmp
	d := 0
	for v := range e {
		e[v] = max(ea[v], eb[v])
		d += int(e[v])
	}
	if d > maxDegree {
		return 0, false
	}
	return t.intern(e, t.hash(e), int32(d)), true
}

// lcmDegree returns the total degree of lcm(a, b) for monomials of t.
func (t *monoTable) lcmDegree(a, b int32) int32 {
	ea, eb := t.exp(a), t.exp(b)
	d := 0
	for v := range ea {
		d += int(max(ea[v], eb[v]))
	}
	return int32(d)
}
