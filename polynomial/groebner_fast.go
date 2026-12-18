package polynomial

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"math/big"
	"math/bits"
	"sort"
	"strings"
)

// A Buchberger engine for the command-line 'groebner', over Q and over GF(p).
//
// groebner.go's GroebnerBasisBuchberger works on monomial maps with big.Rat coefficients and no
// pair criteria; it is the reference implementation (the tests compare the two, the reduced basis
// being unique) but does not finish the standard benchmark systems. This engine is the same
// algorithm with the usual machinery (Cox-Little-O'Shea, Ideals, Varieties, and Algorithms,
// Ch. 2 §7 and §10; Becker-Weispfenning, Gröbner Bases, §5.5, and Gebauer-Möller, JSC 6 (1988),
// pdf/Gebauer_Moeller_On_an_Installation_of_Buchbergers_Algorithm_JSC_1988.pdf, Algorithm 4.4
// update, pp.282-283, for the pair criteria):
//
//   - packed monomials (total degree, then one uint16 per variable), polynomials as term lists
//     sorted by the monomial order;
//   - the Gebauer-Möller update of the pair set (their criteria M, F and B, and the product
//     criterion), and selection of the pair of least sugar degree;
//   - over Q, fraction-free arithmetic on primitive integer polynomials; over GF(p), monic
//     polynomials with word-sized coefficients.
//
// The result is the reduced Gröbner basis: minimal, every tail reduced, every element monic.

// gbMono is a packed monomial: bytes 0-1 the total degree, then two bytes per variable, all
// big-endian, so that string comparison is the graded lexicographic order.
type gbMono string

func gbMonoFromExps(exps []int) (gbMono, error) {
	b := make([]byte, 2, 2+2*len(exps))
	deg := 0
	for _, e := range exps {
		deg += e
		b = binary.BigEndian.AppendUint16(b, uint16(e))
	}
	if deg > 0xffff {
		return "", fmt.Errorf("groebner: degree %d is too large", deg)
	}
	binary.BigEndian.PutUint16(b, uint16(deg))
	return gbMono(b), nil
}

func (m gbMono) deg() int      { return int(m[0])<<8 | int(m[1]) }
func (m gbMono) exp(v int) int { return int(m[2+2*v])<<8 | int(m[3+2*v]) }
func (m gbMono) nvars() int    { return (len(m) - 2) / 2 }
func (m gbMono) divides(n gbMono) bool {
	for i := 2; i < len(m); i += 2 {
		if m[i] > n[i] || (m[i] == n[i] && m[i+1] > n[i+1]) {
			return false
		}
	}
	return true
}

// gbCombine returns the monomial with exponents f(a_v, b_v).
func gbCombine(a, b gbMono, f func(x, y int) int) gbMono {
	out := make([]byte, len(a))
	deg := 0
	for v := 0; v < a.nvars(); v++ {
		e := f(a.exp(v), b.exp(v))
		if e < 0 || e > 0xffff {
			panic(errGroebnerDegree)
		}
		deg += e
		out[2+2*v], out[3+2*v] = byte(e>>8), byte(e)
	}
	if deg > 0xffff {
		panic(errGroebnerDegree)
	}
	out[0], out[1] = byte(deg>>8), byte(deg)
	return gbMono(out)
}

var errGroebnerDegree = errors.New("groebner: a degree left the supported range")

func gbMul(a, b gbMono) gbMono { return gbCombine(a, b, func(x, y int) int { return x + y }) }
func gbDiv(a, b gbMono) gbMono { return gbCombine(a, b, func(x, y int) int { return x - y }) }
func gbLCM(a, b gbMono) gbMono {
	return gbCombine(a, b, func(x, y int) int {
		if x > y {
			return x
		}
		return y
	})
}

func gbCoprime(a, b gbMono) bool {
	for v := 0; v < a.nvars(); v++ {
		if a.exp(v) > 0 && b.exp(v) > 0 {
			return false
		}
	}
	return true
}

// gbCompare returns the comparison function of a monomial order (positive: a > b).
func gbCompare(kind MonomialOrderKind) (func(a, b gbMono) int, error) {
	switch kind {
	case MonomialOrderLex:
		return func(a, b gbMono) int { return strings.Compare(string(a[2:]), string(b[2:])) }, nil
	case MonomialOrderGrLex:
		return func(a, b gbMono) int { return strings.Compare(string(a), string(b)) }, nil
	case MonomialOrderGrevlex:
		return func(a, b gbMono) int {
			if a[0] != b[0] || a[1] != b[1] {
				return strings.Compare(string(a[:2]), string(b[:2]))
			}
			// Equal degree: the monomial with the smaller exponent in the last variable where
			// they differ is the larger one.
			for i := len(a) - 2; i >= 2; i -= 2 {
				if a[i] != b[i] || a[i+1] != b[i+1] {
					return strings.Compare(string(b[i:i+2]), string(a[i:i+2]))
				}
			}
			return 0
		}, nil
	}
	return nil, fmt.Errorf("groebner: unsupported monomial order")
}

// gbField is the coefficient arithmetic. Over GF(p) the elements are residues; over Q the engine
// works fraction-free, so the "field" is Z and cancel returns cofactors instead of a quotient.
type gbField[C any] interface {
	isZero(a C) bool
	mul(a, b C) C
	sub(a, b C) C // a - b
	// cancel returns mf, mg with mf*cf - mg*cg = 0, and whether mf is 1.
	cancel(cf, cg C) (mf, mg C, mfIsOne bool)
	// normalize makes a polynomial canonical up to a unit: monic, or primitive with a positive
	// leading coefficient.
	normalize(coeffs []C)
	// size is the cost of one coefficient in machine words, for the work meter.
	size(a C) int
}

type gbTerm[C any] struct {
	m gbMono
	c C
}

type gbPoly[C any] struct {
	t     []gbTerm[C]
	sugar int
}

type gbPair struct {
	i, j  int
	lcm   gbMono
	sugar int
}

type gbEngine[C any] struct {
	f      gbField[C]
	cmp    func(a, b gbMono) int
	basis  []gbPoly[C]
	active []bool // false: the leading monomial is a multiple of a later element's
	pairs  []gbPair
	meter  *gbMeter // nil: unmetered and not cancellable
}

// gbMeter counts the work of a run, in coefficient words touched by the reduction steps, and polls
// ctx for cancellation.
type gbMeter struct {
	ctx             context.Context
	work, nextCheck int64
	// onHeadStart, if not nil, is called once, when the work reaches headStartWork.
	onHeadStart   func()
	headStartWork int64
	// throttle, if not nil, limits the run's share of the elapsed time (groebner_f4.go).
	throttle *gbThrottle
}

// gbAbort carries an error out of a run by panic; run recovers it.
type gbAbort struct{ err error }

// gbMeterCheckEvery is how much work passes between two polls of the context.
const gbMeterCheckEvery = 1 << 14

func (m *gbMeter) charge(cost int64) {
	m.work += cost
	if m.onHeadStart != nil && m.work >= m.headStartWork {
		f := m.onHeadStart
		m.onHeadStart = nil
		f()
	}
	if m.work >= m.nextCheck {
		m.nextCheck = m.work + gbMeterCheckEvery
		if err := m.ctx.Err(); err != nil {
			panic(gbAbort{err})
		}
		if m.throttle != nil {
			m.throttle.pause(m.ctx, m.work)
		}
	}
}

// termWork is the cost of a term list for the meter.
func (e *gbEngine[C]) termWork(ts []gbTerm[C]) int64 {
	w := 0
	for _, t := range ts {
		w += e.f.size(t.c)
	}
	return int64(w)
}

// scaledSub returns mf*a - mg*m*b, both term lists sorted descending.
func (e *gbEngine[C]) scaledSub(a []gbTerm[C], mf C, mfIsOne bool, b []gbTerm[C], mg C, m gbMono) []gbTerm[C] {
	out := make([]gbTerm[C], 0, len(a)+len(b))
	i, j := 0, 0
	var bm gbMono
	if j < len(b) {
		bm = gbMul(b[j].m, m)
	}
	scaleA := func(c C) C {
		if mfIsOne {
			return c
		}
		return e.f.mul(mf, c)
	}
	var zero C
	for i < len(a) || j < len(b) {
		var c int
		switch {
		case j >= len(b):
			c = 1
		case i >= len(a):
			c = -1
		default:
			c = e.cmp(a[i].m, bm)
		}
		switch {
		case c > 0:
			out = append(out, gbTerm[C]{a[i].m, scaleA(a[i].c)})
			i++
		case c < 0:
			out = append(out, gbTerm[C]{bm, e.f.sub(zero2(e.f, zero), e.f.mul(mg, b[j].c))})
			j++
		default:
			if v := e.f.sub(scaleA(a[i].c), e.f.mul(mg, b[j].c)); !e.f.isZero(v) {
				out = append(out, gbTerm[C]{bm, v})
			}
			i++
			j++
		}
		if c <= 0 && j < len(b) {
			bm = gbMul(b[j].m, m)
		}
	}
	return out
}

// zero2 returns the additive zero of the field (the zero value of C need not be one: *big.Int).
func zero2[C any](f gbField[C], z C) C {
	if zf, ok := any(f).(interface{ zero() C }); ok {
		return zf.zero()
	}
	return z
}

// reducer finds an active basis element whose leading monomial divides m.
func (e *gbEngine[C]) reducer(m gbMono, skip int) int {
	for k := range e.basis {
		if k != skip && e.active[k] && e.basis[k].t[0].m.divides(m) {
			return k
		}
	}
	return -1
}

// normalForm fully reduces p (head and tail) by the active basis elements other than skip.
func (e *gbEngine[C]) normalForm(p gbPoly[C], skip int) gbPoly[C] {
	rest := p.t
	var done []gbTerm[C]
	steps := 0
	for len(rest) > 0 {
		k := e.reducer(rest[0].m, skip)
		if k < 0 {
			done = append(done, rest[0])
			rest = rest[1:]
			continue
		}
		g := e.basis[k]
		mf, mg, mfIsOne := e.f.cancel(rest[0].c, g.t[0].c)
		m := gbDiv(rest[0].m, g.t[0].m)
		rest = e.scaledSub(rest[1:], mf, mfIsOne, g.t[1:], mg, m)
		if !mfIsOne {
			for d := range done {
				done[d].c = e.f.mul(mf, done[d].c)
			}
		}
		if e.meter != nil {
			e.meter.charge(e.termWork(rest) + e.termWork(done))
		}
		if steps++; steps%32 == 0 && !mfIsOne {
			// Fraction-free arithmetic: keep the integers from growing unboundedly.
			all := make([]C, 0, len(done)+len(rest))
			for _, t := range done {
				all = append(all, t.c)
			}
			for _, t := range rest {
				all = append(all, t.c)
			}
			e.f.normalize(all)
			for d := range done {
				done[d].c = all[d]
			}
			for r := range rest {
				rest[r].c = all[len(done)+r]
			}
		}
	}
	out := gbPoly[C]{t: done, sugar: p.sugar}
	e.normalizePoly(&out)
	return out
}

func (e *gbEngine[C]) normalizePoly(p *gbPoly[C]) {
	if len(p.t) == 0 {
		return
	}
	cs := make([]C, len(p.t))
	for i, t := range p.t {
		cs[i] = t.c
	}
	e.f.normalize(cs)
	for i := range p.t {
		p.t[i].c = cs[i]
	}
}

func (e *gbEngine[C]) sPolynomial(pr gbPair) gbPoly[C] {
	a, b := e.basis[pr.i], e.basis[pr.j]
	ma, mb := gbDiv(pr.lcm, a.t[0].m), gbDiv(pr.lcm, b.t[0].m)
	// mf*(ma*a) - mg*(mb*b): shift a's tail first, then subtract.
	mf, mg, mfIsOne := e.f.cancel(a.t[0].c, b.t[0].c)
	shifted := make([]gbTerm[C], len(a.t)-1)
	for i, t := range a.t[1:] {
		shifted[i] = gbTerm[C]{gbMul(t.m, ma), t.c}
	}
	return gbPoly[C]{t: e.scaledSub(shifted, mf, mfIsOne, b.t[1:], mg, mb), sugar: pr.sugar}
}

// add appends h to the basis and updates the pair set (Gebauer-Möller).
func (e *gbEngine[C]) add(h gbPoly[C]) {
	t := len(e.basis)
	lm := h.t[0].m
	// Criterion B: an old pair (i, j) is superfluous when lm(h) divides its lcm and both
	// lcm(i, h) and lcm(j, h) differ from it.
	kept := e.pairs[:0]
	for _, p := range e.pairs {
		if lm.divides(p.lcm) && gbLCM(e.basis[p.i].t[0].m, lm) != p.lcm && gbLCM(e.basis[p.j].t[0].m, lm) != p.lcm {
			continue
		}
		kept = append(kept, p)
	}
	e.pairs = kept

	type cand struct {
		gbPair
		coprime bool
	}
	var cands []cand
	for i := range e.basis {
		if !e.active[i] {
			continue
		}
		gi := e.basis[i]
		l := gbLCM(gi.t[0].m, lm)
		sugar := gi.sugar + l.deg() - gi.t[0].m.deg()
		if s := h.sugar + l.deg() - lm.deg(); s > sugar {
			sugar = s
		}
		cands = append(cands, cand{gbPair{i, t, l, sugar}, gbCoprime(gi.t[0].m, lm)})
	}
	// Criteria M and F: drop (i, t) when another (j, t) has an lcm properly dividing it, or the
	// same lcm and comes first. Deviation from Gebauer-Möller (p.282), which keep a coprime pair
	// of an equal-lcm class when there is one, so that the product criterion then drops the
	// class: here the first pair is kept even when another is coprime. That only keeps a pair the
	// paper would drop, so the result is still a Gröbner basis; the F4 engine
	// (internal/groebner) follows the paper.
	var fresh []cand
	for a, ca := range cands {
		drop := false
		for b, cb := range cands {
			if a == b || !cb.lcm.divides(ca.lcm) {
				continue
			}
			if cb.lcm != ca.lcm || b < a {
				drop = true
				break
			}
		}
		if !drop {
			fresh = append(fresh, ca)
		}
	}
	// Product criterion: coprime leading monomials reduce to zero.
	for _, c := range fresh {
		if !c.coprime {
			e.pairs = append(e.pairs, c.gbPair)
		}
	}
	// Elements whose leading monomial h's divides are no longer needed as reducers or in pairs.
	for i := range e.basis {
		if e.active[i] && lm.divides(e.basis[i].t[0].m) {
			e.active[i] = false
		}
	}
	e.basis = append(e.basis, h)
	e.active = append(e.active, true)
}

// selectPair removes and returns the pair of least sugar, then least lcm.
func (e *gbEngine[C]) selectPair() gbPair {
	best := 0
	for k := 1; k < len(e.pairs); k++ {
		p, q := e.pairs[k], e.pairs[best]
		if p.sugar < q.sugar || (p.sugar == q.sugar && e.cmp(p.lcm, q.lcm) < 0) {
			best = k
		}
	}
	p := e.pairs[best]
	e.pairs[best] = e.pairs[len(e.pairs)-1]
	e.pairs = e.pairs[:len(e.pairs)-1]
	return p
}

// run computes the reduced Gröbner basis of the input polynomials (term lists sorted descending,
// nonzero), sorted by increasing leading monomial.
func (e *gbEngine[C]) run(input []gbPoly[C]) (out []gbPoly[C], err error) {
	defer func() {
		if r := recover(); r != nil {
			if r == errGroebnerDegree {
				out, err = nil, errGroebnerDegree
				return
			}
			if a, ok := r.(gbAbort); ok {
				out, err = nil, a.err
				return
			}
			panic(r)
		}
	}()
	// Smaller leading monomials first: they make better reducers.
	sort.SliceStable(input, func(a, b int) bool { return e.cmp(input[a].t[0].m, input[b].t[0].m) < 0 })
	for _, p := range input {
		if r := e.normalForm(p, -1); len(r.t) > 0 {
			e.add(r)
		}
	}
	for len(e.pairs) > 0 {
		pr := e.selectPair()
		// A pair may still name an element that has since become redundant; its S-polynomial is
		// then covered by the pairs of the element that replaced it only under criterion B, so
		// it is computed regardless.
		if r := e.normalForm(e.sPolynomial(pr), -1); len(r.t) > 0 {
			e.add(r)
		}
	}
	// Minimal basis: the active elements; then reduce each tail by the others.
	for k := range e.basis {
		if !e.active[k] {
			continue
		}
		e.basis[k] = e.normalForm(e.basis[k], k)
	}
	for k := range e.basis {
		if e.active[k] {
			out = append(out, e.basis[k])
		}
	}
	sort.Slice(out, func(a, b int) bool { return e.cmp(out[a].t[0].m, out[b].t[0].m) < 0 })
	return out, nil
}

// --- GF(p) ---

type gbModP struct{ p uint64 }

func (f gbModP) isZero(a uint64) bool { return a == 0 }
func (gbModP) size(uint64) int        { return 1 }
func (f gbModP) mul(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, rem := bits.Div64(hi, lo, f.p)
	return rem
}
func (f gbModP) sub(a, b uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + f.p - b
}
func (f gbModP) inv(a uint64) uint64 {
	return new(big.Int).ModInverse(new(big.Int).SetUint64(a), new(big.Int).SetUint64(f.p)).Uint64()
}
func (f gbModP) cancel(cf, cg uint64) (uint64, uint64, bool) {
	if cg == 1 {
		return 1, cf, true
	}
	return 1, f.mul(cf, f.inv(cg)), true
}
func (f gbModP) normalize(cs []uint64) {
	if len(cs) == 0 || cs[0] == 1 {
		return
	}
	inv := f.inv(cs[0])
	for i := range cs {
		cs[i] = f.mul(cs[i], inv)
	}
}

// --- Q, fraction-free ---

type gbIntegers struct{}

func (gbIntegers) zero() *big.Int             { return new(big.Int) }
func (gbIntegers) isZero(a *big.Int) bool     { return a.Sign() == 0 }
func (gbIntegers) size(a *big.Int) int        { return len(a.Bits()) + 1 }
func (gbIntegers) mul(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) }
func (gbIntegers) sub(a, b *big.Int) *big.Int { return new(big.Int).Sub(a, b) }
func (gbIntegers) cancel(cf, cg *big.Int) (*big.Int, *big.Int, bool) {
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(cf), new(big.Int).Abs(cg))
	mf, mg := new(big.Int).Quo(cg, g), new(big.Int).Quo(cf, g)
	if mf.Sign() < 0 {
		mf.Neg(mf)
		mg.Neg(mg)
	}
	return mf, mg, mf.IsInt64() && mf.Int64() == 1
}
func (gbIntegers) normalize(cs []*big.Int) {
	if len(cs) == 0 {
		return
	}
	g := new(big.Int)
	for _, c := range cs {
		g.GCD(nil, nil, g, new(big.Int).Abs(c))
		if g.IsInt64() && g.Int64() == 1 {
			break
		}
	}
	if cs[0].Sign() < 0 {
		g.Neg(g)
	}
	if g.IsInt64() && g.Int64() == 1 {
		return
	}
	for i, c := range cs {
		cs[i] = new(big.Int).Quo(c, g)
	}
}

// GroebnerBasisStrings computes the reduced Gröbner basis of the ideal generated by the given
// polynomial expressions in the variables vars (in that order), over Q, or over GF(modulus) when
// modulus is not nil. order is degrevlex (also grevlex), deglex (grlex) or lex. Each basis element
// is returned fully expanded and monic; over GF(p) the coefficients are the symmetric residues.
// It runs the default engine, GroebnerMethodF4 (groebner_f4.go).
func GroebnerBasisStrings(polys, vars []string, order string, modulus *big.Int) ([]string, error) {
	return GroebnerBasisStringsMethod(polys, vars, order, modulus, GroebnerMethodF4)
}

// GroebnerBasisStringsMethod is GroebnerBasisStrings with a choice of engine: GroebnerMethodF4
// (also for "") or GroebnerMethodBuchberger. F4 applies to the degree orders and to moduli below
// 2^31; the Buchberger engine of this file does the rest.
func GroebnerBasisStringsMethod(polys, vars []string, order string, modulus *big.Int, method string) ([]string, error) {
	kind, err := gbOrderKind(order)
	if err != nil {
		return nil, err
	}
	useF4, err := gbUseF4(method, kind)
	if err != nil {
		return nil, err
	}
	inputs, err := gbParseInputs(polys, vars)
	if err != nil {
		return nil, err
	}
	if modulus != nil {
		if !modulus.IsUint64() || modulus.Uint64() >= 1<<62 || !modulus.ProbablyPrime(30) {
			return nil, fmt.Errorf("groebner: the modulus must be a prime below 2^62, got %s", modulus)
		}
		if useF4 && modulus.Uint64() < gbF4MaxModulus {
			return groebnerF4ModP(inputs, vars, kind, modulus)
		}
	} else if useF4 {
		return groebnerRationalsRace(inputs, vars, kind)
	}
	return groebnerBuchbergerStrings(inputs, vars, kind, modulus, nil)
}

func gbOrderKind(order string) (MonomialOrderKind, error) {
	switch strings.ToLower(strings.TrimSpace(order)) {
	case "", "degrevlex":
		order = "grevlex"
	case "deglex":
		order = "grlex"
	}
	kind, err := parseMonomialOrderKindStandalone(order)
	if err != nil {
		return 0, err
	}
	if _, err := gbCompare(kind); err != nil {
		return 0, err
	}
	return kind, nil
}

// gbParseInputs parses the polynomials in the variables vars (in that order), dropping zeros.
func gbParseInputs(polys, vars []string) ([]*spPoly, error) {
	g := newSpGens()
	for _, v := range vars {
		if !isStandaloneIdentifier(v) {
			return nil, fmt.Errorf("groebner: invalid variable %q", v)
		}
		if _, dup := g.index[v]; dup {
			return nil, fmt.Errorf("groebner: variable %s is listed twice", v)
		}
		if _, err := g.intern(v, false, true); err != nil {
			return nil, err
		}
	}
	var inputs []*spPoly
	for _, expr := range polys {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			return nil, err
		}
		p, err := spFromAST(parsed, g, false)
		if err != nil {
			return nil, fmt.Errorf("groebner: %w", err)
		}
		if len(g.names) > len(vars) {
			return nil, fmt.Errorf("groebner: symbol %s is not among the variables", g.names[len(vars)])
		}
		if !p.isZero() {
			inputs = append(inputs, p)
		}
	}
	return inputs, nil
}

// groebnerBuchbergerStrings runs the Buchberger engine of this file, over Q when modulus is nil,
// otherwise over GF(modulus) for a prime below 2^62. A non-nil meter limits and cancels the run.
func groebnerBuchbergerStrings(inputs []*spPoly, vars []string, kind MonomialOrderKind, modulus *big.Int, meter *gbMeter) ([]string, error) {
	cmp, err := gbCompare(kind)
	if err != nil {
		return nil, err
	}
	mono := func(key string) (gbMono, error) {
		exps := make([]int, len(vars))
		idx, exp := spKeyPairs(key)
		for j, gi := range idx {
			exps[gi] = exp[j]
		}
		return gbMonoFromExps(exps)
	}
	// text prints one polynomial from signed numerators over a common positive denominator.
	text := func(ms []gbMono, nums []*big.Int, den *big.Int) string {
		monos, coeffs := make([]string, len(ms)), make([]*big.Rat, len(ms))
		for i, m := range ms {
			monos[i] = gbMonoString(vars, m.exp)
			coeffs[i] = new(big.Rat).SetFrac(nums[i], den)
		}
		return gbTermsText(monos, coeffs)
	}

	if modulus != nil {
		field := gbModP{modulus.Uint64()}
		eng := &gbEngine[uint64]{f: field, cmp: cmp, meter: meter}
		var in []gbPoly[uint64]
		for _, p := range inputs {
			denInv := new(big.Int).ModInverse(p.den, modulus)
			if denInv == nil {
				return nil, fmt.Errorf("groebner: a coefficient has a denominator divisible by %s", modulus)
			}
			var q gbPoly[uint64]
			for key, c := range p.terms {
				r := new(big.Int).Mul(c, denInv)
				r.Mod(r, modulus)
				if r.Sign() == 0 {
					continue
				}
				m, err := mono(key)
				if err != nil {
					return nil, err
				}
				q.t = append(q.t, gbTerm[uint64]{m, r.Uint64()})
			}
			if len(q.t) == 0 {
				continue
			}
			sort.Slice(q.t, func(a, b int) bool { return cmp(q.t[a].m, q.t[b].m) > 0 })
			q.sugar = gbTotalDegree(q.t)
			in = append(in, q)
		}
		basis, err := eng.run(in)
		if err != nil {
			return nil, err
		}
		out := make([]string, len(basis))
		half := modulus.Uint64() / 2
		for i, p := range basis {
			ms, nums := make([]gbMono, len(p.t)), make([]*big.Int, len(p.t))
			for j, t := range p.t {
				ms[j], nums[j] = t.m, new(big.Int).SetUint64(t.c)
				if t.c > half {
					nums[j].Sub(nums[j], modulus)
				}
			}
			out[i] = text(ms, nums, big.NewInt(1))
		}
		return out, nil
	}

	eng := &gbEngine[*big.Int]{f: gbIntegers{}, cmp: cmp, meter: meter}
	var in []gbPoly[*big.Int]
	for _, p := range inputs {
		var q gbPoly[*big.Int]
		for key, c := range p.terms {
			m, err := mono(key)
			if err != nil {
				return nil, err
			}
			q.t = append(q.t, gbTerm[*big.Int]{m, new(big.Int).Set(c)}) // the denominator is a unit
		}
		sort.Slice(q.t, func(a, b int) bool { return cmp(q.t[a].m, q.t[b].m) > 0 })
		q.sugar = gbTotalDegree(q.t)
		eng.normalizePoly(&q)
		in = append(in, q)
	}
	basis, err := eng.run(in)
	if err != nil {
		return nil, err
	}
	out := make([]string, len(basis))
	for i, p := range basis {
		ms, nums := make([]gbMono, len(p.t)), make([]*big.Int, len(p.t))
		for j, t := range p.t {
			ms[j], nums[j] = t.m, t.c
		}
		out[i] = text(ms, nums, p.t[0].c) // monic: divide by the (positive) leading coefficient
	}
	return out, nil
}

func gbTotalDegree[C any](ts []gbTerm[C]) int {
	d := 0
	for _, t := range ts {
		if t.m.deg() > d {
			d = t.m.deg()
		}
	}
	return d
}
