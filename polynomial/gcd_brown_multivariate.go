package polynomial

// Brown's dense modular gcd over Z[x_1, ..., x_v] (Ferratica-vibh).
//
// Source: W. S. Brown, "On Euclid's Algorithm and the Computation of Polynomial Greatest
// Common Divisors", J. ACM 18 (1971) 478-504, Section 4
// (CAS New Math Sources/GCD2.2/Brown1971.pdf; PDF page N = journal page 477+N):
//
//   - Algorithm M (Sec 4.3, pp.489-491): the gcd over Z, by images modulo primes, the
//     Chinese remainder algorithm, and the exact product check of Step (13).
//   - Algorithm P (Sec 4.5, pp.493-494): the gcd over Z_p[x_1..x_v], recursively, by images
//     at x_v = b and interpolation in x_v, with the degree check of Step (13).
//   - Algorithm U (Sec 4.7, p.495): the monic Euclidean gcd over Z_p[x].
//   - Unlucky primes and evaluations (Sec 4.4 Theorems 1-3, Sec 4.6 Theorems 4-5) are
//     detected, exactly as in Steps (6) and (9), by comparing degree vectors in the
//     lexicographic order of Sec 4.2 (p.488): a lucky image has the least degree vector.
//
// WHY. Over K = Q(params) the subresultant PRS carries a content that can be far larger than
// the gcd itself. For the Hermite denominator (a+b*x^2)^2*(c+d*x^2)*(e+f*x^2) the gcd with its
// derivative is a+b*x^2, but the PRS's last element is c*(a+b*x^2) with a content c that trips
// maxIntegralSubresultantPseudoDivisionWork. Without the budget, the exact-division check
// against that non-primitive candidate stalls. Brown's algorithm computes modular images, so
// coefficients never swell, and it returns the primitive gcd with its cofactors.
//
// TRUST. The answer is not taken on the strength of this implementation alone. Step (13) of
// Algorithm M is an exact identity over Z, G*H1* = gbar*F1 and G*H2* = gbar*F2, so G* is a
// common divisor. Maximality then follows from Brown's degree argument (every modular image
// has degree vector >= deg G). brownGCDPolyOverField additionally certifies, independently,
// that the cofactors are coprime over K[x] (MCA Lemma 6.25, as in
// polyCoprimeCertifiedBySpecialization). Only then is the result used.
//
// SCOPE (implementation guardrails, never a mathematical verdict; any decline leaves the
// caller on its previous path):
//   - at most brownMaxVars variables, exponents below 2^16;
//   - at most brownMaxPrimes primes in Algorithm M;
//   - at most brownMaxEvaluations univariate images in total. Brown's cost grows as the
//     product of the per-variable degrees (Sec 5), so this is the natural work currency here.

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"sync"
	"sync/atomic"
	"time"
)

var brownDebugLog = os.Getenv("BL_BROWN_LOG")

// brownMaxEvaluationsLimit is the effective evaluation budget (brownMaxEvaluations by default).
var brownMaxEvaluationsLimit = brownMaxEvaluations

// brownCoprimeProbeEvaluations is the budget of a call whose dense lower bound exceeds its
// evaluation budget: enough for Algorithm P's trivial-gcd exit at every level, not for a
// full interpolation.
const brownCoprimeProbeEvaluations = 256

const (
	brownMaxVars        = 12
	brownMaxPrimes      = 512
	brownMaxEvaluations = 50000
)

// brownMono is an exponent vector; index 0 is x_1, the lexicographically most significant.
type brownMono [brownMaxVars]uint16

// brownZPoly is a sparse polynomial over Z.
type brownZPoly map[brownMono]*big.Int

// brownPPoly is a sparse polynomial over Z_p with coefficients in [0, p).
type brownPPoly map[brownMono]uint64

// brownMonoCmp compares a and b lexicographically on indices [0, nv).
func brownMonoCmp(a, b brownMono, nv int) int {
	for i := 0; i < nv; i++ {
		if a[i] != b[i] {
			if a[i] < b[i] {
				return -1
			}
			return 1
		}
	}
	return 0
}

// brownMonoTruncate zeroes every exponent at index >= nv.
func brownMonoTruncate(m brownMono, nv int) brownMono {
	for i := nv; i < brownMaxVars; i++ {
		m[i] = 0
	}
	return m
}

func brownMonoIsZero(m brownMono, nv int) bool {
	for i := 0; i < nv; i++ {
		if m[i] != 0 {
			return false
		}
	}
	return true
}

// ---------------------------------------------------------------------------------------
// Arithmetic in Z_p (p < 2^31, so every product fits in a uint64).
// ---------------------------------------------------------------------------------------

func brownMulMod(a, b, p uint64) uint64 { return a * b % p }

func brownAddMod(a, b, p uint64) uint64 {
	s := a + b
	if s >= p {
		s -= p
	}
	return s
}

func brownSubMod(a, b, p uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + p - b
}

func brownPowMod(a, e, p uint64) uint64 {
	r := uint64(1)
	a %= p
	for e > 0 {
		if e&1 == 1 {
			r = brownMulMod(r, a, p)
		}
		a = brownMulMod(a, a, p)
		e >>= 1
	}
	return r
}

// brownInvMod is a^(p-2) mod p (Fermat), a != 0 mod p.
func brownInvMod(a, p uint64) uint64 { return brownPowMod(a, p-2, p) }

// ---------------------------------------------------------------------------------------
// Dense univariate polynomials over Z_p (index = degree, no trailing zeros; nil = 0).
// ---------------------------------------------------------------------------------------

func brownUniTrim(a []uint64) []uint64 {
	n := len(a)
	for n > 0 && a[n-1] == 0 {
		n--
	}
	if n == 0 {
		return nil
	}
	return a[:n]
}

func brownUniDeg(a []uint64) int { return len(a) - 1 }

func brownUniEval(a []uint64, b, p uint64) uint64 {
	r := uint64(0)
	for i := len(a) - 1; i >= 0; i-- {
		r = brownAddMod(brownMulMod(r, b, p), a[i], p)
	}
	return r
}

func brownUniScale(a []uint64, c, p uint64) []uint64 {
	if c == 0 || len(a) == 0 {
		return nil
	}
	out := make([]uint64, len(a))
	for i, v := range a {
		out[i] = brownMulMod(v, c, p)
	}
	return brownUniTrim(out)
}

func brownUniAdd(a, b []uint64, p uint64) []uint64 {
	if len(a) < len(b) {
		a, b = b, a
	}
	out := make([]uint64, len(a))
	copy(out, a)
	for i, v := range b {
		out[i] = brownAddMod(out[i], v, p)
	}
	return brownUniTrim(out)
}

func brownUniMul(a, b []uint64, p uint64) []uint64 {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]uint64, len(a)+len(b)-1)
	for i, x := range a {
		if x == 0 {
			continue
		}
		for j, y := range b {
			out[i+j] = brownAddMod(out[i+j], brownMulMod(x, y, p), p)
		}
	}
	return brownUniTrim(out)
}

// brownUniDivMod returns q, r with a = q*b + r, deg r < deg b (b != 0).
func brownUniDivMod(a, b []uint64, p uint64) (q, r []uint64) {
	if len(b) == 0 {
		panic("brownUniDivMod: division by zero")
	}
	r = append([]uint64(nil), a...)
	r = brownUniTrim(r)
	db := brownUniDeg(b)
	if len(r) == 0 || brownUniDeg(r) < db {
		return nil, r
	}
	inv := brownInvMod(b[db], p)
	q = make([]uint64, brownUniDeg(r)-db+1)
	for len(r) > 0 && brownUniDeg(r) >= db {
		dr := brownUniDeg(r)
		c := brownMulMod(r[dr], inv, p)
		shift := dr - db
		q[shift] = c
		for i := 0; i <= db; i++ {
			r[shift+i] = brownSubMod(r[shift+i], brownMulMod(c, b[i], p), p)
		}
		r = brownUniTrim(r)
	}
	return brownUniTrim(q), r
}

// brownUniExactDiv divides exactly, reporting false on a nonzero remainder.
func brownUniExactDiv(a, b []uint64, p uint64) ([]uint64, bool) {
	q, r := brownUniDivMod(a, b, p)
	return q, len(r) == 0
}

func brownUniMonic(a []uint64, p uint64) []uint64 {
	if len(a) == 0 {
		return nil
	}
	return brownUniScale(a, brownInvMod(a[len(a)-1], p), p)
}

// brownUniGCD is Algorithm U: the monic gcd over Z_p[x] (gcd(0, 0) = 0).
func brownUniGCD(a, b []uint64, p uint64) []uint64 {
	a = brownUniTrim(append([]uint64(nil), a...))
	b = brownUniTrim(append([]uint64(nil), b...))
	for len(b) > 0 {
		_, r := brownUniDivMod(a, b, p)
		a, b = b, r
	}
	return brownUniMonic(a, p)
}

// ---------------------------------------------------------------------------------------
// Sparse multivariate helpers over Z_p.
// ---------------------------------------------------------------------------------------

// brownPLexMax returns the lexicographically greatest monomial of f on indices [0, nv).
func brownPLexMax(f brownPPoly, nv int) (brownMono, bool) {
	var best brownMono
	found := false
	for m := range f {
		t := brownMonoTruncate(m, nv)
		if !found || brownMonoCmp(t, best, nv) > 0 {
			best, found = t, true
		}
	}
	return best, found
}

// brownPGroup views f in Z_p[x_s][x_1..x_{s-1}] (s = nv-1): monomials on [0, s) mapped to
// dense coefficient polynomials in x_s.
func brownPGroup(f brownPPoly, nv int) map[brownMono][]uint64 {
	s := nv - 1
	out := make(map[brownMono][]uint64)
	for m, c := range f {
		if c == 0 {
			continue
		}
		k := int(m[s])
		key := brownMonoTruncate(m, s)
		u := out[key]
		if len(u) <= k {
			nu := make([]uint64, k+1)
			copy(nu, u)
			u = nu
		}
		u[k] = c
		out[key] = u
	}
	for k, u := range out {
		if u = brownUniTrim(u); len(u) == 0 {
			delete(out, k)
		} else {
			out[k] = u
		}
	}
	return out
}

// brownPUngroup is the inverse of brownPGroup.
func brownPUngroup(g map[brownMono][]uint64, nv int) brownPPoly {
	s := nv - 1
	out := make(brownPPoly)
	for key, u := range g {
		for k, c := range u {
			if c == 0 {
				continue
			}
			m := key
			m[s] = uint16(k)
			out[m] = c
		}
	}
	return out
}

// brownPGroupEval evaluates the grouped form at x_s = b, returning a polynomial on [0, s).
func brownPGroupEval(g map[brownMono][]uint64, b, p uint64) brownPPoly {
	out := make(brownPPoly, len(g))
	for key, u := range g {
		if v := brownUniEval(u, b, p); v != 0 {
			out[key] = v
		}
	}
	return out
}

func brownPScale(f brownPPoly, c, p uint64) brownPPoly {
	out := make(brownPPoly, len(f))
	if c == 0 {
		return out
	}
	for m, v := range f {
		if w := brownMulMod(v, c, p); w != 0 {
			out[m] = w
		}
	}
	return out
}

func brownPMul(a, b brownPPoly, nv int, p uint64) brownPPoly {
	out := make(brownPPoly)
	for ma, ca := range a {
		for mb, cb := range b {
			var m brownMono
			for i := 0; i < nv; i++ {
				m[i] = ma[i] + mb[i]
			}
			out[m] = brownAddMod(out[m], brownMulMod(ca, cb, p), p)
		}
	}
	for m, c := range out {
		if c == 0 {
			delete(out, m)
		}
	}
	return out
}

func brownPEqual(a, b brownPPoly) bool {
	na, nb := 0, 0
	for _, c := range a {
		if c != 0 {
			na++
		}
	}
	for m, c := range b {
		if c != 0 {
			nb++
			if a[m] != c {
				return false
			}
		}
	}
	return na == nb
}

// brownPDegIn returns the degree of f in variable index s.
func brownPDegIn(f brownPPoly, s int) int {
	d := -1
	for m, c := range f {
		if c != 0 && int(m[s]) > d {
			d = int(m[s])
		}
	}
	return d
}

// brownGroupContent is the monic gcd of all coefficient polynomials (the content in Z_p[x_s]).
func brownGroupContent(g map[brownMono][]uint64, p uint64) []uint64 {
	var c []uint64
	for _, u := range g {
		c = brownUniGCD(c, u, p)
		if brownUniDeg(c) == 0 {
			return c
		}
	}
	return c
}

func brownGroupDiv(g map[brownMono][]uint64, d []uint64, p uint64) (map[brownMono][]uint64, bool) {
	out := make(map[brownMono][]uint64, len(g))
	for k, u := range g {
		q, ok := brownUniExactDiv(u, d, p)
		if !ok {
			return nil, false
		}
		out[k] = q
	}
	return out, true
}

func brownGroupMulUni(g map[brownMono][]uint64, d []uint64, p uint64) map[brownMono][]uint64 {
	out := make(map[brownMono][]uint64, len(g))
	for k, u := range g {
		if v := brownUniMul(u, d, p); len(v) > 0 {
			out[k] = v
		}
	}
	return out
}

func brownGroupDegS(g map[brownMono][]uint64) int {
	d := -1
	for _, u := range g {
		if brownUniDeg(u) > d {
			d = brownUniDeg(u)
		}
	}
	return d
}

// brownGroupNewton performs one Newton interpolation step: given X* with X* = X_i mod q_i for
// the previous points, and the new image Xb at x_s = b, returns X* + q*(Xb - X*(b))/q(b).
func brownGroupNewton(cur map[brownMono][]uint64, q []uint64, img brownPPoly, b, p uint64) map[brownMono][]uint64 {
	qb := brownUniEval(q, b, p)
	inv := brownInvMod(qb, p)
	out := make(map[brownMono][]uint64, len(cur)+len(img))
	for k, u := range cur {
		out[k] = u
	}
	keys := make(map[brownMono]bool, len(cur)+len(img))
	for k := range cur {
		keys[k] = true
	}
	for k := range img {
		keys[k] = true
	}
	for k := range keys {
		curVal := brownUniEval(cur[k], b, p)
		delta := brownMulMod(brownSubMod(img[k], curVal, p), inv, p)
		if delta == 0 {
			continue
		}
		out[k] = brownUniAdd(out[k], brownUniScale(q, delta, p), p)
		if len(out[k]) == 0 {
			delete(out, k)
		}
	}
	return out
}

func brownGroupFromConst(img brownPPoly) map[brownMono][]uint64 {
	out := make(map[brownMono][]uint64, len(img))
	for k, c := range img {
		if c != 0 {
			out[k] = []uint64{c}
		}
	}
	return out
}

// brownPCtx carries the prime and the shared evaluation budget of one Algorithm M run.
type brownPCtx struct {
	p     uint64
	evals int
	// limit is this run's evaluation budget; 0 means brownMaxEvaluationsLimit.
	limit int
}

func (c *brownPCtx) evaluationLimit() int {
	if c.limit > 0 {
		return c.limit
	}
	return brownMaxEvaluationsLimit
}

// brownPMakeMonic scales g to lexicographic leading coefficient 1 on [0, nv) and applies the
// inverse scale to the cofactors, keeping g*h1 and g*h2 unchanged.
func brownPMakeMonic(g, h1, h2 brownPPoly, nv int, p uint64) (brownPPoly, brownPPoly, brownPPoly) {
	lm, ok := brownPLexMax(g, nv)
	if !ok {
		return g, h1, h2
	}
	lc := g[lm]
	if lc == 1 {
		return g, h1, h2
	}
	inv := brownInvMod(lc, p)
	return brownPScale(g, inv, p), brownPScale(h1, lc, p), brownPScale(h2, lc, p)
}

// gcd is Algorithm P over Z_p[x_1..x_nv]: returns the monic gcd G' and the cofactors
// H1' = F1'/G', H2' = F2'/G'. ok=false only on the evaluation budget or an exhausted Z_p.
func (c *brownPCtx) gcd(f1p, f2p brownPPoly, nv int) (G, H1, H2 brownPPoly, ok bool) {
	p := c.p
	if nv == 1 {
		// Step (1): the univariate case is Algorithm U.
		c.evals++
		if c.evals > c.evaluationLimit() {
			return nil, nil, nil, false
		}
		a := brownPGroup(f1p, 1)[brownMono{}]
		b := brownPGroup(f2p, 1)[brownMono{}]
		g := brownUniGCD(a, b, p)
		h1, ok1 := brownUniExactDiv(a, g, p)
		h2, ok2 := brownUniExactDiv(b, g, p)
		if !ok1 || !ok2 {
			return nil, nil, nil, false
		}
		wrap := func(u []uint64) brownPPoly {
			return brownPUngroup(map[brownMono][]uint64{{}: u}, 1)
		}
		return wrap(g), wrap(h1), wrap(h2), true
	}
	s := nv - 1
	R1 := brownPGroup(f1p, nv)
	R2 := brownPGroup(f2p, nv)
	// Step (1): contents in Z_p[x_s].
	c1 := brownGroupContent(R1, p)
	c2 := brownGroupContent(R2, p)
	cc := brownUniGCD(c1, c2, p)
	// Step (2): primitive parts.
	F1, okA := brownGroupDiv(R1, c1, p)
	F2, okB := brownGroupDiv(R2, c2, p)
	if !okA || !okB {
		return nil, nil, nil, false
	}
	// Step (3): leading coefficients over Z_p[x_s] and their gcd.
	F1flat := brownPUngroup(F1, nv)
	F2flat := brownPUngroup(F2, nv)
	d1, _ := brownPLexMax(F1flat, s)
	d2, _ := brownPLexMax(F2flat, s)
	f1 := F1[d1]
	f2 := F2[d2]
	gbar := brownUniGCD(f1, f2, p)
	// Step (4).
	e := d1
	if brownMonoCmp(d2, d1, s) < 0 {
		e = d2
	}
	n := 0
	// Step (5).
	nu1 := brownUniDeg(gbar) + brownGroupDegS(F1)
	nu2 := brownUniDeg(gbar) + brownGroupDegS(F2)
	nubar := nu1
	if nu2 > nubar {
		nubar = nu2
	}
	var q []uint64
	var Gs, H1s, H2s map[brownMono][]uint64
	var Gg, H1g, H2g map[brownMono][]uint64
	trivial := false
	for b := uint64(0); ; b++ {
		if b >= p {
			return nil, nil, nil, false // Step (6): Z_p exhausted
		}
		if brownUniEval(f1, b, p) == 0 || brownUniEval(f2, b, p) == 0 {
			continue
		}
		// Step (7).
		gb := brownUniEval(gbar, b, p)
		Fb1 := brownPScale(brownPGroupEval(F1, b, p), gb, p)
		Fb2 := brownPScale(brownPGroupEval(F2, b, p), gb, p)
		// Step (8): Gb = gb * gcd(Fb1, Fb2), Hbi = Fbi / Gb.
		G0, K1, K2, rok := c.gcd(Fb1, Fb2, s)
		if !rok {
			return nil, nil, nil, false
		}
		ginv := brownInvMod(gb, p)
		Gb := brownPScale(G0, gb, p)
		Hb1 := brownPScale(K1, ginv, p)
		Hb2 := brownPScale(K2, ginv, p)
		// Step (9).
		dG, _ := brownPLexMax(Gb, s)
		if brownMonoIsZero(dG, s) {
			trivial = true
			break
		}
		switch cmp := brownMonoCmp(dG, e, s); {
		case cmp > 0:
			continue // unlucky b-value
		case cmp < 0:
			n = 0
			e = dG
		}
		// Steps (10)-(11).
		n++
		if n == 1 {
			q = []uint64{brownSubMod(0, b, p), 1}
			Gs = brownGroupFromConst(Gb)
			H1s = brownGroupFromConst(Hb1)
			H2s = brownGroupFromConst(Hb2)
		} else {
			Gs = brownGroupNewton(Gs, q, Gb, b, p)
			H1s = brownGroupNewton(H1s, q, Hb1, b, p)
			H2s = brownGroupNewton(H2s, q, Hb2, b, p)
			q = brownUniMul(q, []uint64{brownSubMod(0, b, p), 1}, p)
		}
		// Step (12).
		if n <= nubar {
			continue
		}
		// Step (13): the degree check that makes G*H1* = F1bar and G*H2* = F2bar exact.
		if brownGroupDegS(Gs)+brownGroupDegS(H1s) != nu1 || brownGroupDegS(Gs)+brownGroupDegS(H2s) != nu2 {
			n = 0
			continue
		}
		// Step (14): G = pp(G*), g = lc(G), Hi = Hi*/g.
		cont := brownGroupContent(Gs, p)
		Gp, okG := brownGroupDiv(Gs, cont, p)
		if !okG {
			return nil, nil, nil, false
		}
		lm, _ := brownPLexMax(brownPUngroup(Gp, nv), s)
		g := Gp[lm]
		h1, ok1 := brownGroupDiv(H1s, g, p)
		h2, ok2 := brownGroupDiv(H2s, g, p)
		if !ok1 || !ok2 {
			return nil, nil, nil, false
		}
		Gg, H1g, H2g = Gp, h1, h2
		break
	}
	if trivial {
		Gg = map[brownMono][]uint64{{}: {1}}
		H1g, H2g = F1, F2
	}
	// Step (15): G' = c*G, H1' = (c1/c)*H1, H2' = (c2/c)*H2.
	c1c, okc1 := brownUniExactDiv(c1, cc, p)
	c2c, okc2 := brownUniExactDiv(c2, cc, p)
	if !okc1 || !okc2 {
		return nil, nil, nil, false
	}
	Gout := brownPUngroup(brownGroupMulUni(Gg, cc, p), nv)
	H1out := brownPUngroup(brownGroupMulUni(H1g, c1c, p), nv)
	H2out := brownPUngroup(brownGroupMulUni(H2g, c2c, p), nv)
	Gout, H1out, H2out = brownPMakeMonic(Gout, H1out, H2out, nv, p)
	return Gout, H1out, H2out, true
}

// ---------------------------------------------------------------------------------------
// Algorithm M over Z.
// ---------------------------------------------------------------------------------------

func brownZContent(f brownZPoly) *big.Int {
	g := new(big.Int)
	for _, c := range f {
		g.GCD(nil, nil, g, new(big.Int).Abs(c))
		if g.Cmp(big.NewInt(1)) == 0 {
			break
		}
	}
	return g
}

func brownZDivScalar(f brownZPoly, d *big.Int) brownZPoly {
	out := make(brownZPoly, len(f))
	for m, c := range f {
		out[m] = new(big.Int).Quo(c, d)
	}
	return out
}

func brownZMulScalar(f brownZPoly, d *big.Int) brownZPoly {
	out := make(brownZPoly, len(f))
	for m, c := range f {
		if c.Sign() != 0 {
			out[m] = new(big.Int).Mul(c, d)
		}
	}
	return out
}

func brownZLexMax(f brownZPoly, nv int) (brownMono, bool) {
	var best brownMono
	found := false
	for m, c := range f {
		if c.Sign() == 0 {
			continue
		}
		if !found || brownMonoCmp(m, best, nv) > 0 {
			best, found = m, true
		}
	}
	return best, found
}

func brownZModP(f brownZPoly, p uint64) brownPPoly {
	out := make(brownPPoly, len(f))
	pb := new(big.Int).SetUint64(p)
	r := new(big.Int)
	for m, c := range f {
		r.Mod(c, pb)
		if v := r.Uint64(); v != 0 {
			out[m] = v
		}
	}
	return out
}

func brownZMul(a, b brownZPoly, nv int) brownZPoly {
	out := make(brownZPoly)
	t := new(big.Int)
	for ma, ca := range a {
		for mb, cb := range b {
			var m brownMono
			for i := 0; i < nv; i++ {
				m[i] = ma[i] + mb[i]
			}
			t.Mul(ca, cb)
			if cur, ok := out[m]; ok {
				cur.Add(cur, t)
			} else {
				out[m] = new(big.Int).Set(t)
			}
		}
	}
	for m, c := range out {
		if c.Sign() == 0 {
			delete(out, m)
		}
	}
	return out
}

func brownZEqual(a, b brownZPoly) bool {
	na, nb := 0, 0
	for _, c := range a {
		if c.Sign() != 0 {
			na++
		}
	}
	for m, c := range b {
		if c.Sign() == 0 {
			continue
		}
		nb++
		x, ok := a[m]
		if !ok || x.Cmp(c) != 0 {
			return false
		}
	}
	return na == nb
}

// brownCRTStep combines X* (mod q, balanced) with the image Xp (mod p) into X* mod q*p.
func brownCRTStep(cur brownZPoly, q *big.Int, img brownPPoly, p uint64) brownZPoly {
	pb := new(big.Int).SetUint64(p)
	qp := new(big.Int).Mul(q, pb)
	half := new(big.Int).Rsh(qp, 1)
	// u = q^{-1} mod p
	qmodp := new(big.Int).Mod(q, pb).Uint64()
	u := brownInvMod(qmodp, p)
	keys := make(map[brownMono]bool, len(cur)+len(img))
	for m := range cur {
		keys[m] = true
	}
	for m := range img {
		keys[m] = true
	}
	out := make(brownZPoly, len(keys))
	for m := range keys {
		a := cur[m]
		if a == nil {
			a = new(big.Int)
		}
		amod := new(big.Int).Mod(a, pb).Uint64()
		t := brownMulMod(brownSubMod(img[m], amod, p), u, p)
		// x = a + q*t, then balance into (-qp/2, qp/2].
		x := new(big.Int).Mul(q, new(big.Int).SetUint64(t))
		x.Add(x, a)
		x.Mod(x, qp)
		if x.Cmp(half) > 0 {
			x.Sub(x, qp)
		}
		if x.Sign() != 0 {
			out[m] = x
		}
	}
	return out
}

func brownBalanced(img brownPPoly, p uint64) brownZPoly {
	out := make(brownZPoly, len(img))
	for m, v := range img {
		if v == 0 {
			continue
		}
		x := new(big.Int).SetUint64(v)
		if v > p/2 {
			x.Sub(x, new(big.Int).SetUint64(p))
		}
		out[m] = x
	}
	return out
}

// brownPrimeSource yields odd primes below 2^31, descending (big.Int.ProbablyPrime is exact
// below 2^64).
type brownPrimeSource struct{ next uint64 }

func (s *brownPrimeSource) nextPrime() uint64 {
	if s.next == 0 {
		s.next = 1<<31 - 1
	}
	for s.next > 3 {
		c := s.next
		s.next -= 2
		if big.NewInt(int64(c)).ProbablyPrime(0) {
			return c
		}
	}
	return 0
}

// brownGCDZ is Algorithm M over Z[x_1..x_nv]: returns G' = gcd(F1', F2') (positive leading
// coefficient) and the cofactors H1' = F1'/G', H2' = F2'/G'. ok=false only on a guardrail.
// limits optionally overrides the evaluation budget (brownMaxEvaluationsLimit) for this run.
func brownGCDZ(f1p, f2p brownZPoly, nv int, limits ...int) (G, H1, H2 brownZPoly, ok bool) {
	if len(f1p) == 0 || len(f2p) == 0 {
		return nil, nil, nil, false
	}
	// Steps (1)-(2).
	c1 := brownZContent(f1p)
	c2 := brownZContent(f2p)
	cc := new(big.Int).GCD(nil, nil, c1, c2)
	F1 := brownZDivScalar(f1p, c1)
	F2 := brownZDivScalar(f2p, c2)
	// Step (3).
	d1, _ := brownZLexMax(F1, nv)
	d2, _ := brownZLexMax(F2, nv)
	f1 := F1[d1]
	f2 := F2[d2]
	gbar := new(big.Int).GCD(nil, nil, new(big.Int).Abs(f1), new(big.Int).Abs(f2))
	F1bar := brownZMulScalar(F1, gbar)
	F2bar := brownZMulScalar(F2, gbar)
	// Step (4).
	e := d1
	if brownMonoCmp(d2, d1, nv) < 0 {
		e = d2
	}
	n := 0
	// Step (5): mubar = 2*gbar*max|coefficient of F1, F2|.
	maxc := new(big.Int)
	for _, f := range []brownZPoly{F1, F2} {
		for _, c := range f {
			if a := new(big.Int).Abs(c); a.Cmp(maxc) > 0 {
				maxc = a
			}
		}
	}
	mubar := new(big.Int).Mul(maxc, gbar)
	mubar.Lsh(mubar, 1)

	var q *big.Int
	var Gs, H1s, H2s brownZPoly
	ctx := &brownPCtx{}
	if len(limits) > 0 && limits[0] > 0 {
		ctx.limit = limits[0]
	}
	if brownDebugLog != "" {
		start := time.Now()
		defer func() {
			if f, err := os.OpenFile(brownDebugLog, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644); err == nil {
				fmt.Fprintf(f, "nv=%d terms=%d/%d evals=%d ok=%v dur=%v\n", nv, len(f1p), len(f2p), ctx.evals, ok, time.Since(start))
				f.Close()
			}
		}()
	}
	primes := &brownPrimeSource{}
	var Gfin, H1fin, H2fin brownZPoly
	trivial := false
	for used := 0; ; used++ {
		if used >= brownMaxPrimes {
			return nil, nil, nil, false
		}
		// Step (6).
		p := primes.nextPrime()
		if p == 0 {
			return nil, nil, nil, false
		}
		pb := new(big.Int).SetUint64(p)
		if new(big.Int).Mod(f1, pb).Sign() == 0 || new(big.Int).Mod(f2, pb).Sign() == 0 {
			continue
		}
		ctx.p = p
		// Step (7).
		gp := new(big.Int).Mod(gbar, pb).Uint64()
		Fb1 := brownZModP(F1bar, p)
		Fb2 := brownZModP(F2bar, p)
		// Step (8).
		G0, K1, K2, rok := ctx.gcd(Fb1, Fb2, nv)
		if !rok {
			return nil, nil, nil, false
		}
		ginv := brownInvMod(gp, p)
		Gb := brownPScale(G0, gp, p)
		Hb1 := brownPScale(K1, ginv, p)
		Hb2 := brownPScale(K2, ginv, p)
		// Step (9).
		dG, _ := brownPLexMax(Gb, nv)
		if brownMonoIsZero(dG, nv) {
			trivial = true
			break
		}
		switch cmp := brownMonoCmp(dG, e, nv); {
		case cmp > 0:
			continue // unlucky prime
		case cmp < 0:
			n = 0
			e = dG
		}
		// Steps (10)-(11).
		n++
		if n == 1 {
			q = new(big.Int).Set(pb)
			Gs = brownBalanced(Gb, p)
			H1s = brownBalanced(Hb1, p)
			H2s = brownBalanced(Hb2, p)
		} else {
			Gs = brownCRTStep(Gs, q, Gb, p)
			H1s = brownCRTStep(H1s, q, Hb1, p)
			H2s = brownCRTStep(H2s, q, Hb2, p)
			q.Mul(q, pb)
		}
		// Step (12).
		if q.Cmp(mubar) < 0 {
			continue
		}
		// Step (13): the exact identities over Z. If they fail, q is still below the bound
		// mu* of the products and more primes are needed.
		if !brownZEqual(brownZMul(Gs, H1s, nv), F1bar) || !brownZEqual(brownZMul(Gs, H2s, nv), F2bar) {
			continue
		}
		// Step (14): G = pp(G*), g = lc(G), Hi = Hi*/g.
		cont := brownZContent(Gs)
		Gp := brownZDivScalar(Gs, cont)
		lm, _ := brownZLexMax(Gp, nv)
		if Gp[lm].Sign() < 0 {
			cont.Neg(cont)
			Gp = brownZDivScalar(Gs, cont)
		}
		g := Gp[lm]
		for _, h := range []brownZPoly{H1s, H2s} {
			for _, c := range h {
				if new(big.Int).Rem(c, g).Sign() != 0 {
					return nil, nil, nil, false
				}
			}
		}
		Gfin, H1fin, H2fin = Gp, brownZDivScalar(H1s, g), brownZDivScalar(H2s, g)
		break
	}
	if trivial {
		Gfin = brownZPoly{brownMono{}: big.NewInt(1)}
		H1fin, H2fin = F1, F2
	}
	// Step (15).
	return brownZMulScalar(Gfin, cc),
		brownZMulScalar(H1fin, new(big.Int).Quo(c1, cc)),
		brownZMulScalar(H2fin, new(big.Int).Quo(c2, cc)), true
}

// ---------------------------------------------------------------------------------------
// Bridge to K[x], K = Q(params).
// ---------------------------------------------------------------------------------------

// brownVarTable fixes the variable order: index 0 is the main variable, then the coefficient
// symbols sorted by name.
type brownVarTable struct {
	names []string
	index map[string]int
}

func newBrownVarTable(mainVar string, polys ...*PolyOverField) (*brownVarTable, bool) {
	set := map[string]bool{}
	for _, p := range polys {
		visit := func(c *RationalFunc) {
			if c == nil {
				return
			}
			for _, v := range collectPolyVariables(c.Num) {
				set[v] = true
			}
		}
		visit(p.Const)
		for t := p.Head; t != nil; t = t.Next {
			visit(t.Coeff)
		}
	}
	if set[mainVar] {
		return nil, false
	}
	params := make([]string, 0, len(set))
	for v := range set {
		params = append(params, v)
	}
	sort.Strings(params)
	names := append([]string{mainVar}, params...)
	if len(names) > brownMaxVars {
		return nil, false
	}
	idx := make(map[string]int, len(names))
	for i, v := range names {
		idx[v] = i
	}
	return &brownVarTable{names: names, index: idx}, true
}

// brownFromPolyOverField maps p (with POLYNOMIAL coefficients in the table's symbols) to
// Z[x, params], scaled by a positive rational so the coefficients become coprime integers.
func brownFromPolyOverField(p *PolyOverField, vt *brownVarTable) (brownZPoly, bool) {
	rat := make(map[brownMono]*big.Rat)
	addCoeff := func(exp int, c *RationalFunc) bool {
		if c == nil || c.IsZero() {
			return true
		}
		if c.Den == nil || !polyMVIsConstant(c.Den) {
			return false
		}
		den := brownPolyMVConstValue(c.Den)
		if den == nil || den.Sign() == 0 {
			return false
		}
		dense := polyMVToDenseDirect(c.Num)
		for key, coeff := range dense {
			exps := decodeMonomial(key)
			var m brownMono
			if exp < 0 || exp >= 1<<16 {
				return false
			}
			m[0] = uint16(exp)
			for name, e := range exps {
				i, ok := vt.index[name]
				if !ok || i == 0 || e < 0 || e >= 1<<16 {
					return false
				}
				m[i] = uint16(e)
			}
			v := new(big.Rat).Quo(coeff, den)
			if cur, ok := rat[m]; ok {
				cur.Add(cur, v)
			} else {
				rat[m] = v
			}
		}
		return true
	}
	if !addCoeff(0, p.Const) {
		return nil, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !addCoeff(t.Exp, t.Coeff) {
			return nil, false
		}
	}
	lcm := big.NewInt(1)
	for _, v := range rat {
		d := v.Denom()
		g := new(big.Int).GCD(nil, nil, lcm, d)
		lcm.Mul(lcm, new(big.Int).Quo(d, g))
	}
	out := make(brownZPoly, len(rat))
	for m, v := range rat {
		if v.Sign() == 0 {
			continue
		}
		x := new(big.Int).Mul(v.Num(), new(big.Int).Quo(lcm, v.Denom()))
		out[m] = x
	}
	return out, len(out) > 0
}

// brownToPolyOverField maps f in Z[x, params] back to a PolyOverField in the main variable.
func brownToPolyOverField(f brownZPoly, vt *brownVarTable) *PolyOverField {
	byExp := make(map[int]densePoly)
	for m, c := range f {
		if c.Sign() == 0 {
			continue
		}
		exps := make(map[string]int)
		for i := 1; i < len(vt.names); i++ {
			if m[i] != 0 {
				exps[vt.names[i]] = int(m[i])
			}
		}
		d := byExp[int(m[0])]
		if d == nil {
			d = make(densePoly)
			byExp[int(m[0])] = d
		}
		densePolyAddCoefficient(d, encodeMonomial(exps), new(big.Rat).SetInt(c))
	}
	out := NewPolyOverFieldZero()
	for exp, d := range byExp {
		coeff := NewRationalFunc(densePolyToPolyMV(d), polyOne)
		if exp == 0 {
			out = out.Add(NewPolyOverFieldConst(coeff))
		} else {
			out = out.Add(NewPolyOverFieldMonomial(vt.names[0], coeff, exp))
		}
	}
	return normalizePolyOverFieldInput(out)
}

// brownGCDPolyOverField computes gcd(a, b) in K[x] (K = Q(coefficient symbols)) by Algorithm M,
// with cofactors: a = g*ha, b = g*hb exactly in K[x]. It requires polynomial coefficients
// (denominators in Q), which is what polyGCDSubresultantFirst passes after clearing
// x-free denominators. ok=false means "not decided here"; the caller keeps its previous path.
//
// limits optionally overrides the evaluation budget (brownMaxEvaluationsLimit) for this call,
// both for the dense lower-bound decline and for the run.
func brownGCDPolyOverField(a, b *PolyOverField, limits ...int) (g, ha, hb *PolyOverField, ok bool) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a.IsZero() || b.IsZero() || a.Degree() <= 0 || b.Degree() <= 0 {
		return nil, nil, nil, false
	}
	mainVar := a.Var
	if b.Var != mainVar || mainVar == "" {
		return nil, nil, nil, false
	}
	vt, vok := newBrownVarTable(mainVar, a, b)
	if !vok {
		return nil, nil, nil, false
	}
	za, okA := brownFromPolyOverField(a, vt)
	zb, okB := brownFromPolyOverField(b, vt)
	if !okA || !okB {
		return nil, nil, nil, false
	}
	nv := len(vt.names)
	// Dense Algorithm P needs at least prod_i (d_i + 1) images, d_i the degree in parameter i
	// (Brown Sec 4.5 Step 12, nu >= the degree of the interpolated polynomials), so an input
	// whose product already exceeds the evaluation budget is declined before any work. The bound
	// assumes a nontrivial gcd: a coprime pair would stop at its first lucky image, but those are
	// answered first by the specialization certificate in polyGCDSubresultantFirstCore, and reach
	// here only if all of its points are unlucky, in which case this merely declines.
	limit := brownMaxEvaluationsLimit
	if len(limits) > 0 && limits[0] > 0 {
		limit = limits[0]
	}
	if brownEvaluationLowerBoundExceeds(za, zb, nv, limit) {
		return nil, nil, nil, false
	}
	// The overrun is a function of the inputs AND of the effective budget, so the budget is part
	// of the key: a decline remembered at a small limit must not be replayed to a call that is
	// allowed more evaluations (Ferratica-98vn1).
	key := fmt.Sprintf("%d|", limit) + a.String() + "|" + b.String()
	if _, over := brownOverruns.Load(key); over {
		return nil, nil, nil, false
	}
	G, H1, H2, gok := brownGCDZ(za, zb, nv, limits...)
	if !gok {
		if brownOverrunCount.Add(1) <= maxRememberedBrownOverruns {
			brownOverruns.Store(key, struct{}{})
		}
		return nil, nil, nil, false
	}
	gPoly := brownToPolyOverField(G, vt)
	h1 := brownToPolyOverField(H1, vt)
	h2 := brownToPolyOverField(H2, vt)
	if gPoly.IsZero() || h1.IsZero() || h2.IsZero() {
		return nil, nil, nil, false
	}
	// The integer scalings in brownFromPolyOverField are units of K, so za = g*h1 and
	// zb = g*h2 give a = g*(h1*sa), b = g*(h2*sb) with sa = a/za, sb = b/zb in Q. Recover the
	// scalars from one coefficient each rather than re-deriving them.
	sa, okSa := brownUnitRatio(a, gPoly.Mul(h1))
	sb, okSb := brownUnitRatio(b, gPoly.Mul(h2))
	if !okSa || !okSb {
		return nil, nil, nil, false
	}
	h1 = scalePolyOverField(h1, sa)
	h2 = scalePolyOverField(h2, sb)
	// Independent certificate of maximality: the cofactors are coprime over K[x]
	// (MCA Lemma 6.25 + Cor 6.20). A proper common divisor would leave them a common factor.
	if gPoly.Degree() > 0 && h1.Degree() > 0 && h2.Degree() > 0 && !brownCofactorsCoprime(h1, h2) {
		return nil, nil, nil, false
	}
	return gPoly, h1, h2, true
}

// brownUnitRatio returns s in Q with target = s*prod exactly, or ok=false.
func brownUnitRatio(target, prod *PolyOverField) (*RationalFunc, bool) {
	target = normalizePolyOverFieldInput(target)
	prod = normalizePolyOverFieldInput(prod)
	if target.Degree() != prod.Degree() || prod.IsZero() {
		return nil, false
	}
	lt := target.LeadingCoeff()
	lp := prod.LeadingCoeff()
	if lt == nil || lp == nil || lp.IsZero() {
		return nil, false
	}
	s := lt.Div(lp).Simplify()
	if s == nil || !s.IsConstant() {
		return nil, false
	}
	if d := target.Sub(scalePolyOverField(prod, s)); !normalizePolyOverFieldInput(d).IsZero() {
		return nil, false
	}
	return s, true
}

// brownPolyMVConstValue returns the rational value of a constant PolyMV.
func brownPolyMVConstValue(p *PolyMV) *big.Rat {
	if p == nil || p.IsZero() {
		return new(big.Rat)
	}
	if p.Var == "" && p.Const != nil {
		return p.Const
	}
	dense := polyMVToDenseDirect(p)
	if len(dense) != 1 {
		return nil
	}
	v, ok := dense[""]
	if !ok {
		return nil
	}
	return v
}

// brownCofactorsCoprime certifies gcd(h1, h2) = 1 in K[x]: by a specialization (MCA Lemma
// 6.25) when the coefficients involve symbols, and by the exact Euclidean gcd over Q when they
// do not (polyCoprimeCertifiedBySpecialization leaves that case to its caller).
func brownCofactorsCoprime(h1, h2 *PolyOverField) bool {
	if polyOverFieldHasParametricCoefficients(h1) || polyOverFieldHasParametricCoefficients(h2) {
		return polyCoprimeCertifiedBySpecialization(h1, h2)
	}
	g, err := polyGCDEuclidean(h1, h2)
	return err == nil && g != nil && !g.IsZero() && g.Degree() == 0
}

// brownGCDPolyMV computes gcd(a, b) in Q[v_1..v_m] (all symbols of a and b treated as
// indeterminates) by Algorithm M, returning the primitive integer gcd as a PolyMV together with
// the exact cofactors a/g and b/g. ok=false on a guardrail (too many variables, evaluation or
// prime budget) or on non-polynomial input.
//
// Variable order: Algorithm P peels variables from the LAST index, and the univariate base case
// runs in index 0, so the variable of largest degree goes first (fewest evaluations above it).
//
// limits optionally overrides the evaluation budget (brownMaxEvaluationsLimit) for this call.
func brownGCDPolyMV(a, b *PolyMV, limits ...int) (g, qa, qb *PolyMV, ok bool) {
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return nil, nil, nil, false
	}
	da := polyMVToDenseDirect(a)
	db := polyMVToDenseDirect(b)
	maxDeg := map[string]int{}
	note := func(d densePoly) {
		for key := range d {
			for v, e := range decodeMonomial(key) {
				if e > maxDeg[v] {
					maxDeg[v] = e
				}
			}
		}
	}
	note(da)
	note(db)
	names := make([]string, 0, len(maxDeg))
	for v := range maxDeg {
		names = append(names, v)
	}
	if len(names) == 0 || len(names) > brownMaxVars {
		return nil, nil, nil, false
	}
	sort.Slice(names, func(i, j int) bool {
		if maxDeg[names[i]] != maxDeg[names[j]] {
			return maxDeg[names[i]] > maxDeg[names[j]]
		}
		return names[i] < names[j]
	})
	idx := make(map[string]int, len(names))
	for i, v := range names {
		idx[v] = i
	}
	toZ := func(d densePoly) (brownZPoly, *big.Int, bool) {
		lcm := big.NewInt(1)
		for _, c := range d {
			den := c.Denom()
			gg := new(big.Int).GCD(nil, nil, lcm, den)
			lcm.Mul(lcm, new(big.Int).Quo(den, gg))
		}
		out := make(brownZPoly, len(d))
		for key, c := range d {
			if c.Sign() == 0 {
				continue
			}
			var m brownMono
			for v, e := range decodeMonomial(key) {
				if e < 0 || e >= 1<<16 {
					return nil, nil, false
				}
				m[idx[v]] = uint16(e)
			}
			out[m] = new(big.Int).Mul(c.Num(), new(big.Int).Quo(lcm, c.Denom()))
		}
		return out, lcm, len(out) > 0
	}
	za, la, okA := toZ(da)
	zb, lb, okB := toZ(db)
	if !okA || !okB {
		return nil, nil, nil, false
	}
	limit := brownMaxEvaluationsLimit
	if len(limits) > 0 && limits[0] > 0 {
		limit = limits[0]
	}
	// Dense Algorithm P needs at least prod_i (d_i + 1) images for a NONTRIVIAL gcd (Brown
	// Sec 4.5 Step 12). An input whose product already exceeds the budget would burn the whole
	// budget before declining; but a coprime pair stops at Step (9) of the first image at every
	// level, so such a call is run with a small probe budget instead: it either certifies
	// coprimality (or a tiny gcd) within the probe, or declines cheaply.
	runLimits := limits
	if brownEvaluationLowerBoundExceeds(za, zb, len(names), limit) {
		runLimits = []int{brownCoprimeProbeEvaluations}
	}
	G, H1, H2, gok := brownGCDZ(za, zb, len(names), runLimits...)
	if !gok {
		return nil, nil, nil, false
	}
	back := func(f brownZPoly, scale *big.Int) *PolyMV {
		d := make(densePoly, len(f))
		for m, c := range f {
			if c.Sign() == 0 {
				continue
			}
			exps := make(map[string]int)
			for i, v := range names {
				if m[i] != 0 {
					exps[v] = int(m[i])
				}
			}
			r := new(big.Rat).SetInt(c)
			if scale != nil {
				r.Quo(r, new(big.Rat).SetInt(scale))
			}
			densePolyAddCoefficient(d, encodeMonomial(exps), r)
		}
		return densePolyToPolyMV(d)
	}
	// za = a*la = G*H1, so a = G*(H1/la); likewise b.
	return back(G, nil), back(H1, la), back(H2, lb), true
}

// brownOverruns remembers inputs whose Brown gcd hit a guardrail: the decline is a deterministic
// function of the inputs and the evaluation limit (both in the key), and the cascade re-runs the
// same exact core more than once.
var (
	brownOverruns     sync.Map
	brownOverrunCount atomic.Int64
)

const maxRememberedBrownOverruns = 4096

// brownEvaluationLowerBoundExceeds reports whether prod over the parameters (indices 1..nv-1) of
// (max degree + 1) exceeds limit. A gcd of full degree in each parameter needs that many images.
// The bound uses the inputs' degrees, which a nontrivial gcd can share at most.
func brownEvaluationLowerBoundExceeds(a, b brownZPoly, nv, limit int) bool {
	prod := 1
	for i := 1; i < nv; i++ {
		d := 0
		for _, f := range []brownZPoly{a, b} {
			for m := range f {
				if int(m[i]) > d {
					d = int(m[i])
				}
			}
		}
		prod *= d + 1
		if prod > limit {
			return true
		}
	}
	return false
}
