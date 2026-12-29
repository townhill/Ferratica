// algebraic/k_divisor_sum.go
//
// Divisor-sum (order l = 1) K-residue log-term construction for irreducible residue
// factors whose places lie over NONLINEAR primes of K = Q[z]/(P) (the gap left open by
// kResidueLogTermForFactor's single-K-rational-place scope, noted there as "multi-place
// residues need the divisor-sum ladder (not built yet)").
//
// Setting (RUBI audit family, e.g. ∫dx/((x³−1)(x³+2)^(1/3))): the residue divisor of a
// root z of the sole nonzero orbit P(z) = z³ − 1/81 consists of the K-rational place over
// x−1 AND the degree-2 closed point over x²+x+1, which stays a nonlinear prime over K
// (K = Q(3^(1/3)) is real, so x²+x+1 does not split). The single-place ladder then searches
// principality of a PARTIAL divisor — which is not principal — and honestly fails.
//
// Construction here (Trager Ch. 5 divisor viewpoint, ideal representation): for each
// irreducible q(x) of the pole support, the residue-z branch over q is the linear factor of
// gcd_y(F mod q, A − z·D' mod q) computed over the residue ring L = K[x]/(q) — no
// K-rational x-coordinate is needed. Each branch (q, y ≡ r_q(x)) contributes deg(q)
// K-linear vanishing conditions u(x, r_q(x)) ≡ 0 (mod q) on the same Riemann-Roch
// candidate span the ladder uses; a nullspace vector u realizes div(u) ⊇ D_z with poles
// only at infinity, giving the candidate term Σ_{P(α)=0} α·log u(x,y;α).
//
// SOUNDNESS: identical to the ladder — a term is accepted ONLY after exact trace
// verification (verifyLogPartDerivative) reproduces the reduced remainder h (standalone
// mode), or after the caller verifies the assembled multi-orbit SUM (candidate mode).
// Every failure path is an honest not-found, never a verdict.
package algebraic

import (
	"math/big"
	"sync"

	"ferratica/polynomial"
)

// The two memos below are process-global and outlive every integration, so their keys and their
// values both have to be exact about WHAT they are valid for (Ferratica-of4t; the full
// account is in rescue_memo_rebind.go).
//
// KEY. A key is the PRESENTATION signature (rescuePresentationSignature: MinimalPoly, BaseVar,
// ExtVar and the constant field, i.e. every relation that gives a printed name its meaning), the
// reduced remainder and, for the sole-orbit memo, the residue factor. It is NOT the extension
// pointer: the pipeline re-enters with a freshly built extension that prints identically (the
// point-at-infinity shift rebuilds the moved model on each pass), and a pointer key would miss on
// every such re-entry, which is exactly the cost these memos exist to remove.
//
// VALUE. The terms hold *AlgebraicFunction values bound to the ONE extension object they were
// built on, and AlgebraicFunction.Add/Mul compare extensions by pointer and panic on a mismatch.
// Each entry therefore records that object, and a hit on a different object returns a deep copy
// re-bound to the caller's extension (rebindLogTerm). That is exact: two extension objects with
// equal (MinimalPoly, BaseVar, ExtVar) over the same constant field present the same ring
// K(x)[y]/(F), re-binding is the identity map between them, and the derivation on it is forced
// (Bronstein, Symbolic Integration I, Theorem 3.2.3, printed p.83: a derivation extends uniquely to a
// separable algebraic extension, D y = -kappa_D(F)(y)/(dF/dy)(y)), so the derivative of a re-bound
// term, and the exact verification that accepted it, are unchanged. A term that cannot be re-bound
// is a MISS, never an unbound hit.

// soleOrbitRescueEntry is one memoized outcome of the sole-orbit rescue: term == nil records that
// the rescue was attempted and failed (fall through); otherwise ext is the extension the term's
// functions are bound to.
type soleOrbitRescueEntry struct {
	term *LogTerm
	ext  *AlgebraicExtension
}

// soleOrbitRescueCache memoizes the OUTCOME of the sole-orbit mismatch rescue (verify +
// divisor-sum) keyed by soleOrbitRescueKey (presentation signature, reduced remainder, residue
// factor). The surrounding pipeline re-enters IntegrateLogPart with identical inputs many times
// per integration (model shifts, retries); without the memo each re-entry re-paid the mismatch
// verification and the budgeted rescue, turning a 1s certified-non-elementary e2e case into ~10
// minutes (TestDim2TorsionEmission_IntegrateWithField).
var soleOrbitRescueCache = struct {
	mu sync.Mutex
	m  map[string]soleOrbitRescueEntry
}{m: map[string]soleOrbitRescueEntry{}}

const soleOrbitRescueCacheCap = 128

// multiOrbitRebuildEntry is one memoized outcome of rebuildMultiOrbitLogPart: nil terms records
// "attempted and failed"; otherwise ext is the extension the terms are bound to.
type multiOrbitRebuildEntry struct {
	terms []LogTerm
	ext   *AlgebraicExtension
}

// multiOrbitRebuildCache memoizes rebuildMultiOrbitLogPart outcomes per (presentation signature,
// reduced remainder) (nil slice = attempted and failed), for the same re-entry reason as the
// sole-orbit cache.
var multiOrbitRebuildCache = struct {
	mu sync.Mutex
	m  map[string]multiOrbitRebuildEntry
}{m: map[string]multiOrbitRebuildEntry{}}

// multiOrbitRebuildLookup returns the memoized terms for key, bound to ext. A hit on terms bound
// to a different (same-model) extension object returns a deep copy re-bound to ext; terms that
// cannot be re-bound are a miss.
func multiOrbitRebuildLookup(key string, ext *AlgebraicExtension) ([]LogTerm, bool) {
	multiOrbitRebuildCache.mu.Lock()
	defer multiOrbitRebuildCache.mu.Unlock()
	e, ok := multiOrbitRebuildCache.m[key]
	if !ok {
		return nil, false
	}
	if e.terms == nil || e.ext == ext {
		rescueMemoStats.multiHits.Add(1)
		return e.terms, true
	}
	if !sameAlgebraicExtensionModel(e.ext, ext) {
		rescueMemoStats.multiRebindDeclines.Add(1)
		return nil, false
	}
	rebound, ok := rebindLogTerms(e.terms, ext)
	if !ok {
		rescueMemoStats.multiRebindDeclines.Add(1)
		return nil, false
	}
	multiOrbitRebuildCache.m[key] = multiOrbitRebuildEntry{terms: rebound, ext: ext}
	rescueMemoStats.multiHits.Add(1)
	rescueMemoStats.multiRebinds.Add(1)
	return rebound, true
}

// multiOrbitRebuildStore records the outcome; ext is the extension the terms are bound to.
func multiOrbitRebuildStore(key string, ext *AlgebraicExtension, t []LogTerm) {
	multiOrbitRebuildCache.mu.Lock()
	defer multiOrbitRebuildCache.mu.Unlock()
	if len(multiOrbitRebuildCache.m) >= soleOrbitRescueCacheCap {
		multiOrbitRebuildCache.m = map[string]multiOrbitRebuildEntry{}
	}
	multiOrbitRebuildCache.m[key] = multiOrbitRebuildEntry{terms: t, ext: ext}
}

// soleOrbitRescueLookup returns the memoized outcome for key, bound to ext (see
// multiOrbitRebuildLookup). hit && term == nil is a remembered failure.
func soleOrbitRescueLookup(key string, ext *AlgebraicExtension) (*LogTerm, bool) {
	soleOrbitRescueCache.mu.Lock()
	defer soleOrbitRescueCache.mu.Unlock()
	e, ok := soleOrbitRescueCache.m[key]
	if !ok {
		return nil, false
	}
	if e.term == nil || e.ext == ext {
		rescueMemoStats.soleHits.Add(1)
		return e.term, true
	}
	if !sameAlgebraicExtensionModel(e.ext, ext) {
		rescueMemoStats.soleRebindDeclines.Add(1)
		return nil, false
	}
	rebound, ok := rebindLogTerm(*e.term, ext)
	if !ok {
		rescueMemoStats.soleRebindDeclines.Add(1)
		return nil, false
	}
	soleOrbitRescueCache.m[key] = soleOrbitRescueEntry{term: &rebound, ext: ext}
	rescueMemoStats.soleHits.Add(1)
	rescueMemoStats.soleRebinds.Add(1)
	return &rebound, true
}

// soleOrbitRescueStore records the outcome; ext is the extension the term is bound to.
func soleOrbitRescueStore(key string, ext *AlgebraicExtension, t *LogTerm) {
	soleOrbitRescueCache.mu.Lock()
	defer soleOrbitRescueCache.mu.Unlock()
	if len(soleOrbitRescueCache.m) >= soleOrbitRescueCacheCap {
		soleOrbitRescueCache.m = map[string]soleOrbitRescueEntry{}
	}
	soleOrbitRescueCache.m[key] = soleOrbitRescueEntry{term: t, ext: ext}
}

// kxPoly is a dense univariate polynomial in the curve base variable with coefficients in
// K = Q[z]/(P) (entries are z-only rational functions kept reduced via kArith.red).
// Index i holds the coefficient of x^i; the slice carries no trailing nonzero invariant —
// use kxDeg for the degree.
type kxPoly []*polynomial.RationalFunc

func (k *kArith) kxDeg(a kxPoly) int {
	for i := len(a) - 1; i >= 0; i-- {
		if a[i] != nil && !k.isZero(a[i]) {
			return i
		}
	}
	return -1
}

func (k *kArith) kxAt(a kxPoly, i int) *polynomial.RationalFunc {
	if i < 0 || i >= len(a) || a[i] == nil {
		return polynomial.NewRationalZero()
	}
	return a[i]
}

func (k *kArith) kxAdd(a, b kxPoly) kxPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(kxPoly, n)
	for i := 0; i < n; i++ {
		out[i] = k.add(k.kxAt(a, i), k.kxAt(b, i))
		if out[i] == nil {
			return nil
		}
	}
	return out
}

func (k *kArith) kxScale(a kxPoly, c *polynomial.RationalFunc) kxPoly {
	out := make(kxPoly, len(a))
	for i := range a {
		out[i] = k.mul(k.kxAt(a, i), c)
		if out[i] == nil {
			return nil
		}
	}
	return out
}

func (k *kArith) kxMul(a, b kxPoly) kxPoly {
	da, db := k.kxDeg(a), k.kxDeg(b)
	if da < 0 || db < 0 {
		return kxPoly{}
	}
	out := make(kxPoly, da+db+1)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	for i := 0; i <= da; i++ {
		ai := k.kxAt(a, i)
		if k.isZero(ai) {
			continue
		}
		for j := 0; j <= db; j++ {
			bj := k.kxAt(b, j)
			if k.isZero(bj) {
				continue
			}
			out[i+j] = k.add(out[i+j], ai.Mul(bj))
			if out[i+j] == nil {
				return nil
			}
		}
	}
	return out
}

// kxMod returns a mod q for a monic-normalizable q (leading coefficient inverted in K).
func (k *kArith) kxMod(a, q kxPoly) (kxPoly, bool) {
	dq := k.kxDeg(q)
	if dq < 0 {
		return nil, false
	}
	lcInv, err := k.inv(k.kxAt(q, dq))
	if err != nil {
		return nil, false
	}
	rem := make(kxPoly, len(a))
	copy(rem, a)
	for {
		dr := k.kxDeg(rem)
		if dr < dq {
			break
		}
		coef := k.mul(k.kxAt(rem, dr), lcInv)
		if coef == nil {
			return nil, false
		}
		shift := dr - dq
		for i := 0; i <= dq; i++ {
			t := k.mul(coef, k.kxAt(q, i))
			if t == nil {
				return nil, false
			}
			rem[shift+i] = k.sub(k.kxAt(rem, shift+i), t)
			if rem[shift+i] == nil {
				return nil, false
			}
		}
	}
	if k.kxDeg(rem) < 0 {
		return kxPoly{}, true
	}
	return rem[:k.kxDeg(rem)+1], true
}

// kxInvMod inverts a modulo q in L = K[x]/(q) by the extended Euclidean algorithm.
// ok=false when a is not invertible (shares a factor with q over K) or arithmetic fails.
func (k *kArith) kxInvMod(a, q kxPoly) (kxPoly, bool) {
	r0 := make(kxPoly, len(q))
	copy(r0, q)
	r1, ok := k.kxMod(a, q)
	if !ok || k.kxDeg(r1) < 0 {
		return nil, false
	}
	s0 := kxPoly{}
	s1 := kxPoly{polynomial.NewRationalOne()}
	for k.kxDeg(r1) > 0 {
		quo, rem, ok := k.kxDivMod(r0, r1)
		if !ok {
			return nil, false
		}
		s2 := k.kxAdd(s0, k.kxScale(k.kxMul(quo, s1), polynomial.NewRationalConst(big.NewRat(-1, 1))))
		if s2 == nil {
			return nil, false
		}
		r0, r1 = r1, rem
		s0, s1 = s1, s2
	}
	if k.kxDeg(r1) != 0 {
		return nil, false
	}
	cInv, err := k.inv(k.kxAt(r1, 0))
	if err != nil {
		return nil, false
	}
	out := k.kxScale(s1, cInv)
	if out == nil {
		return nil, false
	}
	return k.kxMod(out, q)
}

// kxDivMod returns (quotient, remainder) of a ÷ b over K.
func (k *kArith) kxDivMod(a, b kxPoly) (kxPoly, kxPoly, bool) {
	db := k.kxDeg(b)
	if db < 0 {
		return nil, nil, false
	}
	lcInv, err := k.inv(k.kxAt(b, db))
	if err != nil {
		return nil, nil, false
	}
	rem := make(kxPoly, len(a))
	copy(rem, a)
	da := k.kxDeg(rem)
	if da < db {
		return kxPoly{}, rem, true
	}
	quo := make(kxPoly, da-db+1)
	for i := range quo {
		quo[i] = polynomial.NewRationalZero()
	}
	for {
		dr := k.kxDeg(rem)
		if dr < db {
			break
		}
		coef := k.mul(k.kxAt(rem, dr), lcInv)
		if coef == nil {
			return nil, nil, false
		}
		shift := dr - db
		quo[shift] = coef
		for i := 0; i <= db; i++ {
			t := k.mul(coef, k.kxAt(b, i))
			if t == nil {
				return nil, nil, false
			}
			rem[shift+i] = k.sub(k.kxAt(rem, shift+i), t)
			if rem[shift+i] == nil {
				return nil, nil, false
			}
		}
	}
	return quo, rem, true
}

// kyPoly is a dense polynomial in the extension variable y with coefficients in
// L = K[x]/(q) (each coefficient a kxPoly of degree < deg q).
type kyPoly []kxPoly

func (k *kArith) kyDeg(a kyPoly) int {
	for i := len(a) - 1; i >= 0; i-- {
		if k.kxDeg(a[i]) >= 0 {
			return i
		}
	}
	return -1
}

// kyModPoly reduces a modulo b (both in y over L = K[x]/(q)).
func (k *kArith) kyModPoly(a, b kyPoly, q kxPoly) (kyPoly, bool) {
	db := k.kyDeg(b)
	if db < 0 {
		return nil, false
	}
	lcInv, ok := k.kxInvMod(b[db], q)
	if !ok {
		return nil, false
	}
	rem := make(kyPoly, len(a))
	copy(rem, a)
	for {
		dr := k.kyDeg(rem)
		if dr < db {
			break
		}
		coefRaw := k.kxMul(rem[dr], lcInv)
		if coefRaw == nil {
			return nil, false
		}
		coef, ok := k.kxMod(coefRaw, q)
		if !ok {
			return nil, false
		}
		shift := dr - db
		for i := 0; i <= db; i++ {
			prod := k.kxMul(coef, b[i])
			if prod == nil {
				return nil, false
			}
			prod, ok = k.kxMod(prod, q)
			if !ok {
				return nil, false
			}
			neg := k.kxScale(prod, polynomial.NewRationalConst(big.NewRat(-1, 1)))
			if neg == nil {
				return nil, false
			}
			var target kxPoly
			if shift+i < len(rem) && rem[shift+i] != nil {
				target = rem[shift+i]
			} else {
				target = kxPoly{}
			}
			sum := k.kxAdd(target, neg)
			if sum == nil {
				return nil, false
			}
			rem[shift+i] = sum
		}
	}
	d := k.kyDeg(rem)
	if d < 0 {
		return kyPoly{}, true
	}
	return rem[:d+1], true
}

// kyGCDModQ computes gcd(a, b) in y over the residue ring L = K[x]/(q) by the Euclidean
// algorithm; ok=false when a leading coefficient is not invertible in L (q reducible over
// K along the run) or any exact step fails — an honest "unsupported", never a verdict.
func (k *kArith) kyGCDModQ(a, b kyPoly, q kxPoly) (kyPoly, bool) {
	if k.kyDeg(a) < 0 {
		return b, k.kyDeg(b) >= 0
	}
	for k.kyDeg(b) >= 0 {
		r, ok := k.kyModPoly(a, b, q)
		if !ok {
			return nil, false
		}
		a, b = b, r
	}
	d := k.kyDeg(a)
	if d < 0 {
		return nil, false
	}
	lcInv, ok := k.kxInvMod(a[d], q)
	if !ok {
		return nil, false
	}
	out := make(kyPoly, d+1)
	for i := 0; i <= d; i++ {
		prod := k.kxMul(a[i], lcInv)
		if prod == nil {
			return nil, false
		}
		red, ok := k.kxMod(prod, q)
		if !ok {
			return nil, false
		}
		out[i] = red
	}
	return out, true
}

// rfToKxModQ converts a rational function in the base variable (and possibly z) to an
// element of L = K[x]/(q): numerator reduced mod q, denominator inverted in L.
func (k *kArith) rfToKxModQ(rf *polynomial.RationalFunc, xVar string, q kxPoly) (kxPoly, bool) {
	if rf == nil || rf.IsZero() {
		return kxPoly{}, true
	}
	num, ok := k.polyMVToKx(rf.Num, xVar)
	if !ok {
		return nil, false
	}
	num, ok = k.kxMod(num, q)
	if !ok {
		return nil, false
	}
	den, ok := k.polyMVToKx(rf.Den, xVar)
	if !ok {
		return nil, false
	}
	denInv, ok := k.kxInvMod(den, q)
	if !ok {
		return nil, false
	}
	prod := k.kxMul(num, denInv)
	if prod == nil {
		return nil, false
	}
	return k.kxMod(prod, q)
}

// polyMVToKx converts a multivariate polynomial whose variables are ⊆ {xVar, zVar} into a
// kxPoly (dense in xVar with K coefficients).
func (k *kArith) polyMVToKx(p *polynomial.PolyMV, xVar string) (kxPoly, bool) {
	if p == nil || p.IsZero() {
		return kxPoly{}, true
	}
	pof, err := polynomial.PolyMVToPolyOverFieldByVar(p, xVar)
	if err != nil || pof == nil {
		return nil, false
	}
	deg := pof.Degree()
	out := make(kxPoly, deg+1)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	if pof.Const != nil && !pof.Const.IsZero() {
		c := k.red(pof.Const)
		if c == nil {
			return nil, false
		}
		out[0] = c
	}
	for t := pof.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c := k.red(t.Coeff)
		if c == nil {
			return nil, false
		}
		out[t.Exp] = k.add(out[t.Exp], c)
		if out[t.Exp] == nil {
			return nil, false
		}
	}
	return out, true
}

// pofYToKyModQ converts a polynomial in the extension variable (coefficients rational in
// the base variable, possibly carrying z) into a kyPoly over L = K[x]/(q).
func (k *kArith) pofYToKyModQ(p *polynomial.PolyOverField, xVar string, q kxPoly) (kyPoly, bool) {
	if p == nil || p.IsZero() {
		return kyPoly{}, true
	}
	deg := p.Degree()
	out := make(kyPoly, deg+1)
	for i := range out {
		out[i] = kxPoly{}
	}
	if p.Const != nil && !p.Const.IsZero() {
		c, ok := k.rfToKxModQ(p.Const, xVar, q)
		if !ok {
			return nil, false
		}
		out[0] = c
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := k.rfToKxModQ(t.Coeff, xVar, q)
		if !ok {
			return nil, false
		}
		out[t.Exp] = k.kxAdd(out[t.Exp], c)
		if out[t.Exp] == nil {
			return nil, false
		}
	}
	return out, true
}

// kResidueBranchBlock is one closed residue place block: the pole prime q(x) (irreducible
// over Q, kept as an exact kxPoly) together with the residue-z branch y ≡ r(x) (mod q),
// r ∈ L = K[x]/(q). It contributes deg(q) K-linear vanishing conditions.
type kResidueBranchBlock struct {
	q    kxPoly
	qDeg int
	r    kxPoly
}

// kResidueBranchBlocks decomposes the full residue-z divisor of the orbit P over the pole
// support into branch blocks, INCLUDING primes that stay nonlinear over K. ok=false when
// any prime's branch structure is out of scope (no gcd, or a residue branch of y-degree
// > 1) — an honest "unsupported".
func kResidueBranchBlocks(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	basis *IntegralBasis,
	k *kArith,
) ([]kResidueBranchBlock, bool) {
	ext := basis.Extension
	if ext == nil || ext.MinimalPoly == nil || A == nil || A.Rep == nil {
		return nil, false
	}
	denFactors, err := polynomial.FactorUnivariateQ(den)
	if err != nil || len(denFactors) == 0 {
		return nil, false
	}
	// The roots of P are residues of the orbit; when none is zero, no place with residue zero is
	// one of its places, so a branch prime with provably zero residue contributes no block
	// (Trager Ch.5 §5.4, printed p.278; branchPrimeHasProvablyZeroResidue). Skipping it also keeps
	// a pole of A's power-basis coefficients there (y^2/(x^2+2) on y^3 = (x^2+1)(x^2+2)^2) from
	// stopping the whole search (Ferratica-5ig78).
	nonzeroOrbit := P.Const != nil && !P.Const.IsZero()
	var blocks []kResidueBranchBlock
	for _, qPof := range denFactors {
		if qPof == nil || qPof.Degree() <= 0 {
			continue
		}
		if nonzeroOrbit && branchPrimeHasProvablyZeroResidue(A, ext, qPof, den) {
			continue
		}
		// A Q-irreducible pole prime can SPLIT over K (e.g. x⁴+1 over K = Q[z]/(z⁴+1/256)
		// = Q(ζ₈) for the quartic curve y⁴ = x⁴+2, Ferratica-b3ph): build one
		// branch block per K-irreducible factor, so each block's local ring
		// L = K[x]/(qᵢ) is a field and the branch gcd stays well-defined. When the
		// factorization is unavailable, fall back to the whole prime as before.
		kFactors := []*polynomial.PolyOverField{qPof}
		if fs, ferr := polynomial.FactorOverNumberField(qPof, P, k.zVar, ext.BaseVar); ferr == nil && len(fs) > 0 {
			kFactors = fs
		}
		for _, qK := range kFactors {
			if qK == nil || qK.Degree() <= 0 {
				continue
			}
			q, ok := k.pofToKx(qK)
			if !ok {
				return nil, false
			}
			blk, ok, fatal := k.residueBranchBlockForPrime(q, P, A, DPrime, ext)
			if fatal {
				return nil, false
			}
			if ok {
				blocks = append(blocks, blk)
			}
		}
	}
	if len(blocks) == 0 {
		return nil, false
	}
	return blocks, true
}

// residueBranchBlockForPrime computes the residue-z branch block over one K-irreducible
// pole prime q (as a kxPoly over K). ok=false with fatal=false means "no residue-z branch
// above q" (a sound skip); fatal=true aborts the whole decomposition (unsupported shape).
func (k *kArith) residueBranchBlockForPrime(
	q kxPoly,
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	ext *AlgebraicExtension,
) (kResidueBranchBlock, bool, bool) {
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(k.zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	{
		Fq, ok := k.pofYToKyModQ(ext.MinimalPoly, ext.BaseVar, q)
		if !ok {
			return kResidueBranchBlock{}, false, true
		}
		Aq, ok := k.pofYToKyModQ(A.Rep, ext.BaseVar, q)
		if !ok {
			return kResidueBranchBlock{}, false, true
		}
		// G = A − z·D' reduced mod q.
		dpq, ok := k.rfToKxModQ(polyOverFieldToRational(DPrime), ext.BaseVar, q)
		if !ok {
			return kResidueBranchBlock{}, false, true
		}
		zdpq := k.kxScale(dpq, zRF)
		if zdpq == nil {
			return kResidueBranchBlock{}, false, true
		}
		Gq := make(kyPoly, len(Aq))
		copy(Gq, Aq)
		if len(Gq) == 0 {
			Gq = kyPoly{kxPoly{}}
		}
		neg := k.kxScale(zdpq, polynomial.NewRationalConst(big.NewRat(-1, 1)))
		if neg == nil {
			return kResidueBranchBlock{}, false, true
		}
		g0 := k.kxAdd(Gq[0], neg)
		if g0 == nil {
			return kResidueBranchBlock{}, false, true
		}
		Gq[0] = g0

		if k.kyDeg(Gq) < 0 {
			// A ≡ z·D' identically mod q cannot happen for a nonzero differential with
			// simple poles; treat as out of scope.
			return kResidueBranchBlock{}, false, true
		}
		g, ok := k.kyGCDModQ(Fq, Gq, q)
		if !ok {
			// Inversion failure: L = K[x]/(q) is not a field along this run (q still
			// reducible over K, e.g. the K-factorization was unavailable) — unsupported.
			return kResidueBranchBlock{}, false, true
		}
		switch k.kyDeg(g) {
		case 0:
			return kResidueBranchBlock{}, false, false // no residue-z branch above q
		case 1:
			inv, ok := k.kxInvMod(g[1], q)
			if !ok {
				return kResidueBranchBlock{}, false, true
			}
			r := k.kxMul(g[0], inv)
			if r == nil {
				return kResidueBranchBlock{}, false, true
			}
			r, ok = k.kxMod(r, q)
			if !ok {
				return kResidueBranchBlock{}, false, true
			}
			r = k.kxScale(r, polynomial.NewRationalConst(big.NewRat(-1, 1)))
			if r == nil {
				return kResidueBranchBlock{}, false, true
			}
			return kResidueBranchBlock{q: q, qDeg: k.kxDeg(q), r: r}, true, false
		default:
			return kResidueBranchBlock{}, false, true // multi-branch residue block: needs the order-l ladder
		}
	}
}

// pofToKx converts a PolyOverField in the base variable whose coefficients are rational
// functions of z (K-irreducible factors from FactorOverNumberField) into a kxPoly.
func (k *kArith) pofToKx(p *polynomial.PolyOverField) (kxPoly, bool) {
	if p == nil || p.IsZero() {
		return kxPoly{}, true
	}
	out := make(kxPoly, p.Degree()+1)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	if p.Const != nil && !p.Const.IsZero() {
		c := k.red(p.Const)
		if c == nil {
			return nil, false
		}
		out[0] = c
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c := k.red(t.Coeff)
		if c == nil {
			return nil, false
		}
		out[t.Exp] = k.add(out[t.Exp], c)
		if out[t.Exp] == nil {
			return nil, false
		}
	}
	return out, true
}

// kDivisorSumLogTermL1 searches for an order-1 logarithmic argument u realizing the FULL
// residue-z divisor D_z of the orbit P — all branch blocks at once, nonlinear primes
// included — as div(u) = D_z − (poles at infinity): candidates come from the same
// Riemann-Roch span as the ladder; each block imposes deg(q) exact K-linear vanishing
// conditions u(x, r_q(x)) ≡ 0 (mod q).
//
// In standalone mode (requireVerify) the emitted term Σ_{P(α)=0} α·log u is accepted only
// after exact trace verification against h. In candidate mode the first structurally valid
// nullspace vector is returned for the caller's assembled-sum verification.
func kDivisorSumLogTermL1(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	work *kWorkBudget,
	requireVerify bool,
	fields ...*polynomial.DifferentialField,
) (*LogTerm, bool) {
	terms, ok := kDivisorSumLogTermL1Candidates(P, A, DPrime, den, h, basis, D, work, requireVerify, 1, fields...)
	if !ok || len(terms) == 0 {
		return nil, false
	}
	return &terms[0], true
}

// kDivisorSumLogTermL1Candidates is the multi-candidate form: in candidate mode
// (requireVerify=false) it returns up to maxCands structurally valid nullspace candidates
// (an arbitrary single pick can carry spurious extra zeros that only the caller's
// assembled-sum verification can reject — Hearn #13 needed the second candidate for each
// ±5/2 residue, Ferratica-34en); in standalone mode it returns the first term
// that passes exact trace verification.
func kDivisorSumLogTermL1Candidates(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	work *kWorkBudget,
	requireVerify bool,
	maxCands int,
	fields ...*polynomial.DifferentialField,
) ([]LogTerm, bool) {
	if P == nil || P.Degree() < 1 || P.Var == "" || basis == nil || basis.Extension == nil ||
		h == nil || len(basis.Elements) == 0 {
		return nil, false
	}
	if !polyOverFieldCoeffsInQOfVar(P, P.Var) {
		return nil, false
	}
	if maxCands < 1 {
		maxCands = 1
	}
	var collected []LogTerm
	ext := basis.Extension
	k := &kArith{P: P, zVar: P.Var}

	blocks, ok := kResidueBranchBlocks(P, A, DPrime, den, basis, k)
	if !ok {
		return nil, false
	}
	dTotal := 0
	for _, b := range blocks {
		dTotal += b.qDeg
	}
	if dTotal <= 0 {
		return nil, false
	}

	infPl := InfinitePlace(ext)
	normVals := basisNormValuations{} // one norm per basis element for every bound (Ferratica-vr98d)
	for B := 1; B <= dTotal+1; B++ {
		if !work.charge(1) {
			return nil, false
		}
		// Candidate span mirrors kLadderSearch: basis elements scaled by x-powers with pole
		// order at infinity <= B.
		var cands []*AlgebraicFunction
		maxDegX := B + 2*Genus(basis) + ext.MinimalPoly.Degree() + 1
		for _, b := range basis.Elements {
			if b == nil || b.Rep == nil || b.Rep.IsZero() {
				continue
			}
			for j := 0; j <= maxDegX; j++ {
				var xPow *polynomial.RationalFunc
				if j == 0 {
					xPow = polynomial.NewRationalOne()
				} else {
					xp := polynomial.NewPolyVar(ext.BaseVar)
					for i := 1; i < j; i++ {
						xp = xp.Mul(polynomial.NewPolyVar(ext.BaseVar))
					}
					xPow = polynomial.NewRationalFunc(xp, polynomial.NewPolyConst(big.NewRat(1, 1)))
				}
				cand := b.Scale(xPow)
				val, verr := normVals.candidateValuation(b, j, infPl, basis)
				if verr != nil || val < -B {
					continue
				}
				cands = append(cands, cand)
			}
		}
		if len(cands) == 0 {
			continue
		}

		// Vanishing conditions: for each block, u(x, r_q) ≡ 0 (mod q) — deg(q) K-rows.
		rows := make([][]*polynomial.RationalFunc, dTotal)
		for e := range rows {
			rows[e] = make([]*polynomial.RationalFunc, len(cands))
		}
		condOK := true
		for i, cand := range cands {
			rowIdx := 0
			for _, blk := range blocks {
				uq, ok := k.pofYToKyModQ(cand.Rep, ext.BaseVar, blk.q)
				if !ok {
					condOK = false
					break
				}
				// Horner evaluation at y = r in L.
				val := kxPoly{}
				for d := k.kyDeg(uq); d >= 0; d-- {
					prod := k.kxMul(val, blk.r)
					if prod == nil {
						condOK = false
						break
					}
					prod, ok = k.kxMod(prod, blk.q)
					if !ok {
						condOK = false
						break
					}
					val = k.kxAdd(prod, uq[d])
					if val == nil {
						condOK = false
						break
					}
				}
				if !condOK {
					break
				}
				for e := 0; e < blk.qDeg; e++ {
					rows[rowIdx+e][i] = k.kxAt(val, e)
				}
				rowIdx += blk.qDeg
			}
			if !condOK {
				break
			}
		}
		if !condOK {
			continue
		}

		null, nerr := kNullspaceBasis(rows, len(cands), k)
		if nerr != nil || len(null) == 0 {
			continue
		}
		// A wide nullspace means the span is too loose (every vector then carries spurious
		// extra zeros that cannot verify); tighten B instead of burning verification time.
		if requireVerify && len(null) > 4 {
			continue
		}
		for _, vec := range null {
			var combo *polynomial.PolyOverField
			for i, c := range vec {
				if c == nil || c.IsZero() {
					continue
				}
				piece := cands[i].Scale(c).Rep
				if combo == nil {
					combo = piece
				} else {
					combo = combo.Add(piece)
				}
			}
			if combo == nil || combo.IsZero() {
				continue
			}
			term := LogTerm{CoeffPoly: P, AlgArgument: combo}
			if !requireVerify {
				collected = append(collected, term)
				if len(collected) >= maxCands {
					return collected, true
				}
				continue
			}
			if !work.charge(kWorkVerifyCost) {
				return nil, false
			}
			verified, _, verr := verifyLogPartDerivative(h, []LogTerm{term}, basis, D, fields...)
			if verr == nil && verified {
				return []LogTerm{term}, true
			}
		}
	}
	if len(collected) > 0 {
		return collected, true
	}
	return nil, false
}
