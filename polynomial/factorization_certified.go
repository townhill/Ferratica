package polynomial

// Certified factorization (Ferratica-peu9).
//
// FactorUnivariateQ promises "irreducible factors over Q" but has two exits where it returns a
// factor it has NOT proved irreducible, both with err == nil (verified by the peu9 audit):
//
//  1. the unit-binomial skip: a squarefree layer ±z^n ± 1 (after the perfect-power rescaling
//     c z^n ± 1 -> w^n ± 1, w = c^(1/n) z) of degree n >= 32 is returned unfactored, although
//     z^n - 1, every odd-n z^n + 1 and every z^n + 1 with n not a power of 2 are reducible
//     (y^36 + 1 = Phi_8 * Phi_24 * Phi_72);
//  2. the bounded LLL tier, whose step-10 cofactor is "irreducible" only because no short vector
//     was found -- which, with the Mignotte-sized lifting used here, proves nothing.
//
// HISTORICAL THIRD EXIT, CLOSED (Ferratica-86wt). The peu9 audit also found the trace-pruned
// tier (19..26 modular factors) under-splitting NON-MONIC input: its pruning invariant read the
// root sum off every lifted factor as if all were monic and so refuted true subsets
// ((2x+1)(3x+1)prod_{i<=17}(x-i) gave the reducible 6x^2+5x+1, prod_{k=2}^{20}(kx+1) gave degrees
// [4 15]). The lc-normalized invariant (van Hoeij, J. Number Theory 95 (2002), Sec 2.3 Remark 4,
// p.184; recombineFactorsTracePruned) was first used only in the certified mode and is now the only
// invariant, so that tier is complete for every input, on the legacy path too, and it no longer
// appears among the exits.
//
// The two remaining exits are kept unchanged for FactorUnivariateQ's existing callers
// (ResidueReduce relies on the cheap unfactored binomial). FactorUnivariateQCertified shares the
// implementation (factorUnivariateQCore) and adds a flag that is true ONLY when every returned
// factor is proven irreducible:
//
//   - unit binomials of every degree are split completely into cyclotomic polynomials (exit 1 is
//     never taken in this mode);
//   - the trace-pruned tier is shared with the legacy path (it is complete for non-monic input
//     there too, 86wt), so nothing mode-specific is needed for it;
//   - every factor of the LLL tier is re-proved from its own modular factors
//     (certifyFactorsByLiftedSubsets); one that cannot be re-proved leaves the flag false (exit 2).
//
// THE MATHEMATICS (Lang, Algebra, rev. 3rd ed., GTM 211, Ch. VI §3; pdf/"Algebra (Serge Lang)
// GMT211.pdf", PDF page = printed page + 16):
//
//   - Theorem 3.1 (printed p.278 = PDF p.294): [Q(zeta_n) : Q] = phi(n), so the cyclotomic
//     polynomial Phi_n, of degree phi(n), is IRREDUCIBLE over Q (stated on p.279 = PDF p.295);
//   - X^n - 1 = prod_{d | n} Phi_d(X) (p.279), so Phi_n = (X^n - 1) / prod_{d | n, d < n} Phi_d by
//     exact division (MCA Algorithm 14.48 computes it the same way, cyclotomic.go);
//   - hence X^n + 1 = (X^{2n} - 1)/(X^n - 1) = prod_{d | 2n, d does not divide n} Phi_d(X).
//
// So every unit binomial ±X^n ± 1 has an exact, complete factorization into irreducibles with no
// recombination, and the rescaling w = r z maps irreducible factors to irreducible factors.

import (
	"fmt"
	"math/big"
	"sort"
	"sync"
)

// factorQMode selects the contract of factorUnivariateQCore. The zero value is the historic
// FactorUnivariateQ behaviour.
type factorQMode struct {
	// certify: the FactorUnivariateQCertified contract (see the file comment).
	certify bool

	// Test hooks, set only by tests in this package. forceLLLTier sends every recombination with
	// two or more lifted factors to the bounded LLL tier; forceLLLGuardTrip makes every bounded LLL
	// reduction report its guard as tripped, i.e. the step-10 degrade on demand.
	forceLLLTier      bool
	forceLLLGuardTrip bool
}

// FactorUnivariateQCertified factors f over Q exactly like FactorUnivariateQ (same factor list
// convention, Ferratica-4r0j: the list is [kappa?, factors...] with its product EXACTLY f;
// the constant factor kappa carries the SIGN and the content of f, and every scalar a squarefree
// layer lost, as one separate constant at index 0 present iff kappa != 1; the rational scalar of
// each squarefree layer is folded into that layer's first factor; every factor is repeated by its
// multiplicity) and reports whether the factorization is CERTIFIED COMPLETE:
//
//	certified = true   every non-constant factor returned is proven irreducible over Q;
//	certified = false  some factor is only "not split" (the bounded LLL degrade); the list is still
//	                   a correct factorization of f, just possibly not into irreducibles.
//
// Unit binomials ±w^n ± 1 of ANY degree (also c z^n ± 1 with c a perfect n-th power) are split
// completely into cyclotomic polynomials and certified (Lang, Algebra, VI §3 Thm 3.1, p.278-279).
// Callers that turn factors into places, residue fields, residue degrees, place counts or
// irreducibility verdicts must use this function and decline on certified = false.
func FactorUnivariateQCertified(f *PolyOverField) ([]*PolyOverField, bool, error) {
	return FactorUnivariateQCertifiedWithOptions(f, FactorizationOptions{})
}

// FactorUnivariateQCertifiedWithOptions is FactorUnivariateQCertified under a caller-supplied
// resource contract (see FactorUnivariateQWithOptions): budget exhaustion is an error wrapping
// ErrFactorizationWorkBudget, never a certified result.
func FactorUnivariateQCertifiedWithOptions(f *PolyOverField, opts FactorizationOptions) ([]*PolyOverField, bool, error) {
	return factorUnivariateQCertifiedMode(f, opts, factorQMode{certify: true})
}

// FactorUnivariateQWithCertificate returns FactorUnivariateQ's factorization UNCHANGED -- the same
// factors in the same order -- together with whether it is certified complete (every non-constant
// factor proven irreducible over Q). certified = false means one of the two uncertified exits of
// the historic factorizer was taken (the unit-binomial skip at degree >= 32, the bounded LLL tier);
// the list is still a correct factorization of f. (The trace-pruned tier on non-monic input was a
// third such exit in the peu9 audit; Ferratica-86wt closed it, see the file comment.)
//
// It exists for callers whose OUTPUT ORDER is a convention elsewhere in the repo (the Puiseux
// enumeration numbers places by the order of the linear factors, algebraic/puiseux.go): they keep
// the historic order when it is certified and consult FactorUnivariateQCertified only when it is
// not. Everyone else should call FactorUnivariateQCertified directly.
func FactorUnivariateQWithCertificate(f *PolyOverField) ([]*PolyOverField, bool, error) {
	return factorUnivariateQCore(f, NoOpTracer{}, newFactorWorkMeter(0), factorQMode{})
}

// factorUnivariateQCertifiedMode is the certified entry point with explicit test hooks.
func factorUnivariateQCertifiedMode(f *PolyOverField, opts FactorizationOptions, mode factorQMode) ([]*PolyOverField, bool, error) {
	tracer := opts.Tracer
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	mode.certify = true
	return factorUnivariateQCore(f, tracer, newFactorWorkMeter(opts.WorkBudget), mode)
}

// ---------------------------------------------------------------------------------------
// Cyclotomic split of unit binomials
// ---------------------------------------------------------------------------------------

// cyclotomicMemo caches Phi_d (MCA Alg 14.48 in cyclotomicPolyInt). Entries are never handed out
// directly: cyclotomicPolyIntMemo returns a copy, so callers may mutate what they get.
var cyclotomicMemo = struct {
	mu sync.Mutex
	m  map[int]*PolyInt
}{m: map[int]*PolyInt{}}

func cyclotomicPolyIntMemo(d int) (*PolyInt, error) {
	cyclotomicMemo.mu.Lock()
	c, ok := cyclotomicMemo.m[d]
	cyclotomicMemo.mu.Unlock()
	if !ok {
		var err error
		c, err = cyclotomicPolyInt(d)
		if err != nil {
			return nil, err
		}
		cyclotomicMemo.mu.Lock()
		if len(cyclotomicMemo.m) >= 4096 {
			cyclotomicMemo.m = map[int]*PolyInt{}
		}
		cyclotomicMemo.m[d] = c
		cyclotomicMemo.mu.Unlock()
	}
	return trimPolyInt(c), nil // trimPolyInt deep-copies
}

// divisorsOf returns the positive divisors of n in increasing order.
func divisorsOf(n int) []int {
	var small, large []int
	for d := 1; d*d <= n; d++ {
		if n%d != 0 {
			continue
		}
		small = append(small, d)
		if d*d != n {
			large = append(large, n/d)
		}
	}
	for i := len(large) - 1; i >= 0; i-- {
		small = append(small, large[i])
	}
	return small
}

// cyclotomicFactorsOfUnitBinomial factors a unit binomial b = ±w^n ± 1 (isUnitBinomialIntPoly)
// completely over Q:
//
//	b = sign * (w^n - 1) = sign * prod_{d | n} Phi_d(w),                   or
//	b = sign * (w^n + 1) = sign * prod_{d | 2n, d does not divide n} Phi_d(w),
//
// with sign = lc(b) = ±1 (Lang, Algebra, VI §3 Thm 3.1 and p.279). Each Phi_d is irreducible over
// Q, so the factorization is complete. The product is re-checked exactly before returning.
func cyclotomicFactorsOfUnitBinomial(b *PolyInt) ([]*PolyInt, int, error) {
	if !isUnitBinomialIntPoly(b) {
		return nil, 0, fmt.Errorf("cyclotomicFactorsOfUnitBinomial: not a unit binomial")
	}
	n := b.Degree()
	sign := b.Coeffs[n].Sign() // lc = ±1
	// monic M = sign * b = w^n + c with c = sign * b_0 = ±1
	c := b.Coeffs[0].Sign() * sign
	var indices []int
	if c < 0 { // w^n - 1
		indices = divisorsOf(n)
	} else { // w^n + 1
		for _, d := range divisorsOf(2 * n) {
			if n%d != 0 {
				indices = append(indices, d)
			}
		}
	}
	factors := make([]*PolyInt, 0, len(indices))
	prod := &PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}
	for _, d := range indices {
		phi, err := cyclotomicPolyIntMemo(d)
		if err != nil {
			return nil, 0, err
		}
		factors = append(factors, phi)
		prod = mulPolyInt(prod, phi)
	}
	// Exact check: prod == w^n + c.
	prod = trimPolyInt(prod)
	if prod.Degree() != n {
		return nil, 0, fmt.Errorf("cyclotomicFactorsOfUnitBinomial: product has degree %d, want %d", prod.Degree(), n)
	}
	for i, coef := range prod.Coeffs {
		want := int64(0)
		switch i {
		case 0:
			want = int64(c)
		case n:
			want = 1
		}
		if coef.Cmp(big.NewInt(want)) != 0 {
			return nil, 0, fmt.Errorf("cyclotomicFactorsOfUnitBinomial: product differs from w^%d %+d at degree %d", n, c, i)
		}
	}
	return factors, sign, nil
}

// ---------------------------------------------------------------------------------------
// Re-proving the factors of the bounded LLL tier
// ---------------------------------------------------------------------------------------

// certifyFactorsByLiftedSubsets re-proves (or refines) every factor g of G, a factorization of the
// squarefree primitive f into coprime factors over Z, from the Hensel-lifted modular factors of f:
//
//   - S_g, the lifted factors dividing g modulo p, is g's own factorization modulo p (f is
//     squarefree modulo p, so the S_g are disjoint and their degrees must add up to deg g);
//   - |S_g| = 1: g is irreducible modulo p with p not dividing lc(g), hence irreducible over Q;
//   - 2 <= |S_g| <= bruteForceRecombinationMaxFactors: exact Zassenhaus recombination of g over
//     S_g (recombineFactorsBruteForce) is COMPLETE. The lifting suffices: every factor h of g
//     divides f, so lc(g)/lc(h) * h has coefficients below the Mignotte bound of f, which
//     p^k >= 2 * landauBound(f) * |lc(f)| covers; the lifted factors are made monic modulo p^k
//     first so lc(g) is the only leading-coefficient scaling in a candidate;
//   - otherwise g is kept as returned and certified = false.
func certifyFactorsByLiftedSubsets(G, lifted []*PolyInt, p, pk *big.Int, tracer Tracer, meter *factorWorkMeter) ([]*PolyInt, bool, error) {
	all := make(map[int]bool, len(lifted))
	for i := range lifted {
		all[i] = true
	}
	monic := make([]*PolyInt, len(lifted))
	for i, u := range lifted {
		if u == nil || u.Degree() < 1 {
			return G, false, nil
		}
		inv := new(big.Int).ModInverse(new(big.Int).Mod(u.LeadingCoeff(), pk), pk)
		if inv == nil {
			return G, false, nil
		}
		monic[i] = reducePolyIntSymmetricMod(scalePolyInt(u, inv), pk)
	}
	certified := true
	var out []*PolyInt
	for _, g := range G {
		if g == nil || g.Degree() < 1 {
			continue
		}
		if g.Degree() == 1 {
			out = append(out, g)
			continue
		}
		S := modularDivisibilitySet(all, lifted, g, p)
		degS := 0
		for _, idx := range S {
			degS += lifted[idx].Degree()
		}
		switch {
		case len(S) == 0 || degS != g.Degree():
			certified = false
			out = append(out, g)
		case len(S) == 1:
			out = append(out, g)
		case len(S) <= bruteForceRecombinationMaxFactors:
			sweeps := uint64(1) << uint(len(S)-1)
			if err := meter.admit("certify-bruteforce",
				saturatingMul(sweeps, polyWorkUnits(g.Degree(), bitLenOf(pk)))); err != nil {
				return nil, false, err
			}
			sub := make([]*PolyInt, len(S))
			for k, idx := range S {
				sub[k] = monic[idx]
			}
			parts := recombineFactorsBruteForce(g, sub, pk)
			if len(parts) > 1 {
				tracer.Progress(fmt.Sprintf("Q-factorization: certification split an LLL-tier factor of degree %d into %d factors", g.Degree(), len(parts)))
			}
			out = append(out, parts...)
		default:
			tracer.Progress(fmt.Sprintf("Q-factorization: LLL-tier factor of degree %d has %d modular factors; irreducibility not certified", g.Degree(), len(S)))
			certified = false
			out = append(out, g)
		}
	}
	if len(out) == 0 {
		return G, false, nil
	}
	return out, certified, nil
}

// ---------------------------------------------------------------------------------------
// Certified factorization over a number field K = Q(alpha)
// ---------------------------------------------------------------------------------------

// maxCertifiedNormShifts bounds the shifts s in x -> x - s*alpha tried for a squarefree norm
// (s = 0, 1, -1, 2, -2, ...). Only finitely many s fail (Trager), but each try costs a resultant,
// so the search is bounded and running out is an UNCERTIFIED result, never a claim.
const maxCertifiedNormShifts = 17

// FactorOverNumberFieldCertified factors f in K[mainVar], K = Q[algVar]/(minPoly), into
// irreducible factors and reports whether the factorization is CERTIFIED COMPLETE. It is
// Trager's squarefree-norm algorithm (B.M. Trager, "Algebraic Factoring and Rational Function
// Integration", SYMSAC '76; H. Cohen, "A Course in Computational Algebraic Number Theory",
// Alg. 3.6.4 -- the same source as factorViaSquarefreeNorm):
//
//  1. minPoly must be CERTIFIED irreducible over Q (FactorUnivariateQCertified), so K is a field;
//  2. s = f / gcd(f, f') in K[x] (exact division) is the squarefree part of f;
//  3. for a shift k, s_k(x) = s(x - k*alpha) and N_k = N_{K/Q}(s_k) = Res_alpha(s_k, minPoly);
//     when N_k is SQUAREFREE, the irreducible factors of s_k over K are gcd(s_k, g_i) for the
//     irreducible factors g_i of N_k over Q, with N(gcd(s_k, g_i)) = g_i (Trager). This needs the
//     rational factorization of N_k to be COMPLETE, so it must be certified;
//  4. the recovered degrees must account exactly (deg g_i = [K:Q] * deg h_i, sum deg h_i = deg s);
//  5. the multiplicity of each irreducible factor in f is found by exact repeated division in K,
//     and sum mult * deg must equal deg f.
//
// The returned factors are MONIC in K with coefficients reduced modulo minPoly, sorted by their
// printed form, each repeated by its multiplicity (the leading coefficient of f is not returned).
// certified = false (with a nil error) when any step cannot be certified: minPoly not certified
// irreducible, no squarefree norm within maxCertifiedNormShifts shifts, an uncertified rational
// factorization, or a failed degree check. The factor list is then the trivial {f} (no second,
// uncertified factorization is run), and callers that need places or residue fields must
// decline. None of
// FactorOverNumberField's special-case shortcuts (tryQuadratic/Cubic/GeneralExtensionFactors) is
// used: they swallow errors from their recursive calls and cannot certify.
func FactorOverNumberFieldCertified(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) ([]*PolyOverField, bool, error) {
	if f == nil || f.IsZero() {
		return nil, false, fmt.Errorf("cannot factor zero polynomial")
	}
	if minPoly == nil || minPoly.Degree() < 1 {
		return nil, false, fmt.Errorf("FactorOverNumberFieldCertified: invalid minimal polynomial")
	}
	// An uncertified outcome returns the TRIVIAL factorization {f}: correct as a product, not
	// claimed irreducible. It does not re-run FactorOverNumberField (whose answer the place code
	// would discard anyway), so a failed certificate costs nothing beyond the certified attempt.
	uncertified := func() ([]*PolyOverField, bool, error) {
		return []*PolyOverField{f}, false, nil
	}

	// (1) K must be a field.
	mFactors, mCert, err := FactorUnivariateQCertified(minPoly)
	if err != nil {
		return nil, false, err
	}
	nonConst := 0
	for _, m := range mFactors {
		if m != nil && m.Degree() >= 1 {
			nonConst++
			if m.Degree() != minPoly.Degree() {
				nonConst = 2
			}
		}
	}
	if !mCert || nonConst != 1 {
		return uncertified()
	}
	degK := minPoly.Degree()

	if f.Degree() == 0 {
		return []*PolyOverField{f}, true, nil
	}
	fm, err := MakeMonicInK(reducePolyCoeffsModMinPoly(f, minPoly, algVar), minPoly, algVar, mainVar)
	if err != nil || fm == nil || fm.Degree() != f.Degree() {
		return uncertified()
	}
	fm = reducePolyCoeffsModMinPoly(fm, minPoly, algVar)
	if fm.Degree() == 1 {
		return []*PolyOverField{fm}, true, nil
	}

	// (2) squarefree part.
	s := fm
	if d := derivativeInMainVar(fm, mainVar); d != nil && !d.IsZero() {
		g, gErr := PolyGCDInNumberFieldFull(fm, d, minPoly, algVar, mainVar)
		if gErr != nil || g == nil || g.IsZero() {
			return uncertified()
		}
		if g.Degree() > 0 {
			q, rem, dErr := PolyDivideInKFull(fm, g, minPoly, algVar, mainVar)
			if dErr != nil || q == nil || (rem != nil && !rem.IsZero()) {
				return uncertified()
			}
			s, err = MakeMonicInK(reducePolyCoeffsModMinPoly(q, minPoly, algVar), minPoly, algVar, mainVar)
			if err != nil || s == nil {
				return uncertified()
			}
			s = reducePolyCoeffsModMinPoly(s, minPoly, algVar)
		}
	}

	// (3)-(4) irreducible factors of the squarefree part.
	irreducibles, ok, err := factorSquarefreeOverNumberFieldCertified(s, minPoly, degK, algVar, mainVar)
	if err != nil {
		return nil, false, err
	}
	if !ok {
		return uncertified()
	}

	// (5) multiplicities.
	type counted struct {
		p    *PolyOverField
		mult int
	}
	var all []counted
	total := 0
	for _, pf := range irreducibles {
		cur := fm
		mult := 0
		for cur != nil && cur.Degree() >= pf.Degree() {
			q, rem, dErr := PolyDivideInKFull(cur, pf, minPoly, algVar, mainVar)
			if dErr != nil || q == nil {
				return uncertified()
			}
			if rem != nil && !rem.IsZero() {
				break
			}
			mult++
			cur = reducePolyCoeffsModMinPoly(q, minPoly, algVar)
		}
		if mult < 1 {
			return uncertified()
		}
		all = append(all, counted{p: pf, mult: mult})
		total += mult * pf.Degree()
	}
	if total != fm.Degree() {
		return uncertified()
	}
	sort.SliceStable(all, func(i, j int) bool { return all[i].p.String() < all[j].p.String() })
	var out []*PolyOverField
	for _, c := range all {
		for r := 0; r < c.mult; r++ {
			out = append(out, c.p)
		}
	}
	return out, true, nil
}

// factorSquarefreeOverNumberFieldCertified returns the monic irreducible factors (coefficients
// reduced modulo minPoly) of the SQUAREFREE monic s over K, by Trager's squarefree-norm method,
// with ok = true only when a squarefree norm with a certified complete rational factorization was
// found and the degrees account exactly.
func factorSquarefreeOverNumberFieldCertified(s, minPoly *PolyOverField, degK int, algVar, mainVar string) ([]*PolyOverField, bool, error) {
	if s.Degree() == 1 {
		return []*PolyOverField{s}, true, nil
	}
	for try := 0; try < maxCertifiedNormShifts; try++ {
		k := int64((try + 1) / 2)
		if try%2 == 0 {
			k = -k // 0, 1, -1, 2, -2, ... (try 0 gives k = 0)
		}
		shifted := s
		if k != 0 {
			var err error
			shifted, err = shiftMainVarByAlgebraic(s, algVar, mainVar, -k)
			if err != nil || shifted == nil || shifted.Degree() != s.Degree() {
				continue
			}
			shifted = reducePolyCoeffsModMinPoly(shifted, minPoly, algVar)
		}
		norm, err := ComputeNormPolynomial(shifted, minPoly, algVar, mainVar)
		if err != nil || norm == nil || norm.IsZero() || norm.Degree() != degK*s.Degree() {
			continue
		}
		nd := derivativeInMainVar(norm, norm.Var)
		if nd == nil || nd.IsZero() {
			continue
		}
		sq, err := PolyGCD(norm, nd)
		if err != nil || sq == nil || sq.Degree() != 0 {
			continue // N(s_k) not squarefree: this shift is bad
		}
		normFactors, cert, err := FactorUnivariateQCertified(norm)
		if err != nil {
			return nil, false, err
		}
		if !cert {
			continue // another shift may give a norm whose factorization can be certified
		}
		var out []*PolyOverField
		degSum := 0
		failed := false
		for _, g := range normFactors {
			if g == nil || g.Degree() < 1 {
				continue
			}
			h, gErr := PolyGCDInNumberFieldFull(shifted, g, minPoly, algVar, mainVar)
			if gErr != nil || h == nil || h.Degree() < 1 || g.Degree() != degK*h.Degree() {
				failed = true
				break
			}
			if k != 0 {
				h, gErr = shiftMainVarByAlgebraic(h, algVar, mainVar, k)
				if gErr != nil || h == nil {
					failed = true
					break
				}
			}
			h, gErr = MakeMonicInK(reducePolyCoeffsModMinPoly(h, minPoly, algVar), minPoly, algVar, mainVar)
			if gErr != nil || h == nil || h.Degree() < 1 {
				failed = true
				break
			}
			h = reducePolyCoeffsModMinPoly(h, minPoly, algVar)
			out = append(out, h)
			degSum += h.Degree()
		}
		if failed || degSum != s.Degree() {
			continue
		}
		return out, true, nil
	}
	return nil, false, nil
}

// derivativeInMainVar is d/d(mainVar) of f, whose coefficients are constants for mainVar (they may
// involve the algebraic generator).
func derivativeInMainVar(f *PolyOverField, mainVar string) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}
	out := NewPolyOverFieldZero()
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp < 1 || t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c := t.Coeff.Mul(NewRationalConst(big.NewRat(int64(t.Exp), 1)))
		if t.Exp == 1 {
			out = out.Add(NewPolyOverFieldConst(c))
		} else {
			out = out.Add(NewPolyOverFieldMonomial(mainVar, c, t.Exp-1))
		}
	}
	return &PolyOverField{Var: mainVar, Head: out.Head, Const: out.Const}
}
