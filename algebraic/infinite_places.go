package algebraic

// Decomposition of the place x = ∞ for an arbitrary algebraic extension.
//
// Trager works throughout with the places of K(x, y), and Chapter 2 ("normalization at
// infinity", Trager/images/Chapter 2/page-253.png–page-254.png) treats the places over x = ∞ on the
// same footing as the finite ones: each carries a ramification index e_P and a residue degree
// f_P with Σ_P e_P·f_P = n = deg_y F. The historical InfinitePlaces only understood quadratic
// extensions and reported a single place for everything else, which is wrong as soon as
// infinity splits — e.g. y³ = 1 − x³, where the projective cubic meets Z = 0 in three distinct
// geometric branches forming two places over ℚ (one rational, one of residue degree 2).
//
// The decomposition below is the first stage of Newton–Puiseux at t = 1/x = 0:
//
//  1. Scale y so that it is integral at t = 0. With F = y^n + Σ_{j<n} a_j(x) y^j monic, the
//     smallest such scaling is y = Y/t^m, m = max_{j<n} ⌈deg a_j / (n−j)⌉, giving
//     G(t, Y) = t^{mn}·F(1/t, Y/t^m) = Y^n + Σ_{j<n} G_j(t)·Y^j with every G_j ∈ ℚ[t].
//  2. Take the lower convex hull of {(j, ord_t G_j)} — the Newton polygon of G at t = 0.
//     A hull segment of slope −p/q (lowest terms) carries the branches Y ~ c·t^{p/q}, and q is
//     their ramification index.
//  3. The segment's characteristic polynomial χ(c) determines the residues: each irreducible
//     factor of χ over ℚ of degree d contributes one place with e = q and f = d.
//
// A repeated factor of χ means the branch is not yet separated and needs a further
// Newton–Puiseux iteration. That is not implemented here, so this routine DECLINES (ok=false)
// rather than guessing, and callers keep their previous conservative behaviour.

import (
	"fmt"
	"math/big"
	"sync"

	"ferratica/polynomial"
)

// infinitePlaceInfo describes one place of K(x, y) lying over x = ∞.
//
// A place is a Galois orbit of geometric branches, so ResidueDegree > 1 describes ONE place
// whose residue field properly extends the constant field — not several places.
type infinitePlaceInfo struct {
	Ramification  int // e_P, the ramification index: v_P(1/x) = e_P
	ResidueDegree int // f_P = [residue field of P : K]
}

// maxCharPolyDegreeForPlaceSplit bounds the characteristic polynomial we are willing to
// factor. It was introduced because FactorUnivariateQ returns large unit binomials UNFACTORED
// (minDegreeToSkipBinomialFactorization in polynomial/factorization.go), which silently merged
// several places into one over-large residue degree -- and it was off by one: the skip fires at
// degree >= 32 while this declined only above 32, so chi = c^32 - 1 (y^32 = x^32 + 1) came back as
// ONE place of residue degree 32 instead of six (Ferratica-peu9). Correctness no longer
// rests on this bound: the characteristic polynomial is factored with the CERTIFIED factorization
// (unit binomials split into cyclotomic factors, any uncertified result declines). The bound is
// kept as a cost guard only.
const maxCharPolyDegreeForPlaceSplit = 32

// scaledReciprocalModel is G(t, Y) = t^{mn}·F(1/t, Y/t^m): the curve written in the local
// coordinate t = 1/x at infinity, rescaled so that Y = y·t^m is integral at t = 0.
//
// G is MONIC in Y by construction, which is the property the plain reciprocal substitution
// lacks — substituting x = 1/t into y³ + x³ − 1 and clearing denominators gives t³y³ − t³ + 1,
// whose leading coefficient is t³. Anything that assumes a monic minimal polynomial (norms,
// traces, integral structure) is computing in the wrong ring there.
type scaledReciprocalModel struct {
	Degree int          // n = deg_y F
	Scale  int          // m, the exponent in Y = y·t^m
	Coeffs [][]*big.Rat // Coeffs[j][e] = coefficient of t^e in G_j(t); Coeffs[n] = {1}; nil = G_j is 0
}

// buildScaledReciprocalModel computes G. ok=false is an honest decline: a non-monic defining
// polynomial, or coefficients that are not plain polynomials in the base variable.
func buildScaledReciprocalModel(ext *AlgebraicExtension) (*scaledReciprocalModel, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, false
	}
	F := ext.MinimalPoly
	if F.Var != ext.ExtVar {
		return nil, false
	}
	n := F.Degree()
	if n < 1 {
		return nil, false
	}

	// a[j] holds the coefficients of a_j(x) indexed by the power of x; a nil/empty entry
	// means a_j = 0.
	a := make([][]*big.Rat, n+1)
	if cs, ok := rationalFuncPolyCoeffs(F.Const, ext.BaseVar); ok {
		a[0] = cs
	} else {
		return nil, false
	}
	for t := F.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > n {
			return nil, false
		}
		cs, ok := rationalFuncPolyCoeffs(t.Coeff, ext.BaseVar)
		if !ok {
			return nil, false
		}
		a[t.Exp] = cs
	}

	// Monic in y — the y = Y/t^m scaling below assumes a_n = 1, and Trager's presentation is
	// monic anyway (Ch. 2).
	if ratSliceDegree(a[n]) != 0 || a[n][0].Cmp(big.NewRat(1, 1)) != 0 {
		return nil, false
	}
	// a_0 = 0 would mean y divides F, so F is not irreducible.
	if ratSliceDegree(a[0]) < 0 {
		return nil, false
	}

	// m = max_{j<n} ⌈deg a_j / (n−j)⌉ makes Y = y·t^m integral at t = 0.
	m := 0
	for j := 0; j < n; j++ {
		d := ratSliceDegree(a[j])
		if d < 0 {
			continue
		}
		if q := (d + (n - j) - 1) / (n - j); q > m {
			m = q
		}
	}

	// G_j(t) = t^{m(n−j)}·a_j(1/t), so the coefficient of x^k in a_j lands on t^{m(n−j)−k}.
	// The choice of m guarantees every exponent is non-negative.
	g := make([][]*big.Rat, n+1)
	for j := 0; j <= n; j++ {
		if ratSliceDegree(a[j]) < 0 {
			continue
		}
		shift := m * (n - j)
		row := make([]*big.Rat, shift+1)
		for i := range row {
			row[i] = new(big.Rat)
		}
		for k, c := range a[j] {
			if c == nil || c.Sign() == 0 {
				continue
			}
			e := shift - k
			if e < 0 || e >= len(row) {
				return nil, false
			}
			row[e].Add(row[e], c)
		}
		g[j] = row
	}
	return &scaledReciprocalModel{Degree: n, Scale: m, Coeffs: g}, true
}

// infinitePlaceDetail is an infinitePlaceInfo together with the Newton-polygon data that
// produced it. The place is the Galois orbit of branches Y ~ c·t^{p/q} (Y = y·t^m) with c a root
// of Factor, an irreducible factor over ℚ of the characteristic polynomial Chi of one lower-hull
// segment. Hess's Riemann–Roch code (riemann_roch_hess.go) needs it to give a place over x = ∞
// exact local coordinates; the list order is the BranchIdx convention of InfinitePlaces.
type infinitePlaceDetail struct {
	infinitePlaceInfo
	SlopeNum int                       // p: Y ~ t^{p/q} with p/q in lowest terms (p ≥ 0)
	SlopeDen int                       // q = Ramification
	StartJ   int                       // the segment starts at the Newton-polygon point (StartJ, StartV)
	StartV   int                       // ord_t G_{StartJ}
	Chi      *polynomial.PolyOverField // characteristic polynomial of the segment, variable "c"
	Factor   *polynomial.PolyOverField // the irreducible factor of Chi belonging to this place
}

// infinitePlacesAtInfinity decomposes x = ∞ into its places, returning (e_P, f_P) for each.
// ok=false is an honest decline: the shape is outside the first-stage Newton–Puiseux scope
// (see buildScaledReciprocalModel, or a characteristic polynomial with a repeated factor).
func infinitePlacesAtInfinity(ext *AlgebraicExtension) ([]infinitePlaceInfo, bool) {
	details, ok := infinitePlaceDetailsAtInfinity(ext)
	if !ok {
		return nil, false
	}
	infos := make([]infinitePlaceInfo, len(details))
	for i := range details {
		infos[i] = details[i].infinitePlaceInfo
	}
	return infos, true
}

// infinitePlaceDetailsAtInfinity is infinitePlacesAtInfinity with the segment data retained; the
// two share one implementation, so the (e_P, f_P) list and its order cannot diverge.
func infinitePlaceDetailsAtInfinity(ext *AlgebraicExtension) ([]infinitePlaceDetail, bool) {
	details, why := infinitePlaceDetailsAtInfinityReason(ext)
	return details, why == ""
}

// infinitePlaceDetailsAtInfinityReason is infinitePlaceDetailsAtInfinity with the reason for a
// decline (why != ""). A characteristic polynomial whose factorization over Q cannot be CERTIFIED
// complete declines with a reason starting with factorizationNotCertifiedReason: each factor is a
// place, so an under-factored chi would merge places (Ferratica-peu9).
func infinitePlaceDetailsAtInfinityReason(ext *AlgebraicExtension) ([]infinitePlaceDetail, string) {
	fail := func(why string) ([]infinitePlaceDetail, string) { return nil, why }
	model, ok := buildScaledReciprocalModel(ext)
	if !ok {
		return fail("no monic polynomial model at infinity")
	}
	n, g := model.Degree, model.Coeffs

	type npPoint struct{ j, v int }
	var pts []npPoint
	for j := 0; j <= n; j++ {
		if g[j] == nil {
			continue
		}
		v := ratSliceLowestNonzero(g[j])
		if v < 0 {
			continue
		}
		pts = append(pts, npPoint{j: j, v: v})
	}
	if len(pts) < 2 {
		return fail("fewer than two Newton-polygon points")
	}

	// Lower convex hull (Andrew's monotone chain); pts is already sorted by j.
	hull := make([]npPoint, 0, len(pts))
	for _, p := range pts {
		for len(hull) >= 2 {
			o, b := hull[len(hull)-2], hull[len(hull)-1]
			cross := (b.j-o.j)*(p.v-o.v) - (b.v-o.v)*(p.j-o.j)
			if cross > 0 {
				break
			}
			hull = hull[:len(hull)-1]
		}
		hull = append(hull, p)
	}

	var infos []infinitePlaceDetail
	for s := 0; s+1 < len(hull); s++ {
		start, end := hull[s], hull[s+1]
		dj := end.j - start.j
		dv := start.v - end.v
		if dj <= 0 || dv < 0 {
			return fail("malformed Newton-polygon segment")
		}
		q := dj / gcdInt(dv, dj) // ramification index: denominator of the slope p/q
		if q <= 0 || dj%q != 0 {
			return fail("malformed Newton-polygon segment")
		}

		// χ(c) = Σ_{(j, v_j) on the segment} G_j[v_j] · c^{(j−start.j)/q}
		chi := polynomial.NewPolyOverFieldZero()
		for j := start.j; j <= end.j; j++ {
			if g[j] == nil {
				continue
			}
			v := ratSliceLowestNonzero(g[j])
			if v < 0 {
				continue
			}
			// On the segment iff v·dj == start.v·dj − (j−start.j)·dv.
			if v*dj != start.v*dj-(j-start.j)*dv {
				continue
			}
			if (j-start.j)%q != 0 {
				return fail("a segment point off the lattice of the slope")
			}
			chi = chi.Add(polynomial.NewPolyOverFieldMonomial(
				"c", polynomial.NewRationalConst(g[j][v]), (j-start.j)/q))
		}
		if chi.Degree() != dj/q {
			return fail("the characteristic polynomial has the wrong degree")
		}
		if chi.Degree() > maxCharPolyDegreeForPlaceSplit {
			return fail(fmt.Sprintf("characteristic polynomial of degree %d > %d (cost guard)", chi.Degree(), maxCharPolyDegreeForPlaceSplit))
		}

		// A repeated factor means this branch is not separated yet; the next Newton–Puiseux
		// iteration is out of scope, so decline instead of reporting a wrong place count.
		sq, err := polynomial.Squarefree(chi)
		if err != nil {
			return fail("squarefree decomposition of the characteristic polynomial failed")
		}
		for i := 2; i < len(sq); i++ {
			if sq[i] != nil && sq[i].Degree() > 0 {
				return fail("the characteristic polynomial has a repeated factor (branch not separated)")
			}
		}

		factors, certified, err := factorUnivariateQCertifiedFn(chi)
		if err != nil {
			return fail(fmt.Sprintf("factoring the characteristic polynomial failed: %v", err))
		}
		if !certified {
			return fail(factorizationNotCertifiedReason + " (a characteristic polynomial at infinity)")
		}
		degSum := 0
		for _, fac := range factors {
			if fac == nil || fac.Degree() < 1 {
				continue // the constant content factor
			}
			infos = append(infos, infinitePlaceDetail{
				infinitePlaceInfo: infinitePlaceInfo{Ramification: q, ResidueDegree: fac.Degree()},
				SlopeNum:          dv / gcdInt(dv, dj),
				SlopeDen:          q,
				StartJ:            start.j,
				StartV:            start.v,
				Chi:               chi,
				Factor:            fac,
			})
			degSum += fac.Degree()
		}
		if degSum != chi.Degree() {
			return fail("the characteristic polynomial's factors do not account for its degree")
		}
	}

	// Σ_P e_P·f_P = n is the fundamental identity; if it fails we mis-read the polygon.
	total := 0
	for _, info := range infos {
		if info.Ramification < 1 || info.ResidueDegree < 1 {
			return fail("a place with a non-positive invariant")
		}
		total += info.Ramification * info.ResidueDegree
	}
	if total != n || len(infos) == 0 {
		return fail("sum e_P f_P != n")
	}
	return infos, ""
}

// monicReciprocalExtension builds G(t, Y) = t^{mn}·F(1/t, Y/t^m) as an AlgebraicExtension over
// k(t), t = 1/x, with the extension variable standing for Y = y·t^m and a MONIC minimal
// polynomial. It returns the scaling exponent m so callers can map functions into it.
//
// It works directly over the COEFFICIENT FIELD k rather than through
// buildScaledReciprocalModel, whose [][]*big.Rat coefficient table can only hold rational
// numbers. Routing this through that table made the model unavailable for every curve carrying
// a symbolic parameter (y² = a²-x²), which silently cost the caller its residues at infinity.
// buildScaledReciprocalModel is left alone for the Newton-Puiseux and Hensel consumers, which
// genuinely work over Q.
//
// WHY THIS EXISTS: reciprocalExtension only substitutes x = 1/t and clears denominators, leaving
// a leading coefficient of t^{mn} in y. AlgebraicFunction.Norm assumes the minimal polynomial is
// monic, so norms taken in that model silently describe a DIFFERENT algebraic relation — for
// y² = x²+1 it evaluates against Y² = t²+1 rather than y² = (t²+1)/t², and the resulting
// residue polynomial at infinity comes out z² instead of z²−1.
func monicReciprocalExtension(ext *AlgebraicExtension) (*AlgebraicExtension, int, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, 0, false
	}
	F := ext.MinimalPoly
	if F.Var != ext.ExtVar {
		return nil, 0, false
	}
	n := F.Degree()
	if n < 1 {
		return nil, 0, false
	}

	// a[j] = coefficient of y^j in F, a polynomial in BaseVar over the coefficient field k.
	a := make([]*polynomial.RationalFunc, n+1)
	if F.Const != nil && !F.Const.IsZero() {
		a[0] = F.Const
	}
	for t := F.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > n {
			return nil, 0, false
		}
		if t.Coeff != nil && !t.Coeff.IsZero() {
			a[t.Exp] = t.Coeff
		}
	}
	// Every a_j must be a polynomial in BaseVar; a denominator would not survive the
	// y = Y/t^m scaling as a monic model.
	for j := 0; j <= n; j++ {
		if a[j] != nil && (a[j].Den == nil || !a[j].Den.IsOne()) {
			return nil, 0, false
		}
	}
	// Monic in y — the y = Y/t^m scaling below assumes a_n = 1, and Trager's presentation is
	// monic anyway (Ch. 2).
	if a[n] == nil || !a[n].IsOne() {
		return nil, 0, false
	}
	// a_0 = 0 would mean y divides F, so F is not irreducible.
	if a[0] == nil {
		return nil, 0, false
	}

	tVar := ext.BaseVar + "_inv"

	// rec[j] = t^{d_j}·a_j(1/t) with d_j = deg_BaseVar(a_j); substitutePolyMVReciprocal returns
	// the pair. Reading d_j from it rather than from a separate degree helper keeps the shift
	// below exactly consistent with the substitution that produced rec[j].
	rec := make([]*polynomial.PolyMV, n+1)
	deg := make([]int, n+1)
	for j := 0; j <= n; j++ {
		if a[j] == nil {
			deg[j] = -1
			continue
		}
		r, d, err := substitutePolyMVReciprocal(a[j].Num, ext.BaseVar, tVar)
		if err != nil {
			return nil, 0, false
		}
		rec[j] = r
		deg[j] = d
	}

	// m = max_{j<n} ceil(deg a_j / (n-j)) makes Y = y·t^m integral at t = 0.
	m := 0
	for j := 0; j < n; j++ {
		if deg[j] < 0 {
			continue
		}
		if q := (deg[j] + (n - j) - 1) / (n - j); q > m {
			m = q
		}
	}

	// G_j(t) = t^{m(n-j)}·a_j(1/t) = t^{m(n-j)-d_j}·rec[j]. The choice of m makes every
	// exponent non-negative.
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	G := polynomial.NewPolyOverFieldZero()
	for j := 0; j <= n; j++ {
		if deg[j] < 0 {
			continue
		}
		shift := m*(n-j) - deg[j]
		if shift < 0 {
			return nil, 0, false
		}
		gj := rec[j]
		if shift > 0 {
			gj = gj.Mul(polyMVVarPower(tVar, shift))
		}
		if gj == nil || gj.IsZero() {
			continue
		}
		G = G.Add(polynomial.NewPolyOverFieldMonomial(
			ext.ExtVar, polynomial.NewRationalFunc(gj, one), j))
	}
	if G.Degree() != n {
		return nil, 0, false
	}
	return NewAlgebraicExtension(G, tVar, ext.ExtVar), m, true
}

// mapToMonicReciprocal sends u = Σ_j c_j(x)·y^j to its image under x = 1/t and y = Y/t^m, i.e.
// Σ_j [c_j(1/t)/t^{mj}]·Y^j, as an element of the monic reciprocal extension.
func mapToMonicReciprocal(
	u *AlgebraicFunction,
	fromBaseVar string,
	target *AlgebraicExtension,
	m int,
) (*AlgebraicFunction, error) {
	if u == nil || u.Rep == nil || target == nil {
		return nil, fmt.Errorf("mapToMonicReciprocal: nil input")
	}
	result := polynomial.NewPolyOverFieldZero()
	if u.Rep.Const != nil && !u.Rep.Const.IsZero() {
		c, err := substituteRationalFuncReciprocal(u.Rep.Const, fromBaseVar, target.BaseVar)
		if err != nil {
			return nil, err
		}
		result = result.Add(polynomial.NewPolyOverFieldConst(c))
	}
	for term := u.Rep.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		c, err := substituteRationalFuncReciprocal(term.Coeff, fromBaseVar, target.BaseVar)
		if err != nil {
			return nil, err
		}
		if m != 0 && term.Exp != 0 {
			c = c.Div(baseVarPowerRational(target.BaseVar, m*term.Exp))
		}
		mon := polynomial.NewPolyOverFieldMonomial(target.ExtVar, c, term.Exp)
		if result.IsZero() {
			result = mon
		} else {
			result = result.Add(mon)
		}
	}
	return NewAlgebraicFunction(result, target), nil
}

// infinityResidueProbe lazily answers "does this integrand have residues at the places over
// x = ∞, and what are they?" for IntegrateLogPart's routing and trace.
//
// Lazy because the answer costs deg+1 norms and most integrands never need it: it matters only
// when a finite-orbit construction is about to be REQUIRED to reproduce the whole integrand, or
// when the trace wants to show the complete residue set.
type infinityResidueProbe struct {
	f     *AlgebraicFunction
	basis *IntegralBasis
	D     *polynomial.DiffOperator
	field *polynomial.DifferentialField

	done bool
	poly *polynomial.PolyOverField
	err  error
}

func newInfinityResidueProbe(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) *infinityResidueProbe {
	return &infinityResidueProbe{f: f, basis: basis, D: D, field: field}
}

// polynomial returns R_∞(z), or nil when there are no poles at infinity or the computation
// declined. Errors are absorbed: an unavailable answer must never fail an integration that the
// finite machinery can complete on its own.
func (p *infinityResidueProbe) polynomialAtInfinity() *polynomial.PolyOverField {
	if p == nil {
		return nil
	}
	if !p.done {
		p.done = true
		p.poly, p.err = computeResiduePolynomialAtInfinity(p.f, p.basis, p.D, p.field)
		if p.err != nil {
			p.poly = nil
		}
	}
	return p.poly
}

// hasNonzeroResidues reports whether some place over x = ∞ carries a NONZERO residue, i.e.
// whether the finite residue polynomial is an incomplete picture of the residue set.
func (p *infinityResidueProbe) hasNonzeroResidues() bool {
	rz := p.polynomialAtInfinity()
	return rz != nil && !rz.IsZero() && rz.Degree() > 0 && polyOverFieldHasNonzeroRoot(rz)
}

// provedNoNonzeroResidues reports whether the probe COMPLETED and found no nonzero residue at any
// place over x = ∞. hasNonzeroResidues cannot make that claim: it also returns false when the
// computation declined (errors are absorbed above), and a declined probe proves nothing. A caller
// whose soundness needs the infinity residues to be zero (the degree-zero argument of the
// full-residue-divisor reduction, Ferratica-lbk5) must use this instead.
func (p *infinityResidueProbe) provedNoNonzeroResidues() bool {
	if p == nil || p.f == nil || p.basis == nil {
		return false // nothing was computed: no claim
	}
	rz := p.polynomialAtInfinity()
	if p.err != nil {
		return false
	}
	return !(rz != nil && !rz.IsZero() && rz.Degree() > 0 && polyOverFieldHasNonzeroRoot(rz))
}

// describe renders the probe for the trace.
func (p *infinityResidueProbe) describe() string {
	rz := p.polynomialAtInfinity()
	if p.err != nil {
		return fmt.Sprintf("declined: %v", p.err)
	}
	if rz == nil || rz.IsZero() || rz.Degree() == 0 {
		return "no residues at the places over x = ∞ (the finite residues are the whole set)"
	}
	if !polyOverFieldHasNonzeroRoot(rz) {
		return fmt.Sprintf("R_inf(z) = %s; every root is zero, so infinity contributes no logarithm",
			compactAlgebraicTraceFormula(rz.String()))
	}
	return fmt.Sprintf("R_inf(z) = %s; these residues join the finite ones in the ℚ-basis",
		compactAlgebraicTraceFormula(rz.String()))
}

// infinitePlaceStructureCache memoizes infinitePlacesAtInfinity per extension. The candidate
// filters in the divisor-sum and ladder searches call valuationAtInfinitePlace once per
// candidate, so the Newton polygon and its factorization must not be recomputed each time.
//
// Keyed by extension identity: AlgebraicExtension.MinimalPoly is never reassigned inside this
// package, so a pointer key is stable and avoids a String() on every candidate.
const infinitePlaceStructureCacheCap = 128

var infinitePlaceStructureCache = struct {
	mu sync.Mutex
	m  map[*AlgebraicExtension]infinitePlaceStructureEntry
}{m: map[*AlgebraicExtension]infinitePlaceStructureEntry{}}

type infinitePlaceStructureEntry struct {
	infos []infinitePlaceInfo
	ok    bool
}

func infinitePlacesAtInfinityCached(ext *AlgebraicExtension) ([]infinitePlaceInfo, bool) {
	if ext == nil {
		return nil, false
	}
	infinitePlaceStructureCache.mu.Lock()
	entry, hit := infinitePlaceStructureCache.m[ext]
	infinitePlaceStructureCache.mu.Unlock()
	if hit {
		return entry.infos, entry.ok
	}

	infos, ok := infinitePlacesAtInfinity(ext)

	infinitePlaceStructureCache.mu.Lock()
	if len(infinitePlaceStructureCache.m) >= infinitePlaceStructureCacheCap {
		infinitePlaceStructureCache.m = map[*AlgebraicExtension]infinitePlaceStructureEntry{}
	}
	infinitePlaceStructureCache.m[ext] = infinitePlaceStructureEntry{infos: infos, ok: ok}
	infinitePlaceStructureCache.mu.Unlock()
	return infos, ok
}

// rationalFuncPolyCoeffs returns c with a = Σ_k c[k]·v^k. It requires a to be an honest
// polynomial in v with rational-number coefficients; ok=false for a genuine denominator or a
// dependence on any other variable. A nil or zero input is the zero polynomial (empty slice).
func rationalFuncPolyCoeffs(a *polynomial.RationalFunc, v string) ([]*big.Rat, bool) {
	if a == nil || a.IsZero() {
		return nil, true
	}
	if a.Den == nil || !a.Den.IsOne() {
		return nil, false
	}
	return polyMVConstCoeffsInVar(a.Num, v)
}

// polyMVConstCoeffsInVar expands p as Σ_k c[k]·v^k with every c[k] a rational number.
func polyMVConstCoeffsInVar(p *polynomial.PolyMV, v string) ([]*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return nil, true
	}
	if p.Head == nil {
		c, ok := polyMVRationalConst(p)
		if !ok {
			return nil, false
		}
		return []*big.Rat{c}, true
	}
	if p.Var != v {
		return nil, false
	}
	deg := p.Degree()
	if deg < 0 {
		return nil, false
	}
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	if p.Const != nil {
		out[0].Set(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		c, ok := polyMVRationalConst(t.Coeff)
		if !ok {
			return nil, false
		}
		out[t.Exp].Add(out[t.Exp], c)
	}
	return out, true
}

// polyMVRationalConst reads p as a rational number, or reports ok=false if it is not constant.
func polyMVRationalConst(p *polynomial.PolyMV) (*big.Rat, bool) {
	if p == nil {
		return nil, false
	}
	if p.IsZero() {
		return new(big.Rat), true
	}
	if p.Head != nil || p.Const == nil {
		return nil, false
	}
	return new(big.Rat).Set(p.Const), true
}

// ratSliceDegree returns the largest index holding a nonzero entry, or −1 when all are zero.
func ratSliceDegree(cs []*big.Rat) int {
	for i := len(cs) - 1; i >= 0; i-- {
		if cs[i] != nil && cs[i].Sign() != 0 {
			return i
		}
	}
	return -1
}

// ratSliceLowestNonzero returns the smallest index holding a nonzero entry, or −1.
func ratSliceLowestNonzero(cs []*big.Rat) int {
	for i, c := range cs {
		if c != nil && c.Sign() != 0 {
			return i
		}
	}
	return -1
}
