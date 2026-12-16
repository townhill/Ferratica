package algebraic

// Places over a RATIONAL point x = a, read off the Newton polygon of F(x + a, y)
// (Ferratica-0y53q.7, review finding A4).
//
// THE DEFECT. The Puiseux enumeration of puiseux.go finds characteristic roots over Q only. On
// y^2 = x^3 - x above x = 0 the ramified edge has characteristic polynomial c^2 + 1, so no branch
// came out of it, and the fallback then emitted the DOUBLE root 0 of F(0, y) = y^2 as an e = 1
// branch: one bogus place, sum e = 1 of 2. The true answer (Stichtenoth, Algebraic Function Fields
// and Codes, 2nd ed., Prop 3.7.3, printed p.122) is one place with e = 2 / gcd(2, 1) = 2, f = 1.
// The residue-divisor construction used that set without RequireComplete.
//
// THE CONSTRUCTION. Write F(x + a, y) = sum_j c_j(x) y^j with c_j in Q(x), v_j = ord_{x=0} c_j and
// a_j the lowest Taylor coefficient of c_j. Take the lower convex hull of the points (j, v_j),
// 0 <= j <= n. A segment from (j1, v1) to (j2, v2), dj = j2 - j1 > 0, has slope
// p/q = (v1 - v2)/dj in lowest terms (q >= 1; p may be zero or negative for a non-monic model)
// and carries the roots y of F in the Puiseux field with v(y) = p/q. Its RESIDUAL polynomial is
//
//	chi(Z) = sum_{(j, v_j) on the segment} a_j Z^{(j - j1)/q},   deg chi = dj/q,
//
// with RELATIVE exponents (the repo's NewtonEdge.CharacteristicPolynomial is c^{j1} chi(c^q)).
// When chi is SQUAREFREE (and the factorization below is certified), every irreducible factor psi
// of chi over Q is EXACTLY ONE place P over x = a with
//
//	e(P | x - a) = q,   f(P | x - a) = deg psi.
//
// Derivation (the repo's sources state the pieces; none states the combination):
//   - Over an algebraic closure K' of Q the roots of F with v(y) = p/q are y = c x^{p/q} + ... with
//     c^q = lambda a root of chi; each simple lambda lifts uniquely (c is a simple root of
//     c^{j1} chi(c^q) since c != 0 and chi'(lambda) != 0), and the q values of c with c^q = lambda
//     are permuted transitively by x^{1/q} -> zeta x^{1/q} (gcd(p, q) = 1), so they are ONE cycle,
//     i.e. one place P'_lambda of F K' with e = q and degree 1 (Schultz, Trager's Algorithm ...
//     Revisited, §2 eq. (2.1), p.3: over k = C the n solutions group into cycles, "also called
//     places, whose values of r total n"). sum_lambda q = dj, and over all segments sum dj = n,
//     so these are all the places of F K' over x = a (Stichtenoth Thm 3.1.11, printed p.74).
//   - lambda is the residue class of the Q-rational function y^q / (x - a)^p at P'_lambda, so a
//     sigma in Gal(K'/Q) maps P'_lambda to P'_{sigma(lambda)}; the places of F K' over a place P of
//     F are one Gal-orbit (Stichtenoth Thm 3.7.1, printed p.121, F K'/F being Galois), so the
//     places over x = a of F correspond to the Gal-orbits of the roots of chi, i.e. to the
//     irreducible factors psi. The constant field extension is unramified (Thm 3.6.3(a), printed
//     p.114), so e(P) = q, and deg Con(P) = deg P (Thm 3.6.3(c)) with Con(P) the sum of the deg psi
//     conjugate places of degree 1 gives f(P | x - a) = deg P = deg psi.
//   - The horizontal segment (p = 0, q = 1) is Kummer's theorem (Thm 3.3.7, printed p.86) for the
//     simple factors of F(a, Y): one place per factor, e = 1, f = its degree.
//
// A residual polynomial with a REPEATED factor (a branch not separated at first order, e.g.
// (y - x)^2 = x^3 above 0), an uncertified factorization (Ferratica-peu9), coefficients
// outside Q, or a non-rational point is a DECLINE: the collection is then marked incomplete and
// every consumer that needs the whole set must decline too. There is NEVER a branch at a multiple
// root of F(a, Y) and never a place without a certified (segment, factor).
//
// REPRESENTATION. A place with f = 1 and a rational q-th root c of lambda keeps the historic
// rational Puiseux branch y = c (x - a)^{p/q} + .... When lambda is not a q-th power in Q the
// branch is written in a SCALED uniformizer x - a = mu t^q with mu = lambda^u, u p = -1 (mod q):
// then y = gamma t^p + ... with gamma = lambda^{(1 + u p)/q} RATIONAL (gamma^q = lambda mu^p), so
// the place has an exact Q-rational parametrization (finite_places_newton.go uses the same
// substitution). Such a place keeps a LOCAL model G(s, y) = F(a + mu s, y) and every coefficient-
// reading method (valuations, residues, series, certificates) runs on it; residues pick up the
// factor mu from dx = mu ds. A place of residue degree > 1 has no Q-rational branch: its
// PuiseuxBranch is nil, its ResidueDegree is deg psi, and its valuations come from the norm
// (exactValuations) or not at all.

import (
	"fmt"
	"math/big"
	"sync"

	"ferratica/polynomial"
)

// newtonPointPlace is one place over x = a certified by newtonPointPlacesAtOrigin.
type newtonPointPlace struct {
	p, q   int                       // segment slope p/q = v_P(y) / v_P(x - a), gcd(p, q) = 1, q >= 1
	psi    *polynomial.PolyOverField // monic irreducible factor of the residual polynomial (variable "c")
	lambda *big.Rat                  // the root of psi when deg psi = 1, else nil
	startJ int                       // the segment's end points in y-exponent
	endJ   int
}

func (s *newtonPointPlace) residueDegree() int {
	if s == nil || s.psi == nil {
		return 1
	}
	return s.psi.Degree()
}

func (s *newtonPointPlace) slope() *big.Rat {
	return big.NewRat(int64(s.p), int64(s.q))
}

// newtonPointMemo caches newtonPointPlacesAtOrigin per printed local model. The result depends on
// the certified factorizer (test-swappable), so resetNewtonPointMemo is called wherever the
// factorization memos are reset.
var newtonPointMemo = struct {
	mu sync.Mutex
	m  map[string]newtonPointMemoEntry
}{m: map[string]newtonPointMemoEntry{}}

type newtonPointMemoEntry struct {
	places []newtonPointPlace
	why    string
}

func resetNewtonPointMemo() {
	newtonPointMemo.mu.Lock()
	newtonPointMemo.m = map[string]newtonPointMemoEntry{}
	newtonPointMemo.mu.Unlock()
}

// newtonPointPlacesAtOrigin returns every place over x = 0 of F (already shifted so the point is
// the origin), or a decline reason. See the file comment for the mathematics.
func newtonPointPlacesAtOrigin(local *polynomial.PolyOverField, xVar, yVar string) ([]newtonPointPlace, string) {
	if local == nil || local.IsZero() {
		return nil, "no local model"
	}
	key := xVar + "|" + yVar + "|" + local.String()
	newtonPointMemo.mu.Lock()
	if e, ok := newtonPointMemo.m[key]; ok {
		newtonPointMemo.mu.Unlock()
		return e.places, e.why
	}
	newtonPointMemo.mu.Unlock()
	places, why := newtonPointPlacesAtOriginUncached(local, xVar, yVar)
	newtonPointMemo.mu.Lock()
	if len(newtonPointMemo.m) > 4096 {
		newtonPointMemo.m = map[string]newtonPointMemoEntry{}
	}
	newtonPointMemo.m[key] = newtonPointMemoEntry{places: places, why: why}
	newtonPointMemo.mu.Unlock()
	return places, why
}

// localOrderAndLead returns ord_{x=0} r and the lowest Taylor coefficient ratio of r in Q(x).
func localOrderAndLead(r *polynomial.RationalFunc, xVar string) (int, *big.Rat, bool) {
	if r == nil || r.IsZero() || r.Num == nil || r.Den == nil {
		return 0, nil, false
	}
	lowest := func(p *polynomial.PolyMV) (int, *big.Rat, bool) {
		pof, err := polynomial.PolyMVToPolyOverFieldByVar(p, xVar)
		if err != nil || pof == nil || pof.IsZero() {
			return 0, nil, false
		}
		depth := pof.Degree() + 1
		if depth < 1 {
			depth = 1
		}
		cs, ok := polyLocalTaylorCoeffs(p, xVar, new(big.Rat), depth)
		if !ok {
			return 0, nil, false
		}
		for i, c := range cs {
			if c != nil && c.Sign() != 0 {
				return i, c, true
			}
		}
		return 0, nil, false
	}
	vn, ln, ok1 := lowest(r.Num)
	vd, ld, ok2 := lowest(r.Den)
	if !ok1 || !ok2 {
		return 0, nil, false
	}
	return vn - vd, new(big.Rat).Quo(ln, ld), true
}

func newtonPointPlacesAtOriginUncached(local *polynomial.PolyOverField, xVar, yVar string) ([]newtonPointPlace, string) {
	if local.Var != "" && local.Var != yVar {
		return nil, "the local model is not a polynomial in the extension variable"
	}
	n := local.Degree()
	if n < 1 {
		return nil, "the local model has degree < 1"
	}
	type npPoint struct {
		j, v int
		lead *big.Rat
	}
	coeffOf := func(j int) *polynomial.RationalFunc {
		if j == 0 {
			return local.Const
		}
		for t := local.Head; t != nil; t = t.Next {
			if t.Exp == j {
				return t.Coeff
			}
		}
		return nil
	}
	if c0 := coeffOf(0); n == 1 && (c0 == nil || c0.IsZero()) {
		// A degree-1 model c_1(x) y with y = 0 identically (a linear component of a function
		// algebra, e.g. y on y(y - 1), Schultz §7): the extension is Q(x) itself, so the point has
		// exactly one place, e = f = 1 (Stichtenoth Thm 3.1.11, printed p.74, with [F' : F] = 1),
		// realised by the constant branch y = 0. Only for n >= 2 does y | F mean F is reducible.
		if c1 := coeffOf(1); c1 == nil || c1.IsZero() {
			return nil, "the local model has degree < 1"
		}
		return []newtonPointPlace{{p: 0, q: 1, psi: polynomial.NewPolyOverFieldVar("c"), lambda: new(big.Rat), startJ: 0, endJ: 1}}, ""
	}
	var pts []npPoint
	for j := 0; j <= n; j++ {
		c := coeffOf(j)
		if c == nil || c.IsZero() {
			continue
		}
		v, lead, ok := localOrderAndLead(c, xVar)
		if !ok {
			return nil, "a coefficient of the local model is not a rational function over Q"
		}
		pts = append(pts, npPoint{j: j, v: v, lead: lead})
	}
	if len(pts) < 2 || pts[0].j != 0 || pts[len(pts)-1].j != n {
		return nil, "the local model has a zero constant coefficient (reducible) or no leading term"
	}

	// Lower convex hull (Andrew's monotone chain); pts is sorted by j. Collinear points are
	// dropped from the hull and re-collected per segment below.
	hull := make([]npPoint, 0, len(pts))
	for _, p := range pts {
		for len(hull) >= 2 {
			o, b := hull[len(hull)-2], hull[len(hull)-1]
			if (b.j-o.j)*(p.v-o.v)-(b.v-o.v)*(p.j-o.j) > 0 {
				break
			}
			hull = hull[:len(hull)-1]
		}
		hull = append(hull, p)
	}

	var out []newtonPointPlace
	total := 0
	for s := 0; s+1 < len(hull); s++ {
		start, end := hull[s], hull[s+1]
		dj, dv := end.j-start.j, start.v-end.v
		if dj <= 0 {
			return nil, "malformed Newton-polygon segment"
		}
		absDv := dv
		if absDv < 0 {
			absDv = -absDv
		}
		g := gcdInt(dj, absDv)
		if g <= 0 {
			g = dj // dv = 0: the horizontal segment, slope 0/1
		}
		q := dj / g
		p := dv / g
		chi := polynomial.NewPolyOverFieldZero()
		for _, pt := range pts {
			if pt.j < start.j || pt.j > end.j || pt.v*dj != start.v*dj-(pt.j-start.j)*dv {
				continue // not on the segment
			}
			if (pt.j-start.j)%q != 0 {
				return nil, "a segment point off the lattice of the slope"
			}
			chi = chi.Add(polynomial.NewPolyOverFieldMonomial("c", polynomial.NewRationalConst(pt.lead), (pt.j-start.j)/q))
		}
		if chi.Degree() != dj/q {
			return nil, "the residual polynomial has the wrong degree"
		}
		// No separate cost guard: deg chi <= n, and Hess factors the model modulo the same prime
		// (degree n) without one (hessResidueFactors).
		if chi.Degree() >= 2 {
			sq, err := polynomial.Squarefree(chi)
			if err != nil {
				return nil, "squarefree decomposition of a residual polynomial failed"
			}
			for i := 2; i < len(sq); i++ {
				if sq[i] != nil && sq[i].Degree() > 0 {
					return nil, "a residual polynomial has a repeated factor (branches not separated at first order)"
				}
			}
		}
		var factors []*polynomial.PolyOverField
		if chi.Degree() == 1 {
			factors = []*polynomial.PolyOverField{chi}
		} else {
			fs, certified, err := factorUnivariateQCertifiedFn(chi)
			if err != nil {
				return nil, "factoring a residual polynomial failed"
			}
			if !certified {
				return nil, factorizationNotCertifiedReason + " (a residual polynomial at a finite point)"
			}
			factors = fs
		}
		segDeg := 0
		for _, fac := range factors {
			if fac == nil || fac.Degree() < 1 {
				continue // the constant content
			}
			monic, _, err := polynomial.PolyMonic(fac)
			if err != nil || monic == nil {
				return nil, "a residual factor could not be made monic"
			}
			spec := newtonPointPlace{p: p, q: q, psi: monic, startJ: start.j, endJ: end.j}
			if monic.Degree() == 1 {
				c0, ok0 := ratOfPOFCoeff(monic, 0)
				if !ok0 {
					return nil, "a residual factor with a coefficient outside Q"
				}
				lambda := new(big.Rat).Neg(c0)
				if lambda.Sign() == 0 {
					return nil, "a zero residual root (the hull vertex has a nonzero coefficient)"
				}
				spec.lambda = lambda
			}
			segDeg += monic.Degree()
			out = append(out, spec)
			total += q * monic.Degree()
		}
		if segDeg != chi.Degree() {
			return nil, "the residual factorization does not account for the segment"
		}
	}
	if total != n {
		return nil, "sum e_P f_P != n"
	}
	return out, ""
}

// ratNthRootExact returns the rational r with r^k = x (k >= 1), choosing the positive root for
// even k, or ok = false when x is not a k-th power in Q.
func ratNthRootExact(x *big.Rat, k int) (*big.Rat, bool) {
	if x == nil || k < 1 {
		return nil, false
	}
	if k == 1 {
		return new(big.Rat).Set(x), true
	}
	if x.Sign() == 0 {
		return new(big.Rat), true
	}
	neg := x.Sign() < 0
	if neg && k%2 == 0 {
		return nil, false
	}
	root := func(z *big.Int) (*big.Int, bool) {
		z = new(big.Int).Abs(z)
		if z.Sign() == 0 {
			return new(big.Int), true
		}
		// Binary search for floor(z^(1/k)).
		lo, hi := big.NewInt(0), new(big.Int).Lsh(big.NewInt(1), uint(z.BitLen()/k+1))
		one := big.NewInt(1)
		for lo.Cmp(hi) < 0 {
			mid := new(big.Int).Add(lo, hi)
			mid.Add(mid, one)
			mid.Rsh(mid, 1)
			if new(big.Int).Exp(mid, big.NewInt(int64(k)), nil).Cmp(z) <= 0 {
				lo = mid
			} else {
				hi = mid.Sub(mid, one)
			}
		}
		if new(big.Int).Exp(lo, big.NewInt(int64(k)), nil).Cmp(z) != 0 {
			return nil, false
		}
		return lo, true
	}
	rn, ok1 := root(x.Num())
	rd, ok2 := root(x.Denom())
	if !ok1 || !ok2 || rd.Sign() == 0 {
		return nil, false
	}
	out := new(big.Rat).SetFrac(rn, rd)
	if neg {
		out.Neg(out)
	}
	return out, true
}

// ratPowInt returns x^k for any integer k (x != 0 when k < 0).
func ratPowInt(x *big.Rat, k int) *big.Rat {
	if k < 0 {
		return new(big.Rat).Inv(ratPowInt(x, -k))
	}
	out := big.NewRat(1, 1)
	for i := 0; i < k; i++ {
		out.Mul(out, x)
	}
	return out
}

// scaleLocalVar returns r(mu * x) for r in Q(x).
func scaleLocalVar(r *polynomial.RationalFunc, xVar string, mu *big.Rat) (*polynomial.RationalFunc, error) {
	if r == nil || r.IsZero() || mu == nil || mu.Cmp(big.NewRat(1, 1)) == 0 {
		return r, nil
	}
	repl := polynomial.NewRationalFunc(polynomial.NewPolyVar(xVar).Mul(polynomial.NewPolyConst(new(big.Rat).Set(mu))),
		polynomial.NewPolyConst(big.NewRat(1, 1)))
	return substituteRationalWithMap(r, map[string]*polynomial.RationalFunc{xVar: repl})
}

// mapPolyCoeffs applies fn to every coefficient of a polynomial in the extension variable.
func mapPolyCoeffs(p *polynomial.PolyOverField, fn func(*polynomial.RationalFunc) (*polynomial.RationalFunc, error)) (*polynomial.PolyOverField, error) {
	out := polynomial.NewPolyOverFieldZero()
	if p == nil || p.IsZero() {
		return out, nil
	}
	if p.Const != nil && !p.Const.IsZero() {
		c, err := fn(p.Const)
		if err != nil {
			return nil, err
		}
		if c != nil && !c.IsZero() {
			out = out.Add(polynomial.NewPolyOverFieldConst(c))
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, err := fn(t.Coeff)
		if err != nil {
			return nil, err
		}
		if c != nil && !c.IsZero() {
			out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, c, t.Exp))
		}
	}
	return out, nil
}

// buildNewtonPointPlace turns a certified (segment, factor) into a PuiseuxPlace over x = a of
// ext; shifted is F(x + a, y). See REPRESENTATION in the file comment.
func buildNewtonPointPlace(ext *AlgebraicExtension, a *polynomial.RationalFunc, shifted *polynomial.PolyOverField, spec newtonPointPlace) *PuiseuxPlace {
	xVar, yVar := ext.BaseVar, ext.ExtVar
	sp := spec
	place := &PuiseuxPlace{
		BasePoint:     a,
		Ramification:  spec.q,
		IsInfinity:    false,
		Extension:     ext,
		ResidueDegree: spec.residueDegree(),
		newton:        &sp,
	}
	if spec.lambda == nil {
		return place // residue degree > 1: no Q-rational branch
	}
	extend := func(model *polynomial.PolyOverField, series *PuiseuxSeries) *PuiseuxSeries {
		if extended, err := ExtendPuiseux(model, series, xVar, yVar, 2); err == nil && extended != nil {
			return extended
		}
		return series
	}
	exp := spec.slope()
	if c, ok := ratNthRootExact(spec.lambda, spec.q); ok {
		place.PuiseuxBranch = extend(shifted, &PuiseuxSeries{
			Ramification: spec.q,
			InitialExp:   exp,
			Coefficients: []*big.Rat{c},
			NumTerms:     1,
		})
		return place
	}
	// Scaled uniformizer x - a = mu s^q: mu = lambda^u with u p = -1 (mod q), gamma = lambda^k with
	// k = (1 + u p)/q, so gamma^q = lambda * mu^p.
	u := -1
	for cand := 0; cand < spec.q; cand++ {
		if ((cand*spec.p+1)%spec.q+spec.q)%spec.q == 0 {
			u = cand
			break
		}
	}
	if u < 0 {
		return place // unreachable for gcd(p, q) = 1; keep the place without a branch
	}
	k := (1 + u*spec.p) / spec.q
	mu := ratPowInt(spec.lambda, u)
	gamma := ratPowInt(spec.lambda, k)
	if lhs, rhs := ratPowInt(gamma, spec.q), new(big.Rat).Mul(spec.lambda, ratPowInt(mu, spec.p)); lhs.Cmp(rhs) != 0 {
		return place
	}
	localModel, err := mapPolyCoeffs(shifted, func(r *polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
		return scaleLocalVar(r, xVar, mu)
	})
	if err != nil || localModel == nil || localModel.IsZero() {
		return place
	}
	localExt := NewAlgebraicExtension(localModel, xVar, yVar)
	series := extend(localModel, &PuiseuxSeries{
		Ramification: spec.q,
		InitialExp:   exp,
		Coefficients: []*big.Rat{gamma},
		NumTerms:     1,
	})
	place.PuiseuxBranch = series
	place.UniformizerScale = mu
	place.local = &PuiseuxPlace{
		BasePoint:     polynomial.NewRationalZero(),
		PuiseuxBranch: series,
		Ramification:  spec.q,
		Extension:     localExt,
		ResidueDegree: 1,
	}
	return place
}

// matchLegacyBranch returns the index of the unused certified place a historic Puiseux branch
// denotes, or -1 (finite_places_newton.go's puiseuxEnumerationFaithful convention).
func matchLegacyBranch(br *PuiseuxSeries, specs []newtonPointPlace, used []bool) int {
	if br == nil || br.InitialExp == nil || len(br.Coefficients) == 0 || br.Coefficients[0] == nil {
		return -1
	}
	c := br.Coefficients[0]
	for i := range specs {
		if used[i] {
			continue
		}
		sp := &specs[i]
		if sp.lambda == nil {
			continue
		}
		if c.Sign() == 0 {
			// The constant-root path reports a SIMPLE root 0 of F(a, Y) with exponent 0: the
			// segment from (0, v_0) to (1, v_1), whose single place it is.
			if br.InitialExp.Sign() == 0 && br.Ramification == 1 && sp.startJ == 0 && sp.endJ == 1 && sp.q == 1 {
				return i
			}
			continue
		}
		if br.InitialExp.Cmp(sp.slope()) != 0 || br.Ramification != sp.q {
			continue
		}
		if ratPowInt(c, sp.q).Cmp(sp.lambda) == 0 {
			return i
		}
	}
	return -1
}

// newtonPlacesFromLegacy merges the historic branches (kept in order, so existing BranchIdx values
// do not move) with the certified place list: a branch no unused certified place accounts for is
// dropped; certified places no branch denotes are appended.
func newtonPlacesFromLegacy(ext *AlgebraicExtension, a *polynomial.RationalFunc, shifted *polynomial.PolyOverField,
	branches []*PuiseuxSeries, specs []newtonPointPlace) []*PuiseuxPlace {
	used := make([]bool, len(specs))
	var places []*PuiseuxPlace
	for _, br := range branches {
		idx := matchLegacyBranch(br, specs, used)
		if idx < 0 {
			continue
		}
		used[idx] = true
		sp := specs[idx]
		places = append(places, &PuiseuxPlace{
			BasePoint:     a,
			PuiseuxBranch: br,
			Ramification:  br.Ramification,
			IsInfinity:    false,
			Extension:     ext,
			ResidueDegree: 1,
			newton:        &sp,
		})
	}
	for i, sp := range specs {
		if used[i] {
			continue
		}
		places = append(places, buildNewtonPointPlace(ext, a, shifted, sp))
	}
	return places
}

// residueDegreeOrOne is the residue degree f(P | x - a) recorded on a place (1 when unset).
func (p *PuiseuxPlace) residueDegreeOrOne() int {
	if p == nil || p.ResidueDegree < 1 {
		return 1
	}
	return p.ResidueDegree
}

// localizeFunction maps f(x, y) to f(a + mu s, y) on the place's local model (scaled places only).
func (p *PuiseuxPlace) localizeFunction(f *AlgebraicFunction) (*AlgebraicFunction, error) {
	if p == nil || p.local == nil || p.UniformizerScale == nil || f == nil || f.Rep == nil {
		return nil, fmt.Errorf("localizeFunction: not a scaled place")
	}
	aRat, ok := ratFromConstRationalFunc(p.BasePoint)
	if !ok {
		return nil, fmt.Errorf("localizeFunction: non-rational base point")
	}
	xVar := p.Extension.BaseVar
	mu := p.UniformizerScale
	repl := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(xVar).Mul(polynomial.NewPolyConst(new(big.Rat).Set(mu))).Add(polynomial.NewPolyConst(new(big.Rat).Set(aRat))),
		polynomial.NewPolyConst(big.NewRat(1, 1)))
	rep, err := mapPolyCoeffs(f.Rep, func(r *polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
		return substituteRationalWithMap(r, map[string]*polynomial.RationalFunc{xVar: repl})
	})
	if err != nil {
		return nil, err
	}
	return NewAlgebraicFunction(rep, p.local.Extension), nil
}

// exactLocalOrder returns ord_P(g) when it can be read EXACTLY from the place's own branch:
//   - the unique minimum of the term orders q*v_a(c_i) + i*v_P(y) (each term's order is exact, so
//     a unique minimum is the order of the sum), with v_P(y) = q * InitialExp for a nonzero
//     leading coefficient;
//   - on a constant branch (e = 1, InitialExp 0), a nonzero value g(a, b), or the exact order
//     read off the branch series (exactConstantBranchOrder).
//
// ok = false means "not decided here", never a guess.
func (p *PuiseuxPlace) exactLocalOrder(g *AlgebraicFunction) (int, bool) {
	if p == nil || g == nil || g.Rep == nil || g.Rep.IsZero() {
		return 0, false
	}
	if p.PuiseuxBranch == nil {
		return p.horizontalResidueFactorOrder(g)
	}
	if p.local != nil {
		lg, err := p.localizeFunction(g)
		if err != nil {
			return 0, false
		}
		return p.local.exactLocalOrder(lg)
	}
	br := p.PuiseuxBranch
	if br.InitialExp == nil || len(br.Coefficients) == 0 || br.Coefficients[0] == nil {
		return 0, false
	}
	if _, err := ensurePuiseuxPlaceCertified(p, 1); err != nil {
		return 0, false
	}
	q := p.Ramification
	if q < 1 {
		q = 1
	}
	baseVar := p.Extension.BaseVar
	if br.Coefficients[0].Sign() != 0 {
		ordYRat := new(big.Rat).Mul(br.InitialExp, big.NewRat(int64(q), 1))
		if ordYRat.IsInt() {
			ordY := int(ordYRat.Num().Int64())
			const inf = int(^uint(0) >> 2)
			minW, count := inf, 0
			consider := func(c *polynomial.RationalFunc, i int) {
				if c == nil || c.IsZero() {
					return
				}
				w := q*rationalFuncValuationInVar(c, baseVar, p.BasePoint) + i*ordY
				if w < minW {
					minW, count = w, 1
				} else if w == minW {
					count++
				}
			}
			consider(g.Rep.Const, 0)
			for t := g.Rep.Head; t != nil; t = t.Next {
				consider(t.Coeff, t.Exp)
			}
			if count == 1 {
				return minW, true
			}
		}
	}
	if br.InitialExp.Sign() == 0 && q == 1 && p.BasePoint != nil && p.BasePoint.IsConstant() {
		aRat, ok := ratFromConstRationalFunc(p.BasePoint)
		if !ok {
			return 0, false
		}
		if val, ok := evalAlgebraicFunctionAtBranch(g, baseVar, aRat, br.Coefficients[0]); ok && val.Sign() != 0 {
			return 0, true
		}
		if v, ok := p.exactConstantBranchOrder(g, aRat); ok {
			return v, true
		}
	}
	return 0, false
}

// exactValuations returns ord_P(g) for EVERY place of a complete collection over a rational point,
// in BranchIdx order, or an error (a decline, never a guess). Places whose order the branch does
// not decide are completed from the norm, v_{x-a}(N(g)) = sum_{P | x-a} f(P | x-a) ord_P(g), which
// counts every place over the point (the identity the repo's norm checks already rely on,
// normSupportWithinTarget): with exactly one undecided place its order is the remainder divided
// by its residue degree; with none, the identity is checked; with two or more the call declines.
func (c *PuiseuxPlaceCollection) exactValuations(g *AlgebraicFunction) ([]int, error) {
	if err := c.RequireComplete(); err != nil {
		return nil, err
	}
	if g == nil || g.Rep == nil || g.Rep.IsZero() {
		return nil, fmt.Errorf("exactValuations: the zero function has no valuation")
	}
	vals := make([]int, len(c.Places))
	unknown := -1
	nUnknown := 0
	for i, pl := range c.Places {
		if v, ok := pl.exactLocalOrder(g); ok {
			vals[i] = v
			continue
		}
		unknown = i
		nUnknown++
	}
	if nUnknown == 0 {
		return vals, nil
	}
	if nUnknown > 1 {
		return nil, fmt.Errorf("exactValuations: %d places over x=%v have no exact local order", nUnknown, c.BasePoint)
	}
	if len(c.Places) == 0 || c.Places[0] == nil || c.Places[0].Extension == nil {
		return nil, fmt.Errorf("exactValuations: no extension")
	}
	norm, err := g.Norm()
	if err != nil || norm == nil || norm.IsZero() {
		return nil, fmt.Errorf("exactValuations: norm unavailable: %v", err)
	}
	nv := rationalFuncValuationInVar(norm, c.Places[0].Extension.BaseVar, c.BasePoint)
	rest := nv
	for i, pl := range c.Places {
		if i == unknown {
			continue
		}
		rest -= pl.residueDegreeOrOne() * vals[i]
	}
	f := c.Places[unknown].residueDegreeOrOne()
	if rest%f != 0 {
		return nil, fmt.Errorf("exactValuations: the norm remainder %d is not divisible by the residue degree %d", rest, f)
	}
	vals[unknown] = rest / f
	return vals, nil
}

// exactValuationAt is exactValuations for one place: its own branch first, and the whole set (with
// the norm complement) only when the branch does not decide.
func (c *PuiseuxPlaceCollection) exactValuationAt(g *AlgebraicFunction, idx int) (int, error) {
	if c == nil || idx < 0 || idx >= len(c.Places) {
		return 0, fmt.Errorf("exactValuationAt: index %d outside the place list", idx)
	}
	if err := c.RequireComplete(); err != nil {
		return 0, err
	}
	if v, ok := c.Places[idx].exactLocalOrder(g); ok {
		return v, nil
	}
	vals, err := c.exactValuations(g)
	if err != nil {
		return 0, err
	}
	return vals[idx], nil
}

// horizontalResidueFactorOrder returns ord_P(g) at a place of residue degree > 1 that is
// unramified on the horizontal segment, i.e. a SIMPLE irreducible factor psi of F(a, Y) (Kummer,
// Stichtenoth Thm 3.3.7, printed p.86): it is Hess's unramified place over x - a with residue
// factor psi, whose local test v_P(u) >= b (hessUPlace.valuationAtLeast: the numerator modulo the
// Hensel lift of psi modulo (x - a)^(b + s)) decides the order exactly. ok = false when the model
// is not monic over Q[x] or the order exceeds the search cap.
func (p *PuiseuxPlace) horizontalResidueFactorOrder(g *AlgebraicFunction) (int, bool) {
	if p == nil || p.newton == nil || p.newton.p != 0 || p.newton.q != 1 || p.newton.psi == nil ||
		p.Extension == nil || p.BasePoint == nil {
		return 0, false
	}
	aRat, ok := ratFromConstRationalFunc(p.BasePoint)
	if !ok {
		return 0, false
	}
	model, why := hessFiniteModel(p.Extension)
	if model == nil || why != "" {
		return 0, false
	}
	dense, okD := hessPOFToDense(p.newton.psi)
	if !okD || len(dense) < 2 {
		return 0, false
	}
	dense = hzMonic(dense)
	phi := make(hwPoly, len(dense))
	for i := range dense {
		phi[i] = hzConst(dense[i])
	}
	q := hzTrim(hzPoly{new(big.Rat).Neg(aRat), big.NewRat(1, 1)})
	up := &hessUPlace{q: q, phi: phi, fw: model.F}
	elem, okE := hessElemFromAlg(g, p.Extension.BaseVar, model.n)
	if !okE || hzIsZero(elem.den) {
		return 0, false
	}
	s := hzVal(elem.den, q)
	// v_P(g) = v_P(num) - s with num integral at P, so v_P(g) >= -s; num != 0 has a finite order.
	const cap = 64
	for b := -s; b <= cap-s; b++ {
		atLeast, err := up.valuationAtLeast(elem, b+1)
		if err != nil {
			return 0, false
		}
		if !atLeast {
			return b, true
		}
	}
	return 0, false
}
