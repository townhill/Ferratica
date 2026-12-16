package algebraic

// Stage 1 of van Hoeij's integral-basis algorithm: Puiseux expansion of f(x,y) = 0 at a centre
// x = alpha, alpha ALGEBRAIC over K (a root of a monic irreducible k in K[x]), with coefficients
// in an arbitrary exactField, and WITH RAMIFICATION (fractional exponents).
//
// Source: Mark_van_Hoeij/, journal p.363 section 6.3 (the term-at-a-time recurrence this file
// implements), p.358-359 section 3 (the N_i truncation bounds and the pairwise valuations they
// need), and p.361 Theorem 5.1 (uses max_i Int_i, computed here, but the sharp-denominator use of
// it is Stage 2+, not this file).
//
// RELATIONSHIP TO EXISTING CODE.
//   - newton_polygon.go's NewtonPolygon works over *big.Rat coefficients at x = 0 only. This file
//     generalizes the same lower-convex-hull construction to an arbitrary exactField and an
//     arbitrary bivariate polynomial (support points, not a fixed centre), because the Puiseux
//     coefficient field grows (via resExtField) as the recurrence adjoins roots of successive
//     characteristic polynomials.
//   - puiseux.go's PuiseuxExpansion works at x = 0 with *big.Rat coefficients and does not
//     support ramification beyond what its Newton-polygon-edge root finder can factor over Q; it
//     also substitutes the WHOLE truncated series into F at every extension step (evaluatePuiseux),
//     which is exactly the "expression swell" this file's term-at-a-time recurrence must avoid.
//   - finite_branch.go's computeFiniteBranches is the closest existing analogue: exact local
//     expansions over exactField, mirrored here for style (doc comments, "honest decline"
//     convention, ok=false results). It is documented UNRAMIFIED-ONLY (its Hensel step declines
//     when F(rho,Y) is not squarefree). This file lifts exactly that restriction: a repeated root
//     of F(alpha,Y) is resolved by Newton polygon instead of being declined.
//
// SCOPE AND HONEST LIMITS (CLAUDE.md SS4/SS7 — stated here, not silently assumed):
//   - Exact arithmetic throughout: every coefficient is a []*big.Rat exactField element or a
//     *big.Rat exponent; nothing on this path uses float64.
//   - Root-finding of a Newton-polygon characteristic polynomial (or of F(alpha,Y) itself) is
//     implemented for the field towers this codebase actually builds: K = ratField{}, and K
//     extended by ONE further resExtField layer (Trager's classical algorithm for factoring over
//     a simple algebraic extension: eliminate the tower's one generator with a resultant, factor
//     the resulting Q-polynomial, recover the field-irreducible factor as a polynomial gcd over
//     the field -- see vhFactorOverSimpleExt). The resultant elimination is NOT done with the
//     existing polynomial.ResultantPolyMV, which turned out to be unsafe for this: see the doc
//     comment on vhSylvesterResultant for the concrete failure it produces and why a direct
//     Sylvester-matrix determinant sidesteps it. A tower of depth >= 2 (i.e. a field that is
//     *already* a resExtField extension of a resExtField, rather than of ratField) is DECLINED
//     (vhAbsoluteFactor returns ok=false): the recursive, per-level generalization of Trager's
//     algorithm is straightforward in principle but is not implemented in this stage. Every test
//     in puiseux_van_hoeij_test.go stays within this boundary (either the centre is algebraic and
//     the branch is unramified there, or the centre is rational and ramification adjoins one
//     extension).
//   - Within that one-generator case, a further gap is documented in vhFactorOverSimpleExt: when
//     the polynomial being factored has coefficients that already reduce to rationals (no
//     dependence on the extension's generator in its own canonical representation), full
//     factorization over the extension is not attempted in general -- only the case that matters
//     for every test here, and that Trager's machinery would certainly also find: the extension's
//     OWN defining polynomial k dividing the target over Q, which forces the generator itself to
//     be a root. A rational polynomial that splits over the extension for some other reason (no
//     shared root with k) is left un-split; the caller then works with whatever Q-irreducible
//     factor it already has, exactly as if the extension had not been available at all.
//   - A field built via splitFieldAdapter (base K != ratField/resExtField) is also declined, for
//     the same reason (no generator-lifting implemented for it here).
//   - Never a hard-coded edge case, never a wrong-but-plausible answer: every failure path
//     returns ok=false rather than guessing.

import (
	"math/big"
	"sort"

	"ferratica/polynomial"
)

// ---------------------------------------------------------------------------------------------
// Exact (untruncated) polynomial arithmetic over an exactField, dense, index = power.
// ---------------------------------------------------------------------------------------------

// vhPolyTrim drops trailing zero coefficients (highest-degree end).
func vhPolyTrim(f exactField, p fSeries) fSeries {
	n := len(p)
	for n > 0 && (p[n-1] == nil || f.IsZero(p[n-1])) {
		n--
	}
	return p[:n]
}

// vhPolyDeg returns the degree, or -1 for the zero polynomial.
func vhPolyDeg(f exactField, p fSeries) int {
	p = vhPolyTrim(f, p)
	return len(p) - 1
}

func vhPolyAdd(f exactField, a, b fSeries) fSeries {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	return vhPolyTrim(f, seriesAddF(f, a, b, n))
}

func vhPolyScale(f exactField, a fSeries, s []*big.Rat) (fSeries, bool) {
	out := seriesZeroF(f, len(a))
	for i, c := range a {
		if c == nil {
			continue
		}
		v, ok := f.Mul(c, s)
		if !ok {
			return nil, false
		}
		out[i] = v
	}
	return vhPolyTrim(f, out), true
}

// vhPolyDivMod computes a = q*b + r over the field f, with deg(r) < deg(b). ok=false only on a
// genuine field-arithmetic failure (b's leading coefficient not invertible, which cannot happen
// for a nonzero field element, or a Mul failure propagated from the field).
func vhPolyDivMod(f exactField, a, b fSeries) (q, r fSeries, ok bool) {
	b = vhPolyTrim(f, b)
	degB := len(b) - 1
	if degB < 0 {
		return nil, nil, false
	}
	lcInv, invOk := f.Inv(b[degB])
	if !invOk {
		return nil, nil, false
	}
	rem := vhPolyTrim(f, a)
	qcoefs := fSeries{}
	for len(rem)-1 >= degB {
		degR := len(rem) - 1
		factor, mOk := f.Mul(rem[degR], lcInv)
		if !mOk {
			return nil, nil, false
		}
		shift := degR - degB
		for len(qcoefs) <= shift {
			qcoefs = append(qcoefs, f.Zero())
		}
		qcoefs[shift] = factor
		sub := seriesZeroF(f, degR+1)
		for i, bc := range b {
			if bc == nil {
				continue
			}
			v, mOk2 := f.Mul(bc, factor)
			if !mOk2 {
				return nil, nil, false
			}
			sub[i+shift] = v
		}
		rem = vhPolyTrim(f, seriesSubF(f, rem, sub, degR+1))
	}
	return vhPolyTrim(f, qcoefs), rem, true
}

func vhPolyMonic(f exactField, a fSeries) (fSeries, bool) {
	a = vhPolyTrim(f, a)
	if len(a) == 0 {
		return a, true
	}
	inv, ok := f.Inv(a[len(a)-1])
	if !ok {
		return nil, false
	}
	return vhPolyScale(f, a, inv)
}

func vhPolyGCD(f exactField, a, b fSeries) (fSeries, bool) {
	a = vhPolyTrim(f, a)
	b = vhPolyTrim(f, b)
	for len(b) > 0 {
		_, r, ok := vhPolyDivMod(f, a, b)
		if !ok {
			return nil, false
		}
		a, b = b, r
	}
	return a, true
}

func vhAllZero(f exactField, p fSeries) bool {
	for _, c := range p {
		if c != nil && !f.IsZero(c) {
			return false
		}
	}
	return true
}

// vhOrderOfVanishing returns the smallest index with a nonzero coefficient, or -1 if `p` is
// identically zero (within the computed window).
func vhOrderOfVanishing(f exactField, p fSeries) int {
	for i, c := range p {
		if c != nil && !f.IsZero(c) {
			return i
		}
	}
	return -1
}

// ---------------------------------------------------------------------------------------------
// resExtField embedding.
// ---------------------------------------------------------------------------------------------

// embedIntoResExt lifts an element of `ext`'s base field into ext, placing it as the coefficient
// of c^0 (the constant block). This is the general version of resExtField.FromRat: FromRat only
// embeds a scalar of the PRIME field, whereas the Puiseux recurrence must embed arbitrary base
// field elements (e.g. K itself, or an already-extended residue field) as the recurrence adjoins
// further generators.
func embedIntoResExt(ext *resExtField, v []*big.Rat) []*big.Rat {
	out := ext.Zero()
	if v != nil {
		ext.setBlock(out, 0, v)
	}
	return out
}

// ---------------------------------------------------------------------------------------------
// Bivariate polynomial H(s, Z) = sum_j H[j](s) Z^j, coefficients over an exactField.
// ---------------------------------------------------------------------------------------------

type biPoly []fSeries

// biPolyChiAtZero extracts H(0, Z) as a polynomial in Z (index j = coefficient of s^0 in H[j]).
func biPolyChiAtZero(f exactField, h biPoly) fSeries {
	out := seriesZeroF(f, len(h))
	for j, cj := range h {
		if len(cj) > 0 && cj[0] != nil {
			out[j] = cj[0]
		}
	}
	return out
}

// biPolyShiftZ computes H(s, c + Z') as a polynomial in Z', over field f.
func biPolyShiftZ(f exactField, h biPoly, c []*big.Rat) (biPoly, bool) {
	n := len(h)
	if n == 0 {
		return biPoly{}, true
	}
	cPow := make([][]*big.Rat, n)
	cPow[0] = f.One()
	for i := 1; i < n; i++ {
		p, ok := f.Mul(cPow[i-1], c)
		if !ok {
			return nil, false
		}
		cPow[i] = p
	}
	out := make(biPoly, n)
	for k := range out {
		out[k] = fSeries{}
	}
	for j := 0; j < n; j++ {
		hj := h[j]
		if len(hj) == 0 {
			continue
		}
		for k := 0; k <= j; k++ {
			binom := new(big.Rat).SetInt(binomialInt(j, k))
			scalar, ok := f.Mul(cPow[j-k], f.FromRat(binom))
			if !ok {
				return nil, false
			}
			term, ok := vhPolyScale(f, hj, scalar)
			if !ok {
				return nil, false
			}
			out[k] = vhPolyAdd(f, out[k], term)
		}
	}
	return out, true
}

// biPolyPrescaleByZPower computes H(s, s^k * Z') as a polynomial in Z' (each H[j] gets shifted up
// by k*j powers of s, i.e. multiplied by s^{k*j}).
func biPolyPrescaleByZPower(f exactField, h biPoly, k int) biPoly {
	out := make(biPoly, len(h))
	for j, cj := range h {
		if k == 0 || len(cj) == 0 {
			out[j] = cj
			continue
		}
		shift := k * j
		nc := seriesZeroF(f, len(cj)+shift)
		for i, c := range cj {
			if c != nil {
				nc[i+shift] = c
			}
		}
		out[j] = nc
	}
	return out
}

// biPolyRescaleS computes H(s_new^q, Z) given H(s_old, Z), i.e. s_old = s_new^q: every s-exponent
// gets multiplied by q.
func biPolyRescaleS(f exactField, h biPoly, q int) biPoly {
	out := make(biPoly, len(h))
	for j, cj := range h {
		if len(cj) == 0 {
			out[j] = fSeries{}
			continue
		}
		nc := seriesZeroF(f, (len(cj)-1)*q+1)
		for i, c := range cj {
			if c != nil {
				nc[i*q] = c
			}
		}
		out[j] = nc
	}
	return out
}

// biPolyLiftField embeds h's coefficients (currently in `oldField`) into `newField`. newField
// must be either oldField itself (identity), or a *resExtField whose base is oldField.
func biPolyLiftField(oldField, newField exactField, h biPoly) (biPoly, bool) {
	if oldField == newField {
		return h, true
	}
	ext, ok := newField.(*resExtField)
	if !ok || ext.base != oldField {
		return nil, false
	}
	out := make(biPoly, len(h))
	for j, cj := range h {
		nc := make(fSeries, len(cj))
		for i, c := range cj {
			nc[i] = embedIntoResExt(ext, c)
		}
		out[j] = nc
	}
	return out, true
}

// biPolyShiftX computes F(alpha + s, Y) given F's y^j coefficients a_j(x) (coeffsX[j], low to
// high in K, embedded into `field`), via exact binomial expansion. This is the ONE per-centre,
// bounded-size substitution the algorithm performs on the ORIGINAL polynomial; everything after
// this point works on the small, already-reduced `biPoly`, never on the original coefficients
// again (that is what avoids the expression swell section 6.3 warns about).
func biPolyShiftX(field exactField, coeffsX biPoly, alpha []*big.Rat) (biPoly, bool) {
	maxDeg := -1
	for _, cj := range coeffsX {
		if len(cj)-1 > maxDeg {
			maxDeg = len(cj) - 1
		}
	}
	if maxDeg < 0 {
		maxDeg = 0
	}
	alphaPow := make([][]*big.Rat, maxDeg+1)
	alphaPow[0] = field.One()
	for i := 1; i <= maxDeg; i++ {
		p, ok := field.Mul(alphaPow[i-1], alpha)
		if !ok {
			return nil, false
		}
		alphaPow[i] = p
	}
	out := make(biPoly, len(coeffsX))
	for j, cj := range coeffsX {
		deg := len(cj) - 1
		if deg < 0 {
			out[j] = fSeries{}
			continue
		}
		acc := seriesZeroF(field, deg+1)
		for k, c := range cj {
			if c == nil || field.IsZero(c) {
				continue
			}
			for i := 0; i <= k; i++ {
				binom := new(big.Rat).SetInt(binomialInt(k, i))
				scalar, ok := field.Mul(c, field.FromRat(binom))
				if !ok {
					return nil, false
				}
				term, ok2 := field.Mul(scalar, alphaPow[k-i])
				if !ok2 {
					return nil, false
				}
				acc[i] = field.Add(acc[i], term)
			}
		}
		out[j] = vhPolyTrim(field, acc)
	}
	return out, true
}

// ---------------------------------------------------------------------------------------------
// Newton polygon over an arbitrary exactField (requirement (a)).
// ---------------------------------------------------------------------------------------------

type vhPoint struct{ I, J int }

type vhEdge struct{ P0, P1 vhPoint } // P0.J > P1.J, P0.I < P1.I

func vhSupportPoints(field exactField, h biPoly, maxJ int) []vhPoint {
	var pts []vhPoint
	for j, cj := range h {
		if j > maxJ {
			continue
		}
		for i, c := range cj {
			if c != nil && !field.IsZero(c) {
				pts = append(pts, vhPoint{I: i, J: j})
			}
		}
	}
	return pts
}

func vhLowerHull(pts []vhPoint) []vhPoint {
	if len(pts) <= 1 {
		return pts
	}
	pts = append([]vhPoint(nil), pts...)
	sort.Slice(pts, func(a, b int) bool {
		if pts[a].I != pts[b].I {
			return pts[a].I < pts[b].I
		}
		return pts[a].J < pts[b].J
	})
	cross := func(O, A, B vhPoint) int {
		return (A.I-O.I)*(B.J-O.J) - (A.J-O.J)*(B.I-O.I)
	}
	var lower []vhPoint
	for _, p := range pts {
		for len(lower) >= 2 && cross(lower[len(lower)-2], lower[len(lower)-1], p) <= 0 {
			lower = lower[:len(lower)-1]
		}
		lower = append(lower, p)
	}
	return lower
}

// vhNewtonEdgesUpToJ computes the Newton polygon of h restricted to Z-degree <= maxJ and returns
// its negative-slope edges (in hull order). ok=false when there are fewer than two support
// points, or no negative-slope edge at all.
func vhNewtonEdgesUpToJ(field exactField, h biPoly, maxJ int) ([]vhEdge, bool) {
	pts := vhSupportPoints(field, h, maxJ)
	if len(pts) < 2 {
		return nil, false
	}
	hull := vhLowerHull(pts)
	var edges []vhEdge
	for i := 0; i+1 < len(hull); i++ {
		a, b := hull[i], hull[i+1]
		if b.J < a.J {
			edges = append(edges, vhEdge{P0: a, P1: b})
		}
	}
	if len(edges) == 0 {
		return nil, false
	}
	return edges, true
}

// vhEdgeCharPoly returns the REDUCED characteristic polynomial of edge e (i.e. with the trivial
// C^{J1} factor divided out, so its constant term is nonzero -- see the doc comment on
// vhResolveMultiplicity for why that division is exact and meaningful) and the reduced Puiseux
// exponent increment q = qNum/qDen contributed by this edge.
func vhEdgeCharPoly(field exactField, h biPoly, e vhEdge) (reducedChar fSeries, qNum, qDen int, ok bool) {
	dI := e.P1.I - e.P0.I
	dJ := e.P0.J - e.P1.J
	if dI <= 0 || dJ <= 0 {
		return nil, 0, 0, false
	}
	g := gcdInt(dI, dJ)
	qNum, qDen = dI/g, dJ/g
	minJ, maxJ := e.P1.J, e.P0.J
	coeffs := seriesZeroF(field, maxJ-minJ+1)
	for j := minJ; j <= maxJ; j++ {
		if j >= len(h) {
			continue
		}
		cj := h[j]
		num := (e.P0.J - j) * dI
		if num%dJ != 0 {
			continue
		}
		i := e.P0.I + num/dJ
		if i < 0 || i >= len(cj) {
			continue
		}
		c := cj[i]
		if c != nil && !field.IsZero(c) {
			coeffs[j-minJ] = c
		}
	}
	coeffs = vhPolyTrim(field, coeffs)
	if len(coeffs) == 0 {
		return nil, 0, 0, false
	}
	return coeffs, qNum, qDen, true
}

// VHNewtonPolygonEdge is the public, directly-testable form of one Newton-polygon edge.
type VHNewtonPolygonEdge struct {
	I0, J0, I1, J1 int
	ExpNum, ExpDen int // Puiseux exponent contributed by this edge = ExpNum/ExpDen (reduced, > 0)
}

// VHNewtonPolygonEdges computes the Newton-polygon edges of sum_j coeffs[j](s) Z^j over `field`,
// restricted to Z-degree <= maxJ. This is requirement (a) exposed directly for testing, over the
// same representation the recurrence itself uses.
func VHNewtonPolygonEdges(field exactField, coeffs []fSeries, maxJ int) ([]VHNewtonPolygonEdge, bool) {
	edges, ok := vhNewtonEdgesUpToJ(field, biPoly(coeffs), maxJ)
	if !ok {
		return nil, false
	}
	out := make([]VHNewtonPolygonEdge, len(edges))
	for i, e := range edges {
		_, qn, qd, ok := vhEdgeCharPoly(field, biPoly(coeffs), e)
		if !ok {
			return nil, false
		}
		out[i] = VHNewtonPolygonEdge{I0: e.P0.I, J0: e.P0.J, I1: e.P1.I, J1: e.P1.J, ExpNum: qn, ExpDen: qd}
	}
	return out, true
}

// ---------------------------------------------------------------------------------------------
// Root/factor finding with multiplicity (requirement (c) and the field-extension machinery it
// needs).
// ---------------------------------------------------------------------------------------------

// vhOrbit is one Galois orbit of roots of a polynomial over `field`: an extension of `field`
// (itself, when the root already lies in `field`) together with the canonical root and its
// multiplicity in the original polynomial.
type vhOrbit struct {
	Field exactField
	Root  []*big.Rat
	Deg   int // [Field : field]
	Mult  int
}

// vhRootsWithMultiplicity factors `poly` (coefficients in `field`, degree >= 1) into its
// irreducible-over-field factors with multiplicities, adjoining one new algebraic extension of
// `field` per non-linear factor. ok=false is an honest decline -- see vhAbsoluteFactor's doc
// comment for exactly which fields/depths are supported.
func vhRootsWithMultiplicity(field exactField, poly fSeries) ([]vhOrbit, bool) {
	poly = vhPolyTrim(field, poly)
	if vhPolyDeg(field, poly) < 0 {
		return nil, false
	}
	var orbits []vhOrbit
	mult0 := 0
	for len(poly) > 0 && field.IsZero(poly[0]) {
		mult0++
		poly = poly[1:]
	}
	if mult0 > 0 {
		orbits = append(orbits, vhOrbit{Field: field, Root: field.Zero(), Deg: 1, Mult: mult0})
	}
	poly = vhPolyTrim(field, poly)
	for vhPolyDeg(field, poly) > 0 {
		factor, ok := vhAbsoluteFactor(field, poly)
		if !ok {
			return nil, false
		}
		factor, ok = vhPolyMonic(field, factor)
		if !ok || vhPolyDeg(field, factor) < 1 {
			return nil, false
		}
		mult := 0
		cur := poly
		for vhPolyDeg(field, cur) >= vhPolyDeg(field, factor) {
			q, r, dOk := vhPolyDivMod(field, cur, factor)
			if !dOk {
				return nil, false
			}
			if !vhAllZero(field, r) {
				break
			}
			cur = q
			mult++
		}
		if mult == 0 {
			return nil, false
		}
		fdeg := vhPolyDeg(field, factor)
		var root []*big.Rat
		var newField exactField
		if fdeg == 1 {
			inv, iok := field.Inv(factor[1])
			if !iok {
				return nil, false
			}
			neg := field.Sub(field.Zero(), factor[0])
			r0, mOk := field.Mul(neg, inv)
			if !mOk {
				return nil, false
			}
			root, newField = r0, field
		} else {
			ext, eok := newResExtField(field, factor)
			if !eok {
				return nil, false
			}
			root, newField = ext.gen(), ext
		}
		orbits = append(orbits, vhOrbit{Field: newField, Root: root, Deg: fdeg, Mult: mult})
		poly = vhPolyTrim(field, cur)
	}
	return orbits, true
}

// vhAbsoluteFactor returns ONE field-irreducible factor of `poly` (degree >= 1, nonzero constant
// term) via Trager's classical algorithm for factoring over a simple algebraic extension: lift to
// Q by eliminating the extension's generator with a resultant, factor the resulting Q-polynomial,
// and recover the field-irreducible factor as a polynomial gcd over `field`. See the file-level
// doc comment for exactly which field shapes this supports (depth 0 and 1 over ratField; anything
// deeper declines).
func vhAbsoluteFactor(field exactField, poly fSeries) (fSeries, bool) {
	switch fld := field.(type) {
	case ratField:
		return vhFactorOverQ(poly)
	case *resExtField:
		if _, isRat := fld.base.(ratField); !isRat {
			return nil, false // depth >= 2: declined, see file-level doc comment
		}
		return vhFactorOverSimpleExt(fld, poly)
	default:
		return nil, false
	}
}

// vhFactorOverQ factors poly (a ratField polynomial) over Q and returns one non-constant factor.
func vhFactorOverQ(poly fSeries) (fSeries, bool) {
	pof := polynomial.NewPolyOverFieldZero()
	deg := vhPolyDeg(ratField{}, poly)
	if deg < 1 {
		return nil, false
	}
	for i, c := range poly {
		if c == nil || c[0].Sign() == 0 {
			continue
		}
		pof = pof.Add(polynomial.NewPolyOverFieldMonomial("zc", polynomial.NewRationalConst(c[0]), i))
	}
	factors, err := polynomial.FactorUnivariateQ(pof)
	if err != nil || len(factors) == 0 {
		return nil, false
	}
	for _, fac := range factors {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		fc, ok := polyOverFieldToQCoeffs(fac)
		if ok {
			return fc, true
		}
	}
	return nil, false
}

// polyOverFieldToQCoeffs extracts a ratField-style coefficient list from a PolyOverField all of
// whose coefficients are genuine rational constants.
func polyOverFieldToQCoeffs(p *polynomial.PolyOverField) (fSeries, bool) {
	if p == nil {
		return nil, false
	}
	deg := p.Degree()
	out := make(fSeries, deg+1)
	for i := range out {
		out[i] = ratField{}.Zero()
	}
	getC := func(rf *polynomial.RationalFunc) (*big.Rat, bool) {
		if rf == nil || rf.IsZero() {
			return big.NewRat(0, 1), true
		}
		if rf.Num == nil || rf.Den == nil || !rf.Num.IsConstant() || !rf.Den.IsConstant() {
			return nil, false
		}
		if rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
			return nil, false
		}
		num := big.NewRat(0, 1)
		if rf.Num.Const != nil {
			num = rf.Num.Const
		}
		return new(big.Rat).Quo(num, rf.Den.Const), true
	}
	if p.Const != nil {
		c, ok := getC(p.Const)
		if !ok {
			return nil, false
		}
		out[0] = []*big.Rat{c}
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		c, ok := getC(t.Coeff)
		if !ok {
			return nil, false
		}
		out[t.Exp] = []*big.Rat{c}
	}
	return out, true
}

// vhFactorOverSimpleExt implements Trager's algorithm for field = base[a]/(k), base = ratField.
// vhPolyMVCoeffsByVar reads off p's coefficients as a polynomial in `v`, WITHOUT using
// PolyMV.Degree()/LeadingCoeff() (which assume p.Var itself already equals v -- see the doc
// comment on vhSylvesterResultant for why that assumption breaks down here). Index i of the
// result is the coefficient of v^i; if p does not contain v at all, p is itself the (only)
// coefficient, at index 0.
func vhPolyMVCoeffsByVar(p *polynomial.PolyMV, v string) []*polynomial.PolyMV {
	if p == nil || p.IsZero() {
		return []*polynomial.PolyMV{polynomial.NewPolyZero()}
	}
	if p.Var != v {
		return []*polynomial.PolyMV{p}
	}
	maxExp := 0
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp > maxExp {
			maxExp = t.Exp
		}
	}
	out := make([]*polynomial.PolyMV, maxExp+1)
	for i := range out {
		out[i] = polynomial.NewPolyZero()
	}
	// p.Var == v (non-empty) implies p.Const == nil by PolyMV's own invariant (Const is only
	// set on the canonical Var == "" constant representation); any Exp == 0 coefficient shows
	// up as an ordinary Head term below.
	for t := p.Head; t != nil; t = t.Next {
		out[t.Exp] = t.Coeff
	}
	return out
}

// vhPolyMVDet computes the determinant of a square matrix of PolyMV entries by cofactor
// expansion. Only used on the tiny (deg(k)+deg(p)) Sylvester matrices vhSylvesterResultant
// builds, so the factorial cost is immaterial -- correctness, not performance, is what matters
// here (CLAUDE.md SS3), and cofactor expansion needs only Add/Sub/Mul, never division, which a
// polynomial ring does not generally have.
func vhPolyMVDet(m [][]*polynomial.PolyMV) *polynomial.PolyMV {
	n := len(m)
	if n == 0 {
		return polynomial.NewPolyConst(big.NewRat(1, 1))
	}
	if n == 1 {
		return m[0][0]
	}
	det := polynomial.NewPolyZero()
	for j := 0; j < n; j++ {
		if m[0][j] == nil || m[0][j].IsZero() {
			continue
		}
		minor := make([][]*polynomial.PolyMV, n-1)
		for i := 1; i < n; i++ {
			row := make([]*polynomial.PolyMV, 0, n-1)
			for k := 0; k < n; k++ {
				if k == j {
					continue
				}
				row = append(row, m[i][k])
			}
			minor[i-1] = row
		}
		term := m[0][j].Mul(vhPolyMVDet(minor))
		if j%2 == 1 {
			term = term.Neg()
		}
		det = det.Add(term)
	}
	return det
}

// vhSylvesterResultant computes Res_a(f, g) via the classical Sylvester-matrix determinant,
// where f = kCoeffs (a polynomial in "a" with pure-Q coefficients, f[i] = coefficient of a^i) and
// g = pCoeffs (a polynomial in "a" whose coefficients may themselves be nontrivial polynomials in
// a SEPARATE variable "zc" -- exactly resExtField's Puiseux-coefficient-field use case). The
// result is a PolyMV containing no "a" at all.
//
// WHY NOT polynomial.ResultantPolyMV: that function's subresultant-PRS path calls PseudoRem,
// Degree and LeadingCoeff, all of which read p.Var/p.Head directly and implicitly assume BOTH
// operands (and every intermediate remainder) share the SAME outer variable. That holds for this
// codebase's other uses (a single algebraic number's Rep and MinimalPoly, both genuinely
// univariate over Q) but not here: once "a" is eliminated, the remaining "zc" content makes the
// operands' outer variables diverge mid-algorithm, and PseudoRem's own safety net
// ("if rem.Var != b.Var { break }") then silently returns an unreduced, WRONG remainder rather
// than erroring -- confirmed by a direct trace: it collapsed Res_a(a^2-2, a+zc), which must equal
// zc^2-2, down to the constant 1. The Sylvester determinant sidesteps this entirely: it never
// compares p.Var between operands, only ever calling Add/Sub/Mul, which route through the fully
// generic dense multivariate representation (see arithmetic.go) and are exact regardless of which
// variables appear where.
func vhSylvesterResultant(kCoeffs, pCoeffs []*polynomial.PolyMV) *polynomial.PolyMV {
	m := len(kCoeffs) - 1 // deg(k) in "a"
	n := len(pCoeffs) - 1 // deg(p) in "a"
	if m < 1 || n < 0 {
		return nil
	}
	size := m + n
	zero := polynomial.NewPolyZero()
	mat := make([][]*polynomial.PolyMV, size)
	for i := range mat {
		mat[i] = make([]*polynomial.PolyMV, size)
		for j := range mat[i] {
			mat[i][j] = zero
		}
	}
	for r := 0; r < n; r++ {
		for i := 0; i <= m; i++ {
			mat[r][r+i] = kCoeffs[m-i]
		}
	}
	for r := 0; r < m; r++ {
		for i := 0; i <= n; i++ {
			mat[n+r][r+i] = pCoeffs[n-i]
		}
	}
	return vhPolyMVDet(mat)
}

func vhFactorOverSimpleExt(fld *resExtField, poly fSeries) (fSeries, bool) {
	kPoly := polynomial.NewPolyZero()
	for j, c := range fld.pi {
		if c == nil || c[0].Sign() == 0 {
			continue
		}
		if j == 0 {
			kPoly = kPoly.Add(polynomial.NewPolyConst(c[0]))
		} else {
			kPoly = kPoly.Add(&polynomial.PolyMV{Var: "a", Head: &polynomial.TermMV{Coeff: polynomial.NewPolyConst(c[0]), Exp: j}})
		}
	}
	pPoly := polynomial.NewPolyZero()
	dependsOnA := false
	for m, elem := range poly {
		if elem == nil {
			continue
		}
		aPoly := polynomial.NewPolyZero()
		for l := 0; l < fld.deg; l++ {
			b := fld.block(elem, l)
			if fld.base.IsZero(b) {
				continue
			}
			bv := b[0]
			if l == 0 {
				aPoly = aPoly.Add(polynomial.NewPolyConst(bv))
			} else {
				dependsOnA = true
				aPoly = aPoly.Add(&polynomial.PolyMV{Var: "a", Head: &polynomial.TermMV{Coeff: polynomial.NewPolyConst(bv), Exp: l}})
			}
		}
		if aPoly.IsZero() {
			continue
		}
		if m == 0 {
			pPoly = pPoly.Add(aPoly)
		} else {
			pPoly = pPoly.Add(&polynomial.PolyMV{Var: "zc", Head: &polynomial.TermMV{Coeff: aPoly, Exp: m}})
		}
	}
	if kPoly.IsZero() || pPoly.IsZero() {
		return nil, false
	}
	var qFactors []*polynomial.PolyOverField
	if !dependsOnA {
		// poly's coefficients are all already rational. This needs care, NOT the naive shortcut
		// of just factoring poly over Q and calling the result field-irreducible: a rational
		// polynomial (e.g. C^2-2) can be Q-irreducible yet SPLIT over fld (e.g. fld = Q(sqrt2),
		// where C^2-2 = (C-a)(C+a) using fld's own generator). The general test for that needs
		// full number-field factorization machinery this stage does not implement (see the
		// file-level doc comment); but the one case that machinery would certainly find --
		// fld's OWN defining polynomial k dividing poly over Q, which forces poly(a) = 0 exactly,
		// since poly = k*q implies poly(a) = k(a)*q(a) = 0*q(a) -- is cheap and exact to detect
		// directly: because k is irreducible, gcd_Q(poly, k) is either trivial or all of k.
		qc := make(fSeries, len(poly))
		for i, elem := range poly {
			if elem == nil {
				qc[i] = ratField{}.Zero()
				continue
			}
			qc[i] = []*big.Rat{new(big.Rat).Set(fld.block(elem, 0)[0])}
		}
		kAsQ := make(fSeries, len(fld.pi))
		for i, c := range fld.pi {
			kAsQ[i] = []*big.Rat{new(big.Rat).Set(c[0])}
		}
		g, gok := vhPolyGCD(ratField{}, qc, kAsQ)
		if gok {
			g, gok = vhPolyMonic(ratField{}, g)
		}
		if gok && vhPolyDeg(ratField{}, g) == vhPolyDeg(ratField{}, kAsQ) {
			// k | poly over Q: fld's own generator is a root of poly, giving the linear factor
			// (C - a) directly, without any further extension.
			return fSeries{fld.Sub(fld.Zero(), fld.gen()), fld.One()}, true
		}
		pof := polynomial.NewPolyOverFieldZero()
		for i, c := range qc {
			if c[0].Sign() == 0 {
				continue
			}
			pof = pof.Add(polynomial.NewPolyOverFieldMonomial("zc", polynomial.NewRationalConst(c[0]), i))
		}
		var err error
		qFactors, err = polynomial.FactorUnivariateQ(pof)
		if err != nil || len(qFactors) == 0 {
			return nil, false
		}
	} else {
		// Eliminate "a" via the Sylvester-matrix determinant, NOT polynomial.ResultantPolyMV:
		// that function's subresultant-PRS implementation calls PseudoRem/Degree assuming the
		// two operands share one canonical "outer" variable, which fails silently (returning a
		// WRONG, degree-collapsed answer) once eliminating "a" leaves genuine "zc" content
		// behind -- exactly this call's situation. The Sylvester determinant only ever calls
		// Add/Sub/Mul (fully generic multivariate, verified via the direct dense representation),
		// so it has no such assumption to violate.
		kCoeffs := vhPolyMVCoeffsByVar(kPoly, "a")
		pCoeffs := vhPolyMVCoeffsByVar(pPoly, "a")
		if len(kCoeffs) < 2 || len(pCoeffs) < 1 {
			return nil, false
		}
		R := vhSylvesterResultant(kCoeffs, pCoeffs)
		if R == nil || R.IsZero() {
			return nil, false
		}
		Rof, err := polynomial.PolyMVToPolyOverFieldByVar(R, "zc")
		if err != nil {
			return nil, false
		}
		qFactors, err = polynomial.FactorUnivariateQ(Rof)
		if err != nil || len(qFactors) == 0 {
			return nil, false
		}
	}
	for _, qf := range qFactors {
		if qf == nil || qf.Degree() < 1 {
			continue
		}
		qc, ok := polyOverFieldToQCoeffs(qf)
		if !ok {
			continue
		}
		embedded := make(fSeries, len(qc))
		for i, c := range qc {
			embedded[i] = fld.FromRat(c[0])
		}
		g, gok := vhPolyGCD(fld, poly, embedded)
		if !gok {
			continue
		}
		g, gok = vhPolyMonic(fld, g)
		if !gok {
			continue
		}
		if vhPolyDeg(fld, g) >= 1 {
			return g, true
		}
	}
	return nil, false
}

// ---------------------------------------------------------------------------------------------
// The term-at-a-time recurrence (requirement (b)): state, resolution, and linear continuation.
// ---------------------------------------------------------------------------------------------

// vhState is one node of the branch tree: Y = (partial sum encoded by sExp/coeffs) + s^{...}*Z,
// x - alpha = s^ram, and h is F evaluated at that substitution, reorganized as a polynomial in
// (s, Z) over `field`. Every transition from one state to the next touches only `h` (a small,
// already-reduced object) -- never the original defining polynomial -- which is what implements
// section 6.3's "substitute r_k x^{e_k-e_{k-1}} + r_{k-1} for r_{k-1} in the PREVIOUS f(r)" and
// avoids ever forming the full substitution of the whole accumulated sum into f.
type vhState struct {
	field  exactField
	ram    int
	h      biPoly
	sExp   []int
	coeffs [][]*big.Rat
}

// vhShiftByLeadingTerm performs Y_remaining = root*s_new^{qNum} + s_new^{qNum}*Z_new, where
// s_old = s_new^{qDen} (qDen may be 1, i.e. no new ramification). `root` must already be an
// element of `newField`. This is the single primitive both the top-level root-finding step and
// every subsequent term-at-a-time step reduce to (qNum=0,qDen=1 for the very first, constant
// term; qNum=1,qDen=1 for an ordinary unramified continuation step; qNum/qDen from a Newton
// polygon edge otherwise).
func vhShiftByLeadingTerm(state vhState, qNum, qDen int, newField exactField, root []*big.Rat) (vhState, bool) {
	newRam := state.ram * qDen
	newSExp := make([]int, len(state.sExp)+1)
	for i, e := range state.sExp {
		newSExp[i] = e * qDen
	}
	// The new term's ABSOLUTE s-exponent is qNum measured from where the previous term left off
	// (rescaled by qDen), not qNum in isolation: e.g. after r_0 (exp 0) and r_1 (exp 3, qNum=3),
	// the next term found via a qNum=1 step belongs at exponent 3+1=4, not 1.
	prevLast := 0
	if len(state.sExp) > 0 {
		prevLast = newSExp[len(state.sExp)-1]
	}
	newSExp[len(state.sExp)] = prevLast + qNum

	h2, ok := biPolyLiftField(state.field, newField, state.h)
	if !ok {
		return vhState{}, false
	}
	h3 := h2
	if qDen != 1 {
		h3 = biPolyRescaleS(newField, h2, qDen)
	}
	h4 := biPolyPrescaleByZPower(newField, h3, qNum)
	h5, ok := biPolyShiftZ(newField, h4, root)
	if !ok {
		return vhState{}, false
	}

	newCoeffs := make([][]*big.Rat, len(state.coeffs)+1)
	for i, c := range state.coeffs {
		if newField == state.field {
			newCoeffs[i] = c
		} else {
			ext := newField.(*resExtField)
			newCoeffs[i] = embedIntoResExt(ext, c)
		}
	}
	newCoeffs[len(state.coeffs)] = root

	return vhState{field: newField, ram: newRam, h: h5, sExp: newSExp, coeffs: newCoeffs}, true
}

// vhStripCommonSFactor divides every Z-power slice of h by the largest common power of s they
// all share, s^m (m = the minimum, over slices with SOME nonzero coefficient, of that slice's own
// order of vanishing in s; a slice that is identically zero imposes no constraint and is
// skipped). This is an EXACT, meaning-preserving simplification -- H(s,Z) = 0 and
// H(s,Z)/s^m = 0 have the same roots for s != 0, hence the same formal power series solution near
// s = 0 -- and it is essential, not cosmetic: after several vhShiftByLeadingTerm steps, EVERY
// Z-power slice can carry a spurious common factor of s (each Z'^j slice of a
// biPolyPrescaleByZPower(k>0) step is divisible by s^{k*j}), which otherwise makes H(0, Z) look
// identically zero even when the true equation for the next coefficient lives at a HIGHER power
// of s than index 0. Skipping this step is exactly the bug that made an early version of this
// file mistake "not aligned yet" for "exact": both look like H(0,Z) == 0 until the common factor
// is removed.
//
// allZero=true means h is the zero bivariate polynomial in the whole computed window: a genuine
// exact algebraic branch (there is no more work to do, not merely more alignment).
func vhStripCommonSFactor(field exactField, h biPoly) (out biPoly, allZero bool) {
	m := -1
	for _, cj := range h {
		ord := vhOrderOfVanishing(field, cj)
		if ord < 0 {
			continue
		}
		if m < 0 || ord < m {
			m = ord
		}
	}
	if m < 0 {
		return h, true
	}
	if m == 0 {
		return h, false
	}
	out = make(biPoly, len(h))
	for j, cj := range h {
		if len(cj) <= m {
			out[j] = fSeries{}
			continue
		}
		out[j] = append(fSeries(nil), cj[m:]...)
	}
	return out, false
}

// vhResolveMultiplicity drives one branch cluster down to "unramified from here" (order of
// vanishing of chi = H(s,0) at Z=0 equals 1), recursing through Newton-polygon edges and their
// characteristic polynomials' Galois orbits whenever the order of vanishing exceeds 1. It returns
// the leaf states, each ready for vhExtendLinear. expectMult, when > 0, is checked against the
// freshly measured order of vanishing as a self-consistency guard (see the file-level doc comment
// on honest decline: a mismatch means an implementation bug, not a mathematical case to paper
// over, so it declines rather than continue).
func vhResolveMultiplicity(state vhState, expectMult int) ([]vhState, bool) {
	stripped, allZero := vhStripCommonSFactor(state.field, state.h)
	state.h = stripped
	if allZero {
		return []vhState{state}, true // H identically zero: an exact algebraic branch.
	}
	if vhAllZero(state.field, state.h[0]) {
		// H(s,0) == 0 identically (not merely at s^0): Z=0 EXACTLY solves the current reduced
		// equation for every s, i.e. the known partial sum already solves f exactly. This is
		// requirement (e)'s identity in its sharpest form -- see TerminationValuation.
		return []vhState{state}, true
	}
	chi := biPolyChiAtZero(state.field, state.h)
	d := vhOrderOfVanishing(state.field, chi)
	if d < 0 {
		return nil, false // stripping guarantees some slice is nonzero at s^0; a mismatch here
		// would be an implementation bug, not a math case -- decline rather than risk it.
	}
	if expectMult > 0 && d != expectMult {
		return nil, false
	}
	if d == 1 {
		return []vhState{state}, true
	}
	edges, ok := vhNewtonEdgesUpToJ(state.field, state.h, d)
	if !ok {
		return nil, false
	}
	var out []vhState
	covered := 0
	for _, e := range edges {
		reducedChar, qNum, qDen, ok := vhEdgeCharPoly(state.field, state.h, e)
		if !ok {
			return nil, false
		}
		orbits, ok := vhRootsWithMultiplicity(state.field, reducedChar)
		if !ok {
			return nil, false
		}
		for _, orb := range orbits {
			covered += orb.Mult * orb.Deg
			next, ok := vhShiftByLeadingTerm(state, qNum, qDen, orb.Field, orb.Root)
			if !ok {
				return nil, false
			}
			resolved, ok := vhResolveMultiplicity(next, orb.Mult)
			if !ok {
				return nil, false
			}
			out = append(out, resolved...)
		}
	}
	if covered != d {
		return nil, false // the edges did not account for all d roots: decline rather than risk it
	}
	return out, true
}

// vhExtendLinear extends an already-unramified-from-here state by up to extraTerms more terms.
// A simple (multiplicity-1) root of a characteristic polynomial extends UNIQUELY via Hensel's
// lemma -- it cannot split further -- so every subsequent term is governed by the same linear
// equation H[1][0]*r + H[0][1] = 0 (the lowest-order equation of H, per section 6.3), and no
// further Newton-polygon consultation is needed. The only subtlety is ALIGNMENT: after a
// vhShiftByLeadingTerm step, H's slices can carry a spurious common factor of s (see
// vhStripCommonSFactor), which must be divided out FIRST or H[1][0] and H[0][1] are read from the
// wrong power of s. Stops early, exactly, once stripping finds H identically zero (an exact
// algebraic branch -- see identity (e), implemented as TerminationValuation below).
func vhExtendLinear(state vhState, extraTerms int) (vhState, bool) {
	for k := 0; k < extraTerms; k++ {
		stripped, allZero := vhStripCommonSFactor(state.field, state.h)
		state.h = stripped
		if allZero {
			break
		}
		if vhAllZero(state.field, state.h[0]) {
			// H(s,0) == 0 identically: Z=0 EXACTLY solves the current reduced equation, so
			// every further coefficient would be exactly 0 forever. Stop instead of rediscovering
			// that fact one linear solve at a time.
			break
		}
		h0 := state.h[0]
		h1 := state.h[1]
		if len(h0) > 0 && h0[0] != nil && !state.field.IsZero(h0[0]) {
			// H(0,0) != 0: Z=0 is not even approximately a root here, contradicting every
			// invariant this recurrence maintains. An honest decline rather than a guess.
			return state, false
		}
		var b1 []*big.Rat
		if h1 != nil && len(h1) > 0 {
			b1 = h1[0]
		}
		if b1 == nil || state.field.IsZero(b1) {
			// A simple root cannot need more than this after alignment; decline rather than
			// silently fall back to a Newton-polygon split that would contradict uniqueness.
			return state, false
		}
		var a1 []*big.Rat
		if len(h0) > 1 && h0[1] != nil {
			a1 = h0[1]
		} else {
			a1 = state.field.Zero()
		}
		inv, ok := state.field.Inv(b1)
		if !ok {
			return state, false
		}
		prod, ok := state.field.Mul(a1, inv)
		if !ok {
			return state, false
		}
		rNew := state.field.Sub(state.field.Zero(), prod)
		next, ok := vhShiftByLeadingTerm(state, 1, 1, state.field, rNew)
		if !ok {
			return state, false
		}
		state = next
	}
	return state, true
}

// ---------------------------------------------------------------------------------------------
// Public API.
// ---------------------------------------------------------------------------------------------

// VHPuiseuxBranch is one Galois orbit of Puiseux expansions of f(x,y) = 0 above a centre x =
// alpha: Field.Dim()/ (the residue field's Dim()) conjugate branches share this one orbit, all
// with ramification index Ram. SExp[i]/Ram is the exact rational exponent of Coeffs[i] (i.e. of
// (x-alpha)^{SExp[i]/Ram}); SExp is strictly increasing and starts at 0.
type VHPuiseuxBranch struct {
	Field  exactField
	Ram    int
	SExp   []int
	Coeffs [][]*big.Rat

	h biPoly // retained for TerminationValuation (identity (e)); never re-derived from f.
}

// ExponentAt returns the exact rational exponent of Coeffs[i].
func (b *VHPuiseuxBranch) ExponentAt(i int) *big.Rat {
	return big.NewRat(int64(b.SExp[i]), int64(b.Ram))
}

// TerminationValuation implements the identity v(r-p) + Int = v(f(r)) (journal p.363 section 6.3)
// as the "is r accurate enough" test: it returns v(f(r)) for the branch's CURRENT truncation r,
// read directly off the maintained reduced polynomial (its Z^0 coefficient's own order of
// vanishing in s, divided by Ram) -- never by resubstituting r into f. A nil return means f(r)
// vanishes beyond the whole computed window (r is exact, or more terms are needed to tell).
func (b *VHPuiseuxBranch) TerminationValuation() *big.Rat {
	if b == nil || len(b.h) == 0 {
		return nil
	}
	ord := vhOrderOfVanishing(b.Field, b.h[0])
	if ord < 0 {
		return nil
	}
	return big.NewRat(int64(ord), int64(b.Ram))
}

// VHPuiseuxExpansionsAtAlgebraicCentre computes the n Puiseux expansions of f(x,y) = 0 above the
// centre x = alpha, alpha a root of the monic irreducible centreMinPoly over K, to `extraTerms`
// terms beyond the leading one per branch.
//
// coeffsF[j] gives a_j(x) (coefficients of x^0, x^1, ... in K, low to high) for
// f = sum_j a_j(x) y^j; centreMinPoly gives k(x)'s coefficients the same way (K-elements, low to
// high, monic).
func VHPuiseuxExpansionsAtAlgebraicCentre(
	K exactField,
	coeffsF [][][]*big.Rat,
	centreMinPoly [][]*big.Rat,
	extraTerms int,
) ([]*VHPuiseuxBranch, bool) {
	if K == nil || len(coeffsF) < 2 || len(centreMinPoly) < 2 {
		return nil, false
	}
	field, ok := newResExtField(K, centreMinPoly)
	if !ok {
		return nil, false
	}
	alpha := field.gen()

	hRaw := make(biPoly, len(coeffsF))
	for j, cj := range coeffsF {
		nc := make(fSeries, len(cj))
		for i, c := range cj {
			nc[i] = embedIntoResExt(field, c)
		}
		hRaw[j] = nc
	}
	hShifted, ok := biPolyShiftX(field, hRaw, alpha)
	if !ok {
		return nil, false
	}

	topChi := biPolyChiAtZero(field, hShifted)
	orbits, ok := vhRootsWithMultiplicity(field, topChi)
	if !ok {
		return nil, false
	}
	initial := vhState{field: field, ram: 1, h: hShifted}

	var branches []*VHPuiseuxBranch
	total := 0
	for _, orb := range orbits {
		st, ok := vhShiftByLeadingTerm(initial, 0, 1, orb.Field, orb.Root)
		if !ok {
			return nil, false
		}
		resolved, ok := vhResolveMultiplicity(st, orb.Mult)
		if !ok {
			return nil, false
		}
		for _, leaf := range resolved {
			final, ok := vhExtendLinear(leaf, extraTerms)
			if !ok {
				return nil, false
			}
			branches = append(branches, &VHPuiseuxBranch{
				Field:  final.field,
				Ram:    final.ram,
				SExp:   final.sExp,
				Coeffs: final.coeffs,
				h:      final.h,
			})
			total += final.field.Dim() / field.Dim()
		}
	}
	n := len(coeffsF) - 1
	if total != n {
		return nil, false
	}
	return branches, true
}

// ---------------------------------------------------------------------------------------------
// Pairwise valuations, Int_i, N_i (requirement (d), journal p.358-359 section 3).
// ---------------------------------------------------------------------------------------------

// VHPairwiseValuation returns v(p_a - p_b) for two DIFFERENT branches over the SAME field (the
// case this stage's tests need: siblings produced by the same top-level factorization, or
// distinct orbits at a rational centre). Cross-field pairs (true Galois conjugates within one
// orbit) are an honest decline here -- see the file-level doc comment.
func VHPairwiseValuation(a, b *VHPuiseuxBranch) (*big.Rat, bool) {
	if a == nil || b == nil || a.Field != b.Field {
		return nil, false
	}
	field := a.Field
	L := lcmInt(a.Ram, b.Ram)
	fa, fb := L/a.Ram, L/b.Ram
	ma := make(map[int][]*big.Rat, len(a.SExp))
	for i, e := range a.SExp {
		ma[e*fa] = a.Coeffs[i]
	}
	mb := make(map[int][]*big.Rat, len(b.SExp))
	for i, e := range b.SExp {
		mb[e*fb] = b.Coeffs[i]
	}
	maxExp := 0
	for e := range ma {
		if e > maxExp {
			maxExp = e
		}
	}
	for e := range mb {
		if e > maxExp {
			maxExp = e
		}
	}
	for e := 0; e <= maxExp; e++ {
		ca, oka := ma[e]
		cb, okb := mb[e]
		var diff []*big.Rat
		switch {
		case oka && okb:
			diff = field.Sub(ca, cb)
		case oka:
			diff = ca
		case okb:
			diff = field.Sub(field.Zero(), cb)
		default:
			continue
		}
		if !field.IsZero(diff) {
			return big.NewRat(int64(e), int64(L)), true
		}
	}
	return nil, false // not enough computed terms to distinguish -- honest decline
}

// VHIntAndN computes Int_i := sum_{k!=i} v(p_i-p_k) and a valid threshold N_i (the paper requires
// N_i > the returned bound) for every branch, per journal p.359. ok=false if any pairwise
// valuation could not be determined (see VHPairwiseValuation).
func VHIntAndN(branches []*VHPuiseuxBranch) (Int []*big.Rat, N []*big.Rat, ok bool) {
	n := len(branches)
	if n < 2 {
		return nil, nil, false
	}
	v := make([][]*big.Rat, n)
	for i := range v {
		v[i] = make([]*big.Rat, n)
		for j := range v[i] {
			if i == j {
				continue
			}
			val, vok := VHPairwiseValuation(branches[i], branches[j])
			if !vok {
				return nil, nil, false
			}
			v[i][j] = val
		}
	}
	Int = make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		s := big.NewRat(0, 1)
		for k := 0; k < n; k++ {
			if k != i {
				s = new(big.Rat).Add(s, v[i][k])
			}
		}
		Int[i] = s
	}
	maxInt := new(big.Rat).Set(Int[0])
	for _, x := range Int[1:] {
		if x.Cmp(maxInt) > 0 {
			maxInt = x
		}
	}
	N = make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		var maxV *big.Rat
		for k := 0; k < n; k++ {
			if k == i {
				continue
			}
			if maxV == nil || v[i][k].Cmp(maxV) > 0 {
				maxV = v[i][k]
			}
		}
		bound := new(big.Rat).Add(maxV, maxInt)
		bound.Sub(bound, Int[i])
		N[i] = bound // the paper requires N_i strictly greater than this bound
	}
	return Int, N, true
}

func lcmInt(a, b int) int {
	g := gcdInt(a, b)
	if g == 0 {
		return 0
	}
	return a / g * b
}
