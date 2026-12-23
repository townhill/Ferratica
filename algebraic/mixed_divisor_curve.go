// algebraic/mixed_divisor_curve.go
//
// The curve and its divisors for the mixed-case principality and torsion decisions
// (Bronstein 1990, §1 pp.128-130 and Props 2.12-2.13 pp.141-142): K = k(θ, y), k = Q(params),
// θ transcendental over k, y^n = g(θ) with g ∈ k[θ].
//
// SCOPE. The curve class is the simple radical y^n = g (Trager Ch.2 §2.5, p.255), because there
// every ingredient the decision needs has an in-repo source and an exact, factorization-free
// computation over k:
//
//   - irreducibility of y^n − g over k(θ): Capelli (Lang, Algebra, Ch.VI §9 Thm 9.1, p.297). We
//     certify it geometrically when the gcd of n with all branch orders is one. For each
//     prime p | n some order is not divisible by p, even after extending constants.
//   - the integral basis of k[θ] in K: y^i/d_i with d_i = Π_j p_j^⌊ij/n⌋ for g = c·Π_j p_j^j
//     (Trager §2.5, p.255, after extracting the n-th powers from g), and the same formula in
//     the chart s = 1/θ, Y = y·s^c at infinity;
//   - places: over a prime P ∤ g the power basis is integral (disc(y^n − g) = ±n^n g^(n−1)), so
//     Kummer's theorem (Stichtenoth Thm 3.3.7, p.86) puts the places over P in bijection with the
//     irreducible factors of F mod P, all unramified. Over P | g with P^m ∥ g and gcd(m, n) = 1
//     there is one totally ramified place per irreducible factor of P, and
//     n·v_p(y) = e·v_P(g) gives v_p(y) = m (Stichtenoth Prop 3.7.3, proof of (b) Case 1, p.123;
//     that step uses no roots of unity). The remaining fibres use W in mixed_divisor_partial.go;
//   - the genus by Riemann-Hurwitz over the algebraic closure of k, with tame ramification
//     indices n/gcd(n,m) (Stichtenoth Prop 3.7.3). Extending constants preserves the genus.
//
// A place is never handled by factoring over k: a divisor is a list of place GROUPS [P, φ], P
// squarefree in k[θ] and φ a monic factor of F mod P, standing for the sum of all places over P
// at which φ vanishes. Every group carries one coefficient, so the divisor is exactly what Bronstein
// writes (D_i = Σ q_ip·p with the places grouped by the residue polynomial, p.141).
//
// CONSTANT FIELD (Bronstein Lemma 1.15, p.128). Bronstein needs the generator in C̄K, the
// constant-field extension of K by the algebraic closure of Q. A generator found in K lies in
// C̄K, so a positive verdict needs nothing. A NEGATIVE verdict transfers from K to C̄K only when k
// is the full constant field of K (Stichtenoth Thm 3.6.3(f), p.114: the conorm of divisor
// classes is injective; §3.6 assumes the full constant field) — the "K regular over k"
// hypothesis of Lemma 1.15. We certify it, without factoring, by Cor 3.7.4 for n = 2 (−1 ∈ k is
// a primitive square root of unity), or by exhibiting a place of degree one (Stichtenoth
// Cor 1.1.16, p.7: the full constant field embeds in every residue field, so a residue field
// equal to k forces it to be k). For higher radicals, the joint gcd of the multiplicities
// after splitting over the algebraic closure proves geometric integrality.
package algebraic

import (
	"errors"
	"fmt"
	"sort"

	"ferratica/polynomial"
)

var (
	// ErrMixedDivisorInvalid marks malformed input: a place group that is not a valid set of places.
	ErrMixedDivisorInvalid = errors.New("mixed divisor: invalid input")
	// ErrMixedDivisorUnsupported marks valid input outside the implemented scope (a decline).
	ErrMixedDivisorUnsupported = errors.New("mixed divisor: unsupported")
	// ErrMixedDivisorNonzeroDegree marks a divisor of nonzero degree. Such a divisor is never
	// principal (Stichtenoth Thm 1.4.11, p.19) and has no torsion order.
	ErrMixedDivisorNonzeroDegree = errors.New("mixed divisor: degree is not zero")
)

// mxPlaceKind classifies the places over one prime of k[θ] (or over θ = ∞).
type mxPlaceKind int

const (
	mxUnramified mxPlaceKind = iota
	mxTotallyRamified
	mxPartiallyRamified
)

// MixedRadicalCurve is y^n = g(θ) over k = Q(params): K = k(θ, y), θ transcendental over k.
//
// F extends the constants to k_E = E(params), E a number field (mixed_divisor_field.go); nil is
// k itself. The radicand always has its coefficients in Q(params), so the squarefree
// decomposition, the denominators d_i, the genus and the charts are those of the curve over k
// (a squarefree polynomial stays squarefree over a separable extension); only the divisors and
// the functions carry coefficients in k_E.
type MixedRadicalCurve struct {
	F              *mxField
	thetaVar, yVar string
	n              int
	g              mxPoly
	delta          int
	sqf            []mxPoly // sqf[j] has multiplicity j+1 in g
	d              []mxPoly // Trager denominators d_i, i < n
	c              int      // ⌈δ/n⌉, the chart shift Y = y/θ^c
	mInf           int      // n·c − δ ∈ [0, n): the multiplicity of s in the chart radicand
	rho            []int    // ρ_i = c·i − ⌊i·mInf/n⌋: y^i/θ^ρ_i is the integral basis at ∞
	ghat           mxPoly   // s^δ·g(1/s), the chart radicand without its power of s
	infKind        mxPlaceKind
	genus          int
	regular        bool
	regularReason  string
	params         []string
	ext            *AlgebraicExtension
}

// NewMixedRadicalCurve builds y^n = radicand, the radicand a polynomial in thetaVar whose
// coefficients are rational functions of the parameters. It returns an error wrapping
// ErrMixedDivisorUnsupported for a radicand outside the certified scope.
func NewMixedRadicalCurve(n int, radicand *polynomial.RationalFunc, thetaVar, yVar string) (*MixedRadicalCurve, error) {
	return newMixedRadicalCurveOver(nil, n, radicand, thetaVar, yVar)
}

// newMixedRadicalCurveOver is NewMixedRadicalCurve with the constants extended to the number
// field F (nil: no extension). The radicand must not mention the generator of F.
func newMixedRadicalCurveOver(F *mxField, n int, radicand *polynomial.RationalFunc, thetaVar, yVar string) (*MixedRadicalCurve, error) {
	if F != nil {
		if z := F.zVar(); z == thetaVar || z == yVar || mxRFContainsVar(radicand, z) {
			return nil, fmt.Errorf("%w: the constant-field generator %q clashes with the curve", ErrMixedDivisorInvalid, z)
		}
	}
	if n < 2 {
		return nil, fmt.Errorf("%w: radical index %d < 2", ErrMixedDivisorInvalid, n)
	}
	if thetaVar == "" || yVar == "" || thetaVar == yVar {
		return nil, fmt.Errorf("%w: variables %q and %q", ErrMixedDivisorInvalid, thetaVar, yVar)
	}
	if mxRFContainsVar(radicand, yVar) {
		return nil, fmt.Errorf("%w: the radicand mentions %q", ErrMixedDivisorInvalid, yVar)
	}
	g, err := F.polyFromRF(radicand, thetaVar)
	if err != nil {
		return nil, fmt.Errorf("%w: radicand: %v", ErrMixedDivisorInvalid, err)
	}
	delta := mxDeg(g)
	if delta < 1 {
		return nil, fmt.Errorf("%w: the radicand is constant in %q", ErrMixedDivisorInvalid, thetaVar)
	}
	c := &MixedRadicalCurve{F: F, thetaVar: thetaVar, yVar: yVar, n: n, g: g, delta: delta}
	_, c.sqf = c.F.squarefreeDecomposition(g)
	common := n
	for j, p := range c.sqf {
		if mxDeg(p) > 0 {
			common = gcdInt(common, j+1)
		}
	}
	if common != 1 {
		return nil, fmt.Errorf("%w: y^%d - g is not geometrically integral (common order divisor %d)", ErrMixedDivisorUnsupported, n, common)
	}
	// Extracting y = u Π p_j^floor(j/n) gives the reduced radical.
	// Transporting its basis back gives exactly floor(i*j/n) below,
	// including the unramified fibres at positive multiples of n.
	c.d = make([]mxPoly, n)
	for i := 0; i < n; i++ {
		di := mxOne()
		for j, p := range c.sqf {
			di = c.F.mul(di, c.F.pow(p, i*(j+1)/n))
		}
		c.d[i] = di
	}
	c.c = (delta + n - 1) / n
	c.mInf = n*c.c - delta
	c.rho = make([]int, n)
	for i := 0; i < n; i++ {
		c.rho[i] = c.c*i - (i*c.mInf)/n
	}
	c.ghat = mxReverse(g, delta)
	switch {
	case c.mInf == 0:
		c.infKind = mxUnramified
	case gcdInt(c.mInf, n) == 1:
		c.infKind = mxTotallyRamified
	default:
		c.infKind = mxPartiallyRamified
	}
	if err := c.computeGenus(); err != nil {
		return nil, err
	}
	c.certifyConstantField()
	c.params = mxCollectParams(g)
	c.ext = c.buildExtension()
	return c, nil
}

// computeGenus applies Stichtenoth Cor 3.7.4: g' = 1 + n(0 − 1) + ½ Σ_P (n − r_P) deg P with
// r_P = gcd(n, v_P(g)), the sum over the places of k̄(θ) (a k-prime of degree d splits into d
// places of degree one with the same r_P), including θ = ∞ where v_∞(g) = −deg g.
func (c *MixedRadicalCurve) computeGenus() error {
	twice := 2 - 2*c.n
	for j, p := range c.sqf {
		twice += (c.n - gcdInt(c.n, j+1)) * mxDeg(p)
	}
	twice += c.n - gcdInt(c.n, c.delta)
	if twice < 0 || twice%2 != 0 {
		return fmt.Errorf("mixed divisor: inconsistent genus computation (2g = %d)", twice)
	}
	c.genus = twice / 2
	return nil
}

func (c *MixedRadicalCurve) certifyConstantField() {
	switch {
	case c.n == 2:
		c.regular = true
		c.regularReason = "n = 2: Stichtenoth Cor 3.7.4 with −1 ∈ k and a place where v(g) is odd"
	case c.infKind == mxTotallyRamified:
		c.regular = true
		c.regularReason = "the place at infinity is totally ramified, hence of degree one (Stichtenoth Cor 1.1.16)"
	default:
		for j, p := range c.sqf {
			if mxDeg(p) == 1 && gcdInt(j+1, c.n) == 1 {
				c.regular = true
				c.regularReason = "a rational branch point is totally ramified, giving a place of degree one (Stichtenoth Cor 1.1.16)"
				return
			}
		}
		c.regular = true
		c.regularReason = "the branch orders together with n have gcd one, so the radical remains irreducible after extending constants"
	}
}

func mxCollectParams(g mxPoly) []string {
	seen := map[string]bool{}
	for _, coef := range g {
		if coef == nil {
			continue
		}
		for v := range polyMVVars(coef.Num) {
			seen[v] = true
		}
		for v := range polyMVVars(coef.Den) {
			seen[v] = true
		}
	}
	out := make([]string, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	sort.Strings(out)
	return out
}

func (c *MixedRadicalCurve) buildExtension() *AlgebraicExtension {
	yn := polynomial.NewPolyOverFieldMonomial(c.yVar, polynomial.NewRationalOne(), c.n)
	minPoly := yn.Add(polynomial.NewPolyOverFieldConst(mxToRF(c.g, c.thetaVar).Neg()))
	return NewAlgebraicExtension(minPoly, c.thetaVar, c.yVar)
}

// Genus returns the geometric genus of K.
func (c *MixedRadicalCurve) Genus() int { return c.genus }

// InfinityChartShift returns c = ⌈deg g / n⌉: a factor at infinity is a polynomial in the chart
// variable Y = y/θ^c (written with the curve's y variable).
func (c *MixedRadicalCurve) InfinityChartShift() int { return c.c }

// ConstantFieldCertified reports whether k is certified to be the full constant field of K, the
// hypothesis under which a negative verdict holds over C̄K (Bronstein Lemma 1.15).
func (c *MixedRadicalCurve) ConstantFieldCertified() (bool, string) {
	return c.regular, c.regularReason
}

// Extension returns y^n − g as an AlgebraicExtension over thetaVar.
func (c *MixedRadicalCurve) Extension() *AlgebraicExtension { return c.ext }

// MixedPlaceGroup is a set of places of K with one coefficient.
//
//   - Finite: Prime is a squarefree polynomial in θ. Factor, if set, is a polynomial in y, monic,
//     with coefficients polynomials in θ, dividing F = y^n − g modulo Prime; the group is every
//     place over Prime at which Factor vanishes. Factor nil means every place over Prime.
//   - AtInfinity: Factor, if set, is a monic polynomial over k in the chart variable
//     Y = y/θ^c (written with the curve's y variable) dividing Y^n − lc(g); nil means every
//     place at infinity.
//
// At a partially ramified fibre, write m for the multiplicity, h=gcd(n,m).
// A Factor uses W=y^(n/h)/P^(m/h) and divides W^h−g/P^m modulo P.
// At infinity the same convention uses P=1/θ and Y=y/θ^c. At a totally
// ramified prime the only valid description is the whole fibre.
type MixedPlaceGroup struct {
	AtInfinity bool
	Prime      *polynomial.RationalFunc
	Factor     *polynomial.PolyOverField
	Coeff      int
}

// mxGroup is a validated place group. For a finite group P is the prime in θ; at infinity P is
// the chart variable s (the polynomial [0, 1]).
type mxGroup struct {
	infinite bool
	P        mxPoly
	kind     mxPlaceKind
	m        int     // multiplicity of P in the radicand
	unit     mxPoly  // normalized radicand at a partially ramified prime
	phi      mxYPoly // unramified: the factor, coefficients reduced mod P; nil = full fiber
	T        mxYPoly // unramified: (F mod P)/φ, so T is a unit exactly on the group's places
	coeff    int
	degree   int
	implicit bool // the complement of the given factors, coefficient 0
}

// mxDivisor is a validated divisor: groups sorted by prime, complements made explicit.
type mxDivisor struct {
	finite   [][]*mxGroup // one slice per distinct finite prime
	infinite []*mxGroup
	degree   int
}

func (D *mxDivisor) scaled(k int) *mxDivisor {
	out := &mxDivisor{degree: D.degree * k}
	for _, gs := range D.finite {
		var row []*mxGroup
		for _, g := range gs {
			cp := *g
			cp.coeff *= k
			row = append(row, &cp)
		}
		out.finite = append(out.finite, row)
	}
	for _, g := range D.infinite {
		cp := *g
		cp.coeff *= k
		out.infinite = append(out.infinite, &cp)
	}
	return out
}

func (D *mxDivisor) infiniteSupport() bool {
	for _, g := range D.infinite {
		if g.coeff != 0 {
			return true
		}
	}
	return false
}

// resolveDivisor validates the groups and computes their degrees and complements.
func (c *MixedRadicalCurve) resolveDivisor(groups []MixedPlaceGroup) (*mxDivisor, error) {
	type bucket struct {
		P      mxPoly
		groups []MixedPlaceGroup
	}
	var finite []*bucket
	var infinite []MixedPlaceGroup
	for _, grp := range groups {
		if grp.Coeff == 0 {
			continue
		}
		if grp.AtInfinity {
			infinite = append(infinite, grp)
			continue
		}
		P, err := c.F.polyFromRF(grp.Prime, c.thetaVar)
		if err != nil {
			return nil, fmt.Errorf("%w: prime: %v", ErrMixedDivisorInvalid, err)
		}
		if mxDeg(P) < 1 {
			return nil, fmt.Errorf("%w: prime %v is constant in %q", ErrMixedDivisorInvalid, grp.Prime, c.thetaVar)
		}
		P = c.F.monic(P)
		if !c.F.coprime(P, mxDerivative(P)) {
			return nil, fmt.Errorf("%w: prime %v is not squarefree", ErrMixedDivisorInvalid, grp.Prime)
		}
		placed := false
		for _, b := range finite {
			if mxEqual(b.P, P) {
				b.groups = append(b.groups, grp)
				placed = true
				break
			}
		}
		if !placed {
			finite = append(finite, &bucket{P: P, groups: []MixedPlaceGroup{grp}})
		}
	}
	for i := range finite {
		for j := i + 1; j < len(finite); j++ {
			if !c.F.coprime(finite[i].P, finite[j].P) {
				return nil, fmt.Errorf("%w: the primes %v and %v share a factor; merge or split them",
					ErrMixedDivisorInvalid, mxToRF(finite[i].P, c.thetaVar), mxToRF(finite[j].P, c.thetaVar))
			}
		}
	}
	out := &mxDivisor{}
	for _, b := range finite {
		gs, err := c.resolveFinitePrime(b.P, b.groups)
		if err != nil {
			return nil, err
		}
		out.finite = append(out.finite, gs)
	}
	gs, err := c.resolveInfinity(infinite)
	if err != nil {
		return nil, err
	}
	out.infinite = gs
	for _, row := range out.finite {
		for _, g := range row {
			out.degree += g.coeff * g.degree
		}
	}
	for _, g := range out.infinite {
		out.degree += g.coeff * g.degree
	}
	return out, nil
}

func (c *MixedRadicalCurve) resolveFinitePrime(P mxPoly, groups []MixedPlaceGroup) ([]*mxGroup, error) {
	shared := c.F.gcd(P, c.g)
	if mxDeg(shared) == 0 {
		return c.resolveUnramified(false, P, c.F.mod(c.g, P), groups)
	}
	if !mxEqual(shared, P) {
		return nil, fmt.Errorf("%w: prime %v meets the branch locus only partly; split it",
			ErrMixedDivisorInvalid, mxToRF(P, c.thetaVar))
	}
	m := c.F.multiplicity(P, c.g)
	rest := c.g
	for i := 0; i < m; i++ {
		rest, _ = c.F.exactDiv(rest, P)
	}
	if !c.F.coprime(rest, P) {
		return nil, fmt.Errorf("%w: the factors of prime %v have different multiplicities in g; split it",
			ErrMixedDivisorInvalid, mxToRF(P, c.thetaVar))
	}
	if gcdInt(m, c.n) != 1 {
		return c.resolvePartial(false, P, m, rest, groups)
	}
	return c.resolveRamified(false, P, m, groups)
}

func (c *MixedRadicalCurve) resolveInfinity(groups []MixedPlaceGroup) ([]*mxGroup, error) {
	if len(groups) == 0 {
		return nil, nil
	}
	s := mxPoly{polynomial.NewRationalZero(), polynomial.NewRationalOne()}
	switch c.infKind {
	case mxUnramified:
		return c.resolveUnramified(true, s, mxConst(mxLC(c.g)), groups)
	case mxTotallyRamified:
		return c.resolveRamified(true, s, c.mInf, groups)
	default:
		return c.resolvePartial(true, s, c.mInf, c.ghat, groups)
	}
}

func (c *MixedRadicalCurve) resolveRamified(inf bool, P mxPoly, m int, groups []MixedPlaceGroup) ([]*mxGroup, error) {
	coeff := 0
	for _, grp := range groups {
		if grp.Factor != nil {
			return nil, fmt.Errorf("%w: a factor was given over a totally ramified prime; use the whole fiber",
				ErrMixedDivisorInvalid)
		}
		coeff += grp.Coeff
	}
	return []*mxGroup{{infinite: inf, P: P, kind: mxTotallyRamified, m: m, coeff: coeff, degree: mxDeg(P)}}, nil
}

// resolveUnramified validates the factors over an unramified prime P, where F mod P is
// y^n − gRed (gRed = g mod P, or lc(g) in the chart at infinity) and is squarefree.
func (c *MixedRadicalCurve) resolveUnramified(inf bool, P, gRed mxPoly, groups []MixedPlaceGroup) ([]*mxGroup, error) {
	fbar := make(mxYPoly, c.n+1)
	fbar[0] = mxNeg(gRed)
	fbar[c.n] = mxOne()
	var out []*mxGroup
	product := mxYPoly{mxOne()}
	fullFiber := false
	for _, grp := range groups {
		if grp.Factor == nil {
			fullFiber = true
			out = append(out, &mxGroup{infinite: inf, P: P, kind: mxUnramified, T: mxYPoly{mxOne()},
				coeff: grp.Coeff, degree: c.n * mxDeg(P)})
			continue
		}
		phi, err := c.factorToYPoly(grp.Factor, P, inf)
		if err != nil {
			return nil, err
		}
		T, rem, err := c.F.yDivMonic(fbar, phi, P)
		if err != nil {
			return nil, fmt.Errorf("%w: %v", ErrMixedDivisorInvalid, err)
		}
		if mxYDeg(rem) >= 0 {
			return nil, fmt.Errorf("%w: factor %v does not divide F modulo the prime", ErrMixedDivisorInvalid, grp.Factor)
		}
		out = append(out, &mxGroup{infinite: inf, P: P, kind: mxUnramified, phi: phi, T: T,
			coeff: grp.Coeff, degree: mxDeg(P) * mxYDeg(phi)})
		product = c.F.yMulPlain(product, phi, P)
	}
	if fullFiber {
		if len(groups) > 1 {
			return nil, fmt.Errorf("%w: a whole fiber overlaps another group over the same prime", ErrMixedDivisorInvalid)
		}
		return out, nil
	}
	psi, rem, err := c.F.yDivMonic(fbar, mxYTrimmed(product), P)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrMixedDivisorInvalid, err)
	}
	if mxYDeg(rem) >= 0 {
		return nil, fmt.Errorf("%w: the factors over one prime overlap or do not divide F modulo it", ErrMixedDivisorInvalid)
	}
	if mxYDeg(psi) >= 1 {
		out = append(out, &mxGroup{infinite: inf, P: P, kind: mxUnramified, phi: psi, T: mxYTrimmed(product),
			coeff: 0, degree: mxDeg(P) * mxYDeg(psi), implicit: true})
	}
	return out, nil
}

func mxYTrimmed(a mxYPoly) mxYPoly {
	d := mxYDeg(a)
	if d < 0 {
		return mxYPoly{}
	}
	return a[:d+1]
}

// factorToYPoly converts a group's factor to a polynomial in y over k[θ]/(P) (finite) or over k
// (infinity), checks it is monic of degree in [1, n].
func (c *MixedRadicalCurve) factorToYPoly(f *polynomial.PolyOverField, P mxPoly, inf bool) (mxYPoly, error) {
	if f.Head != nil && f.Var != c.yVar {
		return nil, fmt.Errorf("%w: factor %v is not a polynomial in %q", ErrMixedDivisorInvalid, f, c.yVar)
	}
	deg := f.Degree()
	if deg < 1 || deg > c.n {
		return nil, fmt.Errorf("%w: factor %v has degree %d outside [1, %d]", ErrMixedDivisorInvalid, f, deg, c.n)
	}
	out := make(mxYPoly, deg+1)
	add := func(e int, coef *polynomial.RationalFunc) error {
		if coef == nil {
			return nil
		}
		if mxRFContainsVar(coef, c.yVar) {
			return fmt.Errorf("%w: factor coefficient %v mentions %q", ErrMixedDivisorInvalid, coef, c.yVar)
		}
		p, err := c.F.polyFromRF(coef, c.thetaVar)
		if err != nil {
			return fmt.Errorf("%w: factor coefficient: %v", ErrMixedDivisorInvalid, err)
		}
		if inf && mxDeg(p) > 0 {
			return fmt.Errorf("%w: a factor at infinity must have coefficients in k", ErrMixedDivisorInvalid)
		}
		out[e] = c.F.mod(mxAdd(out[e], p), P)
		return nil
	}
	if err := add(0, f.Const); err != nil {
		return nil, err
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, fmt.Errorf("%w: malformed factor", ErrMixedDivisorInvalid)
		}
		if err := add(t.Exp, t.Coeff); err != nil {
			return nil, err
		}
	}
	if !mxIsZero(c.F.mod(mxSub(out[deg], mxOne()), P)) {
		return nil, fmt.Errorf("%w: factor %v is not monic in %q", ErrMixedDivisorInvalid, f, c.yVar)
	}
	return out, nil
}

// DivisorDegree returns deg D over k (equal to its degree over the algebraic closure,
// Stichtenoth Thm 3.6.3(d)).
func (c *MixedRadicalCurve) DivisorDegree(groups []MixedPlaceGroup) (int, error) {
	D, err := c.resolveDivisor(groups)
	if err != nil {
		return 0, err
	}
	return D.degree, nil
}

// hasDegreeOnePlace reports whether the divisor exhibits a place of degree one, which certifies
// that k is the full constant field of K (Stichtenoth Cor 1.1.16, p.7).
func (D *mxDivisor) hasDegreeOnePlace() bool {
	// A group of degree one is a single place of degree one: deg P·deg φ = 1 forces a linear
	// prime and a linear factor, and a ramified group has one place per factor of P.
	check := func(g *mxGroup) bool { return g.degree == 1 }
	for _, row := range D.finite {
		for _, g := range row {
			if check(g) {
				return true
			}
		}
	}
	for _, g := range D.infinite {
		if check(g) {
			return true
		}
	}
	return false
}
