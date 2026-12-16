// algebraic/nonelementary_cert.go
//
// Sound non-torsion certificates via good-reduction reduction testing (J(F_p) kernel
// stage (b2)+(c), toward the z8bf-completing non-elementarity verdict). For a single-place
// residue factor on a genus-1 curve, the orbit's log term exists iff the residue divisor
// class [D] is torsion in J(K) = E(K). This file SOUNDLY CERTIFIES that a class is
// NON-TORSION — a true fact about [D].
//
// It is NOT yet the full non-elementary verdict: by Schultz §2's residue-lattice subtlety,
// residues across DIFFERENT Q-irreducible factors can be Q-linearly dependent, and then
// individually-non-torsion classes may combine into a torsion one (his y^2=x^3+1 example:
// A_1^2 A_2 / (B_1^2 B_2) torsion though no factor is). So "one class non-torsion =>
// non-elementary" needs the additional residue-lattice check (no rescuing Q-combination).
// This file produces the non-torsion FACT that is the key input to that check; wiring the
// verdict is the next stage.
//
// The certificate uses the standard reduction theorem (Silverman VII.3.1 / Katz): for an
// elliptic curve E/K with good reduction at a prime v of residue characteristic p, the
// reduction map E(K)_tors -> Ẽ(k_v) is injective on the prime-to-p part, and on the FULL
// torsion when v is unramified and p >= 3 (then e_v = 1 < p - 1). Therefore, if [D] were
// torsion of order N, every reduction of [D] would have order exactly N. So: if two
// reductions of the SAME class have DIFFERENT orders, [D] is non-torsion — a finite, exact,
// rank-free witness (no Merel-bound exhaustion, no descent).
//
// Concretely, for a residue factor P(z) of degree d >= 2 with residues in K = Q[z]/(P), a
// rational prime p that splits P into >= 2 distinct linear factors mod p gives >= 2 primes
// of K of residue degree 1; the i-th linear root z̄_i is the reduction of the SAME element
// z in K under the i-th embedding, so the points obtained by evaluating the place's
// coordinates at the z̄_i are the reductions of the one class [D] at those primes. Differing
// orders => non-torsion.
//
// Scope of this stage: genus-1 curves y^3 = M(x) with M monic of degree 2 (model Y^2=X^3-k
// via (x,y)->(y, x+b/2); e.g. "mixed 2x3 [0 1]" y^3=x^2+1), M = (monic quadratic)^2 (model
// via (x,y)->(q(x)/y, x+b/2); e.g. "3x3 [0 2]" y^3=(x^2+1)^2), or M a monic CUBIC with a
// rational root r (plane-cubic model: translate x'=x-r to y^3=x'^3+Bx'^2+Cx', map
// (x,y)->(4C y/x', 4C(2C+Bx')/x') onto Y^2=X^3+16C^2(B^2-4C); e.g. "3x3 [1 1]"
// y^3=x^3+x^2+x+1, root r=-1), and y^2 = M(x) with M a cubic (the sqrt-cubic model). The
// certificates take the model placeReductionModel builds from the extension, which knows the
// extension degree; a model chosen from M alone would treat y^2 = cubic as a cube root. Cubics
// with no rational root (the infinity-based model) and higher-degree radicands are declined here
// (no certificate, never a wrong one).
//
// Which relations among the residues turn one of these facts into a non-elementary PROOF is
// decided in residue_orbit_relation_module.go (audit 2026-10-19,
// docs/reviews/2026-10-19-isolated-orbit-relation-module.md).
package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// NonTorsionCertificate records a sound witness that a residue divisor class is non-torsion.
type NonTorsionCertificate struct {
	Prime int64 // the split rational prime p
	RootA int64 // two distinct linear roots z̄ of P(z) mod p ...
	RootB int64
	// PrimeB, when nonzero, is the rational prime RootB lies over: the cross-prime certificate
	// (certifyFibreClassNonTorsionAcrossPrimes) compares reductions at degree-1 primes over two
	// different rational primes p = Prime and q = PrimeB, which Schultz's two-prime test decides.
	PrimeB      int64
	OrderA      int64 // ... whose conjugate reductions have these DIFFERENT orders
	OrderB      int64
	GroupOrder  int64 // #E(F_p)
	FactorDeg   int   // degree of the residue factor (orbit size)
	CurveK      *big.Rat
	Description string

	// Proof names the relation-module argument under which this non-torsion fact PROVES the
	// integral non-elementary, and is empty when none applies; Relation is that argument's
	// witness. Only a certificate with a Proof crosses the polynomial boundary as proved
	// (NonElementaryCertificate.ResidueOrbitNonTorsion). See residue_orbit_relation_module.go.
	Proof    ResidueOrbitRelationProof
	Relation *ResidueOrbitRelationWitness
}

// provesNonElementary reports whether the certificate carries a relation-module proof.
func (c *NonTorsionCertificate) provesNonElementary() bool {
	return c != nil && c.Relation != nil && c.Proof != "" && c.Relation.Proof == c.Proof
}

// weierstrassDeg2Model returns the Weierstrass data for y^3 = M(x) with M monic of degree 2:
// E: Y^2 = X^3 - k where k = c - b^2/4 (M = x^2 + b x + c), via (x, y) -> (X, Y) = (y, x+b/2).
// ok=false unless M is monic of degree exactly 2 with bare rational coefficients.
func weierstrassDeg2Model(M *polynomial.PolyMV, xVar string) (k, shift *big.Rat, ok bool) {
	if M == nil {
		return nil, nil, false
	}
	// Extract coefficients c0, c1, c2 over Q.
	coeffs := map[int]*big.Rat{}
	if M.Var == "" {
		if M.Const == nil {
			return nil, nil, false
		}
		coeffs[0] = new(big.Rat).Set(M.Const)
	} else if M.Var == xVar {
		for t := M.Head; t != nil; t = t.Next {
			if t.Coeff == nil || t.Coeff.Var != "" || t.Coeff.Const == nil {
				return nil, nil, false
			}
			coeffs[t.Exp] = new(big.Rat).Set(t.Coeff.Const)
		}
		if M.Const != nil {
			if cur, found := coeffs[0]; found {
				coeffs[0] = new(big.Rat).Add(cur, M.Const)
			} else {
				coeffs[0] = new(big.Rat).Set(M.Const)
			}
		}
	} else {
		return nil, nil, false
	}
	c2 := coeffs[2]
	if c2 == nil || c2.Cmp(big.NewRat(1, 1)) != 0 {
		return nil, nil, false // require monic degree 2
	}
	// Reject any term of degree >= 3 (else a cubic with x^2-coeff 1 would be mis-modeled as
	// a quadratic — the x^3 term silently ignored).
	for exp, v := range coeffs {
		if exp >= 3 && v != nil && v.Sign() != 0 {
			return nil, nil, false
		}
	}
	c1 := coeffs[1]
	if c1 == nil {
		c1 = new(big.Rat)
	}
	c0 := coeffs[0]
	if c0 == nil {
		c0 = new(big.Rat)
	}
	// shift = b/2 = c1/2; k = c0 - c1^2/4.
	shift = new(big.Rat).Quo(c1, big.NewRat(2, 1))
	k = new(big.Rat).Sub(c0, new(big.Rat).Quo(new(big.Rat).Mul(c1, c1), big.NewRat(4, 1)))
	return k, shift, true
}

// polyCoeffsOverQ extracts the rational coefficients (index = exponent) of a univariate
// (in xVar) polynomial with bare rational-constant coefficients. ok=false otherwise.
func polyCoeffsOverQ(M *polynomial.PolyMV, xVar string) (map[int]*big.Rat, bool) {
	if M == nil {
		return nil, false
	}
	coeffs := map[int]*big.Rat{}
	add := func(exp int, c *big.Rat) {
		if cur, found := coeffs[exp]; found {
			coeffs[exp] = new(big.Rat).Add(cur, c)
		} else {
			coeffs[exp] = new(big.Rat).Set(c)
		}
	}
	if M.Var == "" {
		if M.Const == nil {
			return nil, false
		}
		add(0, M.Const)
		return coeffs, true
	}
	if M.Var != xVar {
		return nil, false
	}
	for t := M.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.Var != "" || t.Coeff.Const == nil {
			return nil, false
		}
		add(t.Exp, t.Coeff.Const)
	}
	if M.Const != nil {
		add(0, M.Const)
	}
	return coeffs, true
}

// monicQuadraticSqrt detects M = (x^2 + b x + c)^2 for a monic quadratic and returns (b, c).
// ok=false unless M is monic of degree exactly 4 and a perfect square of a monic quadratic.
// (x^2+bx+c)^2 = x^4 + 2b x^3 + (b^2+2c) x^2 + 2bc x + c^2.
func monicQuadraticSqrt(M *polynomial.PolyMV, xVar string) (b, c *big.Rat, ok bool) {
	coeffs, okc := polyCoeffsOverQ(M, xVar)
	if !okc {
		return nil, nil, false
	}
	get := func(i int) *big.Rat {
		if v, found := coeffs[i]; found {
			return v
		}
		return new(big.Rat)
	}
	if get(4).Cmp(big.NewRat(1, 1)) != 0 {
		return nil, nil, false // require monic degree 4
	}
	// Reject every term of degree > 4, not just 5..8: x^9 + (x^2+1)^2 would otherwise be modeled as
	// y^3 = (x^2+1)^2, a genus-1 model for a genus-7 curve (Ferratica-itcno review).
	for exp, v := range coeffs {
		if exp > 4 && v != nil && v.Sign() != 0 {
			return nil, nil, false // degree > 4
		}
	}
	b = new(big.Rat).Quo(get(3), big.NewRat(2, 1))                                           // 2b = m3
	c = new(big.Rat).Quo(new(big.Rat).Sub(get(2), new(big.Rat).Mul(b, b)), big.NewRat(2, 1)) // b^2+2c = m2
	// Verify 2bc = m1 and c^2 = m0.
	if new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(b, c)).Cmp(get(1)) != 0 {
		return nil, nil, false
	}
	if new(big.Rat).Mul(c, c).Cmp(get(0)) != 0 {
		return nil, nil, false
	}
	return b, c, true
}

// ratModP reduces a rational a/b into F_p (b invertible). ok=false if p | b.
func ratModP(r *big.Rat, p int64) (int64, bool) {
	if r == nil {
		return 0, true
	}
	pBig := big.NewInt(p)
	num := new(big.Int).Mod(r.Num(), pBig)
	den := new(big.Int).Mod(r.Denom(), pBig)
	if den.Sign() == 0 {
		return 0, false
	}
	inv := new(big.Int).ModInverse(den, pBig)
	if inv == nil {
		return 0, false
	}
	v := new(big.Int).Mul(num, inv)
	v.Mod(v, pBig)
	return v.Int64(), true
}

// evalKElemAtRootModP evaluates a K = Q[z]/(P) element (RationalFunc in zVar with rational
// coefficients) at z = zbar in F_p.
func evalKElemAtRootModP(e *polynomial.RationalFunc, zVar string, zbar, p int64) (int64, bool) {
	if e == nil || e.IsZero() {
		return 0, true
	}
	numC, _, ok := integerCoeffsModP(e.Num, zVar, p)
	if !ok {
		return 0, false
	}
	num := evalCoeffsModP(numC, zbar, p)
	if e.Den == nil || e.Den.IsOne() {
		return num, true
	}
	denC, _, ok := integerCoeffsModP(e.Den, zVar, p)
	if !ok {
		return 0, false
	}
	den := evalCoeffsModP(denC, zbar, p)
	dinv, ok := modInverseFp(den, p)
	if !ok {
		return 0, false
	}
	return modFp(num*dinv, p), true
}

// distinctRootsModP returns the distinct roots of P (PolyMV in zVar, rational coeffs) in F_p,
// and whether P is squarefree mod p (separable -> the prime p is unramified in K). ok=false
// if the reduction is ill-defined (denominator/degree issues) or P is not degree-preserving.
func distinctRootsModP(P *polynomial.PolyMV, zVar string, p int64) (roots []int64, squarefree bool, ok bool) {
	coeffs, deg, okc := integerCoeffsModP(P, zVar, p)
	if !okc || deg < 1 {
		return nil, false, false
	}
	// Count root multiplicities by evaluation + derivative (separable iff no shared root
	// with the formal derivative). For small p, just check each root's multiplicity via the
	// derivative value.
	deriv := make([]int64, 0, deg)
	for i := 1; i <= deg; i++ {
		if i < len(coeffs) {
			deriv = append(deriv, modFp(int64(i)*coeffs[i], p))
		} else {
			deriv = append(deriv, 0)
		}
	}
	sf := true
	for z := int64(0); z < p; z++ {
		if evalCoeffsModP(coeffs, z, p) != 0 {
			continue
		}
		roots = append(roots, z)
		if evalCoeffsModP(deriv, z, p) == 0 {
			sf = false // shared root with derivative => repeated => ramified
		}
	}
	return roots, sf, true
}

// genus1WeierstrassModel describes a birational map from y^3 = M(x) to E: Y^2 = X^3 + curveB
// (a_ec = 0 in every supported model), specialized by `kind`:
//
//	direct  (M monic deg 2):        (X, Y) = (y,        x + shift),  curveB = b^2/4 - c
//	squared (M = (x^2+qb x+qc)^2):  (X, Y) = (q(x)/y,   x + shift),  q = x^2+qb x+qc
//	cubic   (M monic deg 3, root r):(X, Y) = (4C·y/x',  4C(2C+B·x')/x'),  x' = x - r
//	                                 curveB = 16 C^2 (B^2 - 4C),  B = 3r+a2, C = 3r^2+2 a2 r + a1
type genus1WeierstrassModel struct {
	kind       int // 0 direct, 1 squared, 2 cubic, 3 sqrt-of-cubic
	curveB     *big.Rat
	yScale     *big.Rat // cubic: original y = yScale*y_normalized
	shift      *big.Rat // direct/squared
	qb, qc     *big.Rat // squared: q = x^2 + qb x + qc
	cr, cB, cC *big.Rat // cubic: root r, and B, C

	// coordScale is the factor c in the sqrt-cubic normalisation X = c*x, Y = c*y that turns a
	// NON-monic cubic radicand into a monic one (see weierstrassSqrtCubicModel). nil means 1,
	// which is the identity and the only value the other model kinds use.
	coordScale *big.Rat

	// cubicK is non-nil exactly for kind g1ModelCubicOverK: the constants of the cubic model as
	// elements of a number field E (Ferratica-y7kl). The rational fields above (curveB, cr,
	// cB, cC, yScale) are unused for that kind and stay nil, so code written for the rational
	// cubic model cannot silently read them: it declines on the kind instead.
	cubicK *cubicModelOverK
}

// cubicModelOverK holds the birational map from y^3 = M(x), deg M = 3, to a Weierstrass curve
// when a root r of M lies in a number field E (the SplitField sf every vector below lives in) but
// NOT in Q, or when the leading coefficient a3 of M is not a rational cube.
//
// Writing M = a3·x'·(x'^2 + B x' + C) with x' = x − r, B = 3r + a2/a3, C = 3r^2 + 2(a2/a3) r + a1/a3
// (C = M'(r)/a3, nonzero exactly when r is a simple root), put w = y/x' and s = 1/x'. Then
// w^3 = a3·(1 + B s + C s^2), a quadratic in s whose discriminant is
//
//	v^2 = 4·a3·C·w^3 + a3^2·(B^2 − 4C),   v = a3·(2C + B x')/x'.
//
// Scaling by κ = 4·a3·C gives, over ANY field of characteristic 0,
//
//	X = κ·w = 4 a3 C·y/x',   Y = κ·v = 4 a3^2 C·(2C + B x')/x',   Y^2 = X^3 + 16 a3^4 C^2 (B^2 − 4C).
//
// The point (r, 0), a flex of the plane cubic, goes to the origin O. For a3 = 1 this is exactly the
// rational cubic model (X = 4C·y/x', Y = 4C(2C + B x')/x'). No cube root of a3 is taken, which is why
// a leading coefficient that is not a cube needs no separate scale here.
//
// Only the point map and the pullback of Miller's line functions change relative to the rational
// model. The chord-tangent law (Silverman III.2.3) and Miller's line functions h_{P,Q} (Silverman
// XI.8.1) use the curve constant nowhere: they read point coordinates only.
type cubicModelOverK struct {
	a3      *big.Rat
	r, B, C []*big.Rat
	curveB  []*big.Rat // 16 a3^4 C^2 (B^2 − 4C)
	kappa   []*big.Rat // 4 a3 C            (X = kappa·y/x')
	eta0    []*big.Rat // 8 a3^2 C^2        (Y = (eta0 + eta1·x')/x')
	eta1    []*big.Rat // 4 a3^2 C B
}

// curveBVec returns the Weierstrass constant b of Y^2 = X^3 + b as an element of sf.
func (m *genus1WeierstrassModel) curveBVec(sf *polynomial.SplitField) []*big.Rat {
	if m != nil && m.cubicK != nil {
		return m.cubicK.curveB
	}
	return kConst(sf, m.curveB)
}

// buildCubicModelOverK builds the model of y^3 = M(x) for a root r ∈ E of M, r given as an element
// of sf. It is exact: r is re-verified to be a root of M in sf, and the root must be SIMPLE (C ≠ 0).
// ok=false is a decline (M not a cubic over Q, r not a root, or a repeated root).
func buildCubicModelOverK(sf *polynomial.SplitField, M *polynomial.PolyMV, xVar string, r []*big.Rat) (*genus1WeierstrassModel, bool) {
	if sf == nil || M == nil || len(r) != sf.Dim {
		return nil, false
	}
	coeffs, ok := polyCoeffsOverQ(M, xVar)
	if !ok {
		return nil, false
	}
	get := func(i int) *big.Rat {
		if v, found := coeffs[i]; found && v != nil {
			return v
		}
		return new(big.Rat)
	}
	for deg, c := range coeffs {
		if deg > 3 && c != nil && c.Sign() != 0 {
			return nil, false
		}
	}
	a3 := get(3)
	if a3.Sign() == 0 {
		return nil, false
	}
	// M(r) = 0 in E, by Horner.
	acc := sf.Scalar(new(big.Rat))
	for i := 3; i >= 0; i-- {
		prod, okm := sf.Mul(acc, r)
		if !okm {
			return nil, false
		}
		acc = kVecAdd(prod, kConst(sf, get(i)))
	}
	if !sf.IsZeroVec(acc) {
		return nil, false
	}
	a2n := new(big.Rat).Quo(get(2), a3)
	a1n := new(big.Rat).Quo(get(1), a3)
	r2, okm := sf.Mul(r, r)
	if !okm {
		return nil, false
	}
	B := kVecAdd(kVecScale(big.NewRat(3, 1), r), kConst(sf, a2n))
	C := kVecAdd(kVecAdd(kVecScale(big.NewRat(3, 1), r2), kVecScale(new(big.Rat).Mul(big.NewRat(2, 1), a2n), r)), kConst(sf, a1n))
	if sf.IsZeroVec(C) {
		return nil, false // a repeated root: C = M'(r)/a3 = 0 and the model degenerates
	}
	B2, okB := sf.Mul(B, B)
	C2, okC := sf.Mul(C, C)
	if !okB || !okC {
		return nil, false
	}
	disc := kVecSub(B2, kVecScale(big.NewRat(4, 1), C)) // B^2 − 4C
	a3sq := new(big.Rat).Mul(a3, a3)
	a3four := new(big.Rat).Mul(a3sq, a3sq)
	c2disc, okD := sf.Mul(C2, disc)
	cB, okCB := sf.Mul(C, B)
	if !okD || !okCB {
		return nil, false
	}
	return &genus1WeierstrassModel{
		kind: g1ModelCubicOverK,
		cubicK: &cubicModelOverK{
			a3:     new(big.Rat).Set(a3),
			r:      r,
			B:      B,
			C:      C,
			curveB: kVecScale(new(big.Rat).Mul(big.NewRat(16, 1), a3four), c2disc),
			kappa:  kVecScale(new(big.Rat).Mul(big.NewRat(4, 1), a3), C),
			eta0:   kVecScale(new(big.Rat).Mul(big.NewRat(8, 1), a3sq), C2),
			eta1:   kVecScale(new(big.Rat).Mul(big.NewRat(4, 1), a3sq), cB),
		},
	}, true
}

// modelCoordScale returns the coordinate scale c, defaulting to 1.
func (m *genus1WeierstrassModel) modelCoordScale() *big.Rat {
	if m == nil || m.coordScale == nil {
		return big.NewRat(1, 1)
	}
	return new(big.Rat).Set(m.coordScale)
}

const (
	g1ModelDirect  = 0
	g1ModelSquared = 1
	g1ModelCubic   = 2

	// g1ModelSqrtCubic is y^2 = monic cubic — a SQUARE root of a cubic, which is already a
	// Weierstrass curve. The three kinds above all describe a CUBIC radical y^3 = M (see
	// weierstrassDeg2Model, whose map X=y, Y=x+shift gives Y^2 = X^3 + k only when y is a cube
	// root), so none of them models y^2 = x^3 + 1 and the chooser silently fell through to the
	// cubic branch, producing curveB = -432 for a curve whose actual constant is 1.
	g1ModelSqrtCubic = 3

	// g1ModelCubicOverK is the cubic model with its root r (and so B, C and the Weierstrass
	// constant) in a number field rather than in Q; see cubicModelOverK. It is built only by
	// buildCubicModelOverK, never by buildGenus1WeierstrassModel, so every consumer that predates it
	// (all of which read the rational cr/cB/cC) declines on the kind instead of reading nil.
	g1ModelCubicOverK = 4
)

// buildGenus1WeierstrassModel selects a supported model for y^3 = M(x). ok=false when M's
// shape is out of scope (so no certificate, never a wrong one).
func buildGenus1WeierstrassModel(M *polynomial.PolyMV, xVar string) (*genus1WeierstrassModel, bool) {
	return buildGenus1WeierstrassModelForDegree(M, xVar, 0)
}

// buildGenus1WeierstrassModelForDegree selects the Weierstrass model for y^extDeg = M(x).
//
// The extension degree MATTERS and used to be unavailable here: every model below except
// g1ModelSqrtCubic describes a cubic radical, so passing a square-root curve produced a
// confidently wrong model rather than a decline. extDeg == 2 therefore takes the square-root
// branch only; extDeg == 3 (or 0, meaning "unspecified", which preserves the historic
// behaviour for existing callers) takes the cubic-radical branches.
//
// A new branch that covers another radicand degree must also widen
// placeReductionModelPossibleForShape (residue_divisor_reduction.go), which the parametric place
// reduction uses to decline before its search when no branch here can apply.
func buildGenus1WeierstrassModelForDegree(M *polynomial.PolyMV, xVar string, extDeg int) (*genus1WeierstrassModel, bool) {
	if extDeg == 2 {
		if shift, curveB, scale, ok := weierstrassSqrtCubicModel(M, xVar); ok {
			return &genus1WeierstrassModel{
				kind:       g1ModelSqrtCubic,
				curveB:     curveB,
				shift:      shift,
				coordScale: scale,
			}, true
		}
		return nil, false
	}
	if k, shift, ok := weierstrassDeg2Model(M, xVar); ok {
		return &genus1WeierstrassModel{
			kind:   g1ModelDirect,
			curveB: new(big.Rat).Neg(k), // E: Y^2 = X^3 - k
			shift:  shift,
		}, true
	}
	if b, c, ok := monicQuadraticSqrt(M, xVar); ok {
		k := new(big.Rat).Sub(c, new(big.Rat).Quo(new(big.Rat).Mul(b, b), big.NewRat(4, 1)))
		return &genus1WeierstrassModel{
			kind:   g1ModelSquared,
			curveB: new(big.Rat).Neg(k),
			shift:  new(big.Rat).Quo(b, big.NewRat(2, 1)),
			qb:     b,
			qc:     c,
		}, true
	}
	if normalized, yScale, ok := normalizeCubicLeadingCube(M, xVar); ok {
		r, B, C, ok := monicCubicRationalRoot(normalized, xVar)
		if !ok {
			return nil, false
		}
		// curveB = 16 C^2 (B^2 - 4C).
		curveB := new(big.Rat).Mul(big.NewRat(16, 1), new(big.Rat).Mul(
			new(big.Rat).Mul(C, C),
			new(big.Rat).Sub(new(big.Rat).Mul(B, B), new(big.Rat).Mul(big.NewRat(4, 1), C))))
		return &genus1WeierstrassModel{
			kind:   g1ModelCubic,
			curveB: curveB,
			yScale: yScale,
			cr:     r,
			cB:     B,
			cC:     C,
		}, true
	}
	return nil, false
}

// normalizeCubicLeadingCube turns y^3=M(x), deg M=3, into the monic model
// y_n^3=M(x)/a_3 whenever a_3=s^3 is an exact rational cube, using y=s*y_n.
// This is an exact function-field isomorphism; no algebraic constant is introduced.
func normalizeCubicLeadingCube(M *polynomial.PolyMV, xVar string) (*polynomial.PolyMV, *big.Rat, bool) {
	coeffs, ok := polyCoeffsOverQ(M, xVar)
	if !ok {
		return nil, nil, false
	}
	a3, ok := coeffs[3]
	if !ok || a3 == nil || a3.Sign() == 0 {
		return nil, nil, false
	}
	for degree, coeff := range coeffs {
		if degree > 3 && coeff != nil && coeff.Sign() != 0 {
			return nil, nil, false
		}
	}
	scale, ok := exactRationalCubeRoot(a3)
	if !ok {
		return nil, nil, false
	}
	out := polynomial.NewPolyConst(big.NewRat(0, 1))
	x := polynomial.NewPolyVar(xVar)
	xPow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for i := 0; i <= 3; i++ {
		if c := coeffs[i]; c != nil && c.Sign() != 0 {
			out = out.Add(polynomial.NewPolyConst(new(big.Rat).Quo(c, a3)).Mul(xPow))
		}
		if i < 3 {
			xPow = xPow.Mul(x)
		}
	}
	return out, scale, true
}

func exactRationalCubeRoot(r *big.Rat) (*big.Rat, bool) {
	if r == nil {
		return nil, false
	}
	num, okNum := exactIntegerCubeRoot(r.Num())
	den, okDen := exactIntegerCubeRoot(r.Denom())
	if !okNum || !okDen {
		return nil, false
	}
	return new(big.Rat).SetFrac(num, den), true
}

func exactIntegerCubeRoot(n *big.Int) (*big.Int, bool) {
	if n == nil {
		return nil, false
	}
	if n.Sign() == 0 {
		return big.NewInt(0), true
	}
	sign := n.Sign()
	target := new(big.Int).Abs(new(big.Int).Set(n))
	high := new(big.Int).Lsh(big.NewInt(1), uint((target.BitLen()+2)/3+1))
	low := big.NewInt(0)
	one := big.NewInt(1)
	for low.Cmp(high) <= 0 {
		mid := new(big.Int).Rsh(new(big.Int).Add(low, high), 1)
		cube := new(big.Int).Mul(mid, mid)
		cube.Mul(cube, mid)
		switch cube.Cmp(target) {
		case 0:
			if sign < 0 {
				mid.Neg(mid)
			}
			return mid, true
		case -1:
			low = new(big.Int).Add(mid, one)
		default:
			high = new(big.Int).Sub(mid, one)
		}
	}
	return nil, false
}

// pointModP applies the model's birational map to a reduced affine place (x, y) = (rhoMod,
// ryMod) in F_p, returning the corresponding E(F_p) point. ok=false when the map is
// undefined at this reduction (y = 0 in the squared model; x = r in the cubic model; a
// non-invertible denominator).
func (m *genus1WeierstrassModel) pointModP(rhoMod, ryMod, p int64) (ecPointFp, bool) {
	switch m.kind {
	case g1ModelSqrtCubic:
		// y^2 = monic cubic is already a Weierstrass curve, so the reduction of the map is the
		// reduction of the depressing shift alone: X = x + shift, Y = y. The coordinates are NOT
		// swapped here, unlike the three cubic-radical models below, and the map is defined at
		// every good prime because it has no denominator.
		//
		// This case is required by Trager's good-reduction torsion procedure (Ch. 6, Thm 6.4):
		// every characteristic-zero model admitted by the torsion pipeline must have a matching
		// reduction map, or its divisors silently fail to reduce and no order can be determined.
		shMod, ok := ratModP(m.shift, p)
		if !ok {
			return ecPointFp{}, false
		}
		// With a non-monic radicand the model is reached by X = c*x, Y = c*y before the
		// depressing shift (coordScale); c = 1 leaves this identical to the monic case.
		cMod, okc := ratModP(m.modelCoordScale(), p)
		if !okc {
			return ecPointFp{}, false
		}
		return ecPointFp{
			x: modFp(modFp(cMod*modFp(rhoMod, p), p)+shMod, p),
			y: modFp(cMod*modFp(ryMod, p), p),
		}, true
	case g1ModelDirect:
		shMod, ok := ratModP(m.shift, p)
		if !ok {
			return ecPointFp{}, false
		}
		return ecPointFp{x: ryMod, y: modFp(rhoMod+shMod, p)}, true
	case g1ModelSquared:
		if ryMod == 0 {
			return ecPointFp{}, false
		}
		shMod, ok1 := ratModP(m.shift, p)
		qbMod, ok2 := ratModP(m.qb, p)
		qcMod, ok3 := ratModP(m.qc, p)
		if !ok1 || !ok2 || !ok3 {
			return ecPointFp{}, false
		}
		ryInv, ok := modInverseFp(ryMod, p)
		if !ok {
			return ecPointFp{}, false
		}
		qVal := modFp(modFp(rhoMod*rhoMod, p)+modFp(qbMod*rhoMod, p)+qcMod, p)
		return ecPointFp{x: modFp(qVal*ryInv, p), y: modFp(rhoMod+shMod, p)}, true
	case g1ModelCubic:
		rMod, ok1 := ratModP(m.cr, p)
		BMod, ok2 := ratModP(m.cB, p)
		CMod, ok3 := ratModP(m.cC, p)
		yScale := m.yScale
		if yScale == nil || yScale.Sign() == 0 {
			yScale = big.NewRat(1, 1)
		}
		yScaleMod, ok4 := ratModP(yScale, p)
		if !ok1 || !ok2 || !ok3 || !ok4 {
			return ecPointFp{}, false
		}
		xp := modFp(rhoMod-rMod, p) // x' = x - r
		if xp == 0 {
			return ecPointFp{}, false // residue place sits at the rational root
		}
		xpInv, ok := modInverseFp(xp, p)
		if !ok {
			return ecPointFp{}, false
		}
		fourC := modFp(4*CMod, p)
		yScaleInv, ok := modInverseFp(yScaleMod, p)
		if !ok {
			return ecPointFp{}, false
		}
		// X = 4C (y/yScale) / x'.
		X := modFp(modFp(modFp(fourC*ryMod, p)*yScaleInv%p, p)*xpInv%p, p)
		// Y = 4C (2C + B x') / x'.
		inner := modFp(modFp(2*CMod, p)+modFp(BMod*xp, p), p)
		Y := modFp(modFp(fourC*inner, p)*xpInv%p, p)
		return ecPointFp{x: X, y: Y}, true
	}
	return ecPointFp{}, false
}

// monicCubicRationalRoot detects M monic of degree 3 with a SIMPLE rational root r, returning
// (r, B, C) with B = 3r + a2, C = 3r^2 + 2 a2 r + a1 = g'(r) (C != 0 <=> simple root). The
// translation x -> x + r brings y^3 = M to y^3 = x^3 + B x^2 + C x. ok=false otherwise.
func monicCubicRationalRoot(M *polynomial.PolyMV, xVar string) (r, B, C *big.Rat, ok bool) {
	coeffs, okc := polyCoeffsOverQ(M, xVar)
	if !okc {
		return nil, nil, nil, false
	}
	get := func(i int) *big.Rat {
		if v, found := coeffs[i]; found {
			return v
		}
		return new(big.Rat)
	}
	if get(3).Cmp(big.NewRat(1, 1)) != 0 {
		return nil, nil, nil, false // require monic degree 3
	}
	for i := 4; i <= 8; i++ {
		if v, found := coeffs[i]; found && v.Sign() != 0 {
			return nil, nil, nil, false
		}
	}
	a2, a1, a0 := get(2), get(1), get(0)
	// Find a rational root via the factorization of M over Q.
	Mpof, err := polynomial.PolyMVToPolyOverFieldByVar(M, xVar)
	if err != nil || Mpof == nil {
		return nil, nil, nil, false
	}
	factors, err := polynomial.FactorUnivariateQ(Mpof)
	if err != nil {
		return nil, nil, nil, false
	}
	var root *big.Rat
	for _, fa := range factors {
		if fa == nil || fa.Degree() != 1 {
			continue
		}
		roots, rerr := extractRootsOfFactor(fa)
		if rerr != nil || len(roots) == 0 {
			continue
		}
		if rr, okr := ratFromConstRationalFunc(roots[0]); okr {
			root = rr
			break
		}
	}
	if root == nil {
		return nil, nil, nil, false // no rational root (infinity-based model not built)
	}
	// B = 3r + a2; C = g'(r) = 3 r^2 + 2 a2 r + a1.
	rr := root
	B = new(big.Rat).Add(new(big.Rat).Mul(big.NewRat(3, 1), rr), a2)
	C = new(big.Rat).Add(
		new(big.Rat).Add(
			new(big.Rat).Mul(big.NewRat(3, 1), new(big.Rat).Mul(rr, rr)),
			new(big.Rat).Mul(new(big.Rat).Mul(big.NewRat(2, 1), a2), rr)),
		a1)
	if C.Sign() == 0 {
		return nil, nil, nil, false // double root: C = 0, model degenerates
	}
	_ = a0
	return rr, B, C, true
}

// certifyResidueClassNonTorsionDeg2 attempts a sound non-torsion certificate for the class
// [π − O] of the place π = (rho(z), r(z)) over K = Q[z]/(P), P(z) of degree >= 2, using
// conjugate reductions at split good primes. model must be the curve's OWN Weierstrass model, as
// placeReductionModel builds it from the extension: the monic binomial y^d − M(x) for d = 2
// (y² = cubic) or d = 3 (direct, squared and plane-cubic models). The cubic-radical models are
// wrong for a square root, so a model built without the extension degree describes another curve
// (audit 2026-10-19). Returns (cert, true) on success; (nil, false) when no witness is found
// within the prime budget or the model is missing — never a wrong certificate.
//
// The certificate is a FACT about one place class. Whether it proves the integral non-elementary
// depends on the Q-linear relations among the residues (Trager Ch.5, printed p.278), which the
// caller settles separately (residue_orbit_relation_module.go).
func certifyResidueClassNonTorsionDeg2(
	P *polynomial.PolyOverField,
	model *genus1WeierstrassModel,
	rho, r *polynomial.RationalFunc,
) (*NonTorsionCertificate, bool) {
	if P == nil || P.Degree() < 2 || P.Var == "" || rho == nil || r == nil || !orbitCertificateModel(model) {
		return nil, false
	}
	// Genus-1 Weierstrass model: E: Y^2 = X^3 + curveB (a_ec = 0 in every model here).
	curveB := model.curveB
	zVar := P.Var
	Pmv := P.ToPolyMV()

	// Try good split primes.
	primeBudget := 60
	tried := 0
	for p := int64(5); tried < primeBudget && p < 100000; p = nextPrimeInt64(p + 1) {
		// Good reduction for E: Y^2 = X^3 + curveB (disc -432 curveB^2): p >= 5 and curveB != 0.
		bMod, okb := ratModP(curveB, p)
		if !okb || !ecGoodReductionMordellK(bMod, p) {
			continue
		}
		tried++
		roots, squarefree, okr := distinctRootsModP(Pmv, zVar, p)
		if !okr || !squarefree || len(roots) < 2 {
			continue // need >= 2 distinct linear roots and unramified (separable)
		}
		a, bEc := int64(0), bMod
		type rootOrder struct {
			z   int64
			ord int64
		}
		var orders []rootOrder
		bad := false
		for _, zbar := range roots {
			ord, oko := residuePlaceOrderModP(model, rho, r, zVar, zbar, bEc, p)
			if !oko {
				bad = true
				break
			}
			orders = append(orders, rootOrder{z: zbar, ord: ord})
		}
		if bad || len(orders) < 2 {
			continue
		}
		// Two conjugate reductions with different orders => non-torsion (reduction injective
		// on torsion at unramified good primes, p >= 3).
		for i := 0; i < len(orders); i++ {
			for j := i + 1; j < len(orders); j++ {
				if orders[i].ord != orders[j].ord {
					return &NonTorsionCertificate{
						Prime:      p,
						RootA:      orders[i].z,
						RootB:      orders[j].z,
						OrderA:     orders[i].ord,
						OrderB:     orders[j].ord,
						GroupOrder: weierstrassOrderModP(a, bEc, p),
						FactorDeg:  P.Degree(),
						CurveK:     new(big.Rat).Set(curveB),
						Description: fmt.Sprintf(
							"residue divisor class is non-torsion over the degree-%d residue field: at the good unramified prime p=%d two conjugate reductions of the SAME class have different orders %d and %d, and reduction is injective on torsion at such primes, so the class cannot be torsion. (A full non-elementary VERDICT additionally requires the residue-lattice check that no Q-linear combination with other residues' divisors is torsion — Schultz §2; this object certifies only the class's non-torsion, which is the key input to that check.)",
							P.Degree(), p, orders[i].ord, orders[j].ord),
					}, true
				}
			}
		}
	}
	return nil, false
}

// residuePlaceOrderModP returns the order in E(F_p) of the reduction of the place class
// [π − O], π = (rho(z), r(z)), at the degree-1 prime of K = Q[z]/(P) where z ≡ zbar, on the
// Weierstrass model E: Y² = X³ + b (b = bMod). ok=false when a coordinate is not integral there or
// the reduced point is not on the curve.
func residuePlaceOrderModP(model *genus1WeierstrassModel, rho, r *polynomial.RationalFunc, zVar string, zbar, bMod, p int64) (int64, bool) {
	rhoMod, ok1 := evalKElemAtRootModP(rho, zVar, zbar, p)
	ryMod, ok2 := evalKElemAtRootModP(r, zVar, zbar, p)
	if !ok1 || !ok2 {
		return 0, false
	}
	Pt, okPt := model.pointModP(rhoMod, ryMod, p)
	if !okPt || !ecIsOnCurveFp(Pt, 0, bMod, p) {
		return 0, false
	}
	return ecPointOrderFp(Pt, 0, bMod, p)
}

// orbitCertificateModel reports whether model is one the conjugate-reduction certificates can
// reduce: a rational Weierstrass model of a monic binomial curve (direct, squared, plane-cubic or
// sqrt-cubic). The number-field cubic model has no rational reduction map here.
func orbitCertificateModel(model *genus1WeierstrassModel) bool {
	if model == nil || model.curveB == nil {
		return false
	}
	switch model.kind {
	case g1ModelDirect, g1ModelSquared, g1ModelCubic, g1ModelSqrtCubic:
		return true
	}
	return false
}

// extensionRadicand extracts M(x) from a pure-binomial superelliptic minimal polynomial
// y^D - M(x) (the constant-in-y coefficient is -M). ok=false unless the minimal polynomial
// is exactly a binomial y^D + (rational poly in x) with that poly's denominator 1.
func extensionRadicand(ext *AlgebraicExtension) (*polynomial.PolyMV, bool) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, false
	}
	mp := ext.MinimalPoly
	// Exactly one y-term (the leading y^D) plus the constant-in-y term.
	if mp.Head == nil || mp.Head.Next != nil {
		return nil, false
	}
	if mp.Const == nil || mp.Const.IsZero() {
		return nil, false
	}
	mrf := mp.Const.Neg()
	if mrf == nil || mrf.Den == nil || !mrf.Den.IsOne() {
		return nil, false
	}
	return mrf.Num, true
}

// residueOrbitLatticeIsolated reports (conservatively, SOUNDLY) whether factor P's residue
// orbit is the ONLY source of nonzero residues — the provably-sound, RANK-INDEPENDENT case in
// which [D_P] non-torsion => the integral is non-elementary.
//
// Why only this case: the elementarity condition (Schultz eq. 3.4) is that for each Q-basis
// direction of the residue span, the corresponding integer combination of residue divisors is
// torsion. A SINGLE orbit's only residue relation is its trace Σσ(c_P) = (a rational) — a
// relation with the CONSTANT 1, not with any other residue divisor — so it introduces no
// coupling: the c_P-direction condition is exactly "[D_P] torsion", and non-torsion =>
// non-elementary, with NO dependence on the curve's Mordell-Weil rank.
//
// The earlier "every other factor has degree 1" criterion was UNSOUND for positive-rank
// curves: a nonzero rational residue r couples via the trace (e.g. Σσ(c_P) = λ·r), making the
// c_P-direction condition "m·[D_P] - n·[D_r] torsion"; if [D_r] is non-torsion (possible when
// the curve has positive rank) this can hold with [D_P] non-torsion, i.e. the integral can be
// ELEMENTARY though [D_P] is not torsion. Since we do not compute the rank, we must exclude
// any other nonzero-residue factor. (Multi-orbit cases need the explicit residue-lattice
// combination certificate — plan item 2 proper.)
func residueOrbitLatticeIsolated(P *polynomial.PolyOverField, allFactors []*polynomial.PolyOverField) bool {
	if P == nil || P.Degree() < 2 {
		return false
	}
	for _, Q := range allFactors {
		if Q == nil || Q == P || Q.String() == P.String() {
			continue
		}
		if factorHasNonzeroResidue(Q) {
			return false // another orbit's divisor could couple; not provably isolated
		}
	}
	return true
}

// factorHasNonzeroResidue reports whether an irreducible residue-polynomial factor Q
// contributes a NONZERO residue, i.e. Q has a nonzero root. The only residue factor with no
// nonzero root is z itself (root 0, which contributes no logarithmic term); constants
// contribute nothing.
func factorHasNonzeroResidue(Q *polynomial.PolyOverField) bool {
	if Q == nil || Q.Degree() <= 0 {
		return false
	}
	// Q has a nonzero root unless Q = c·z (degree 1 with zero constant term).
	if Q.Degree() == 1 {
		if Q.Const == nil || Q.Const.IsZero() {
			return false // Q = c·z, root 0
		}
	}
	return true
}

// residueOrbitsTracelessFieldDisjoint reports (SOUNDLY) whether factor P's splitting field
// L_P is linearly disjoint over Q from every OTHER degree-≥2 nonzero-residue orbit's
// splitting field. This is the gate that upgrades "P's TRACELESS part is non-torsion" into a
// non-elementary verdict: by the Galois argument (Schultz §2-4), cross-orbit residue
// Q-relations occur only through the rational/trace direction, so when L_P is disjoint from
// the compositum of the other orbits' fields, P's traceless part is Q-isolated — no
// residue-lattice combination can rescue elementarity, regardless of Mordell-Weil rank.
//
// Sound criterion (ramification + Minkowski): the primes ramifying in the splitting field of
// an integer factor f all divide BOTH Res(f, f') and Res(f*, f*') where f* is the reciprocal
// (reversed coefficients) — Res(f,f') = ±disc(f)·lc(f) captures primes(disc f)∪primes(lc f),
// and intersecting with the reciprocal's set drops the spurious lc-only primes (a prime that
// divides lc but not the field discriminant is unramified and absent from the reciprocal's
// set). So r_P := gcd(Res(f_P,f_P'), Res(f_P*,f_P*')) has a prime set CONTAINING the ramified
// primes of L_P. If r_P and r_Q are coprime for every other deg-≥2 orbit Q, their ramified
// sets are disjoint ⇒ L_P ∩ L_Q is unramified everywhere ⇒ = Q (Minkowski: ℚ has no
// nontrivial everywhere-unramified extension). Degree-1 (rational) residues couple only via
// the trace, which the traceless part removes, so they are skipped. Conservative: any shared
// prime ⇒ decline (no false disjointness ⇒ no false non-elementary verdict).
func residueOrbitsTracelessFieldDisjoint(P *polynomial.PolyOverField, allFactors []*polynomial.PolyOverField) bool {
	if P == nil || P.Degree() < 2 {
		return false
	}
	rP, ok := ramifiedPrimeSupersetInt(P)
	if !ok {
		return false
	}
	one := big.NewInt(1)
	for _, Q := range allFactors {
		if Q == nil || Q == P || Q.String() == P.String() {
			continue
		}
		if Q.Degree() < 2 || !factorHasNonzeroResidue(Q) {
			continue // deg-1 rational residues couple only via the trace (handled by tracelessness)
		}
		rQ, okQ := ramifiedPrimeSupersetInt(Q)
		if !okQ {
			return false // cannot bound Q's ramification ⇒ cannot certify disjointness
		}
		g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(rP), new(big.Int).Abs(rQ))
		if g.Cmp(one) != 0 {
			return false // a shared (potentially) ramified prime: not provably disjoint
		}
	}
	return true
}

// ramifiedPrimeSupersetInt returns an integer whose prime divisors form a SOUND superset of
// the primes ramifying in the splitting field of factor P: gcd(Res(P,P'), Res(P*,P*')) with
// P* the reciprocal polynomial. Returns ok=false when coefficients are not extractable.
func ramifiedPrimeSupersetInt(P *polynomial.PolyOverField) (*big.Int, bool) {
	c, ok := factorPrimitiveIntCoeffs(P)
	if !ok || len(c) < 2 {
		return nil, false
	}
	r1, ok1 := resultantWithDerivInt(c)
	r2, ok2 := resultantWithDerivInt(reverseBigInts(c))
	if !ok1 || !ok2 || r1.Sign() == 0 || r2.Sign() == 0 {
		return nil, false
	}
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(r1), new(big.Int).Abs(r2))
	if g.Sign() == 0 {
		return nil, false
	}
	return g, true
}

// factorPrimitiveIntCoeffs extracts the coefficients of a univariate PolyOverField (rational
// constant coefficients) as a primitive integer slice indexed by degree (content 1).
func factorPrimitiveIntCoeffs(P *polynomial.PolyOverField) ([]*big.Int, bool) {
	if P == nil {
		return nil, false
	}
	n := P.Degree()
	if n < 1 {
		return nil, false
	}
	rats := make([]*big.Rat, n+1)
	for i := range rats {
		rats[i] = new(big.Rat)
	}
	if P.Const != nil {
		if v := rationalFuncToConstRat(P.Const); v != nil {
			rats[0] = v
		} else {
			return nil, false
		}
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > n || t.Coeff == nil {
			return nil, false
		}
		v := rationalFuncToConstRat(t.Coeff)
		if v == nil {
			return nil, false
		}
		rats[t.Exp] = v
	}
	// Clear denominators (×lcm) then divide by the gcd of numerators (content).
	lcm := big.NewInt(1)
	for _, r := range rats {
		lcm = lcmBig(lcm, r.Denom())
	}
	ints := make([]*big.Int, n+1)
	content := new(big.Int)
	for i, r := range rats {
		num := new(big.Int).Mul(r.Num(), new(big.Int).Quo(lcm, r.Denom()))
		ints[i] = num
		content.GCD(nil, nil, content, new(big.Int).Abs(num))
	}
	if content.Sign() == 0 {
		return nil, false
	}
	for i := range ints {
		ints[i].Quo(ints[i], content)
	}
	return ints, true
}

// resultantWithDerivInt returns disc(f)·lc(f) (= ±Res(f, f')) as an integer for an integer
// polynomial f given by coefficients c (index = degree). Its prime divisors are exactly
// primes(disc f) ∪ primes(lc f). Uses polynomial.ComputeDiscriminant (the tested resultant
// path) rather than the subresultant-normalized ResultantPolyMV.
func resultantWithDerivInt(c []*big.Int) (*big.Int, bool) {
	n := len(c) - 1
	for n > 0 && c[n].Sign() == 0 {
		n--
	}
	if n < 1 {
		return nil, false
	}
	zVar := "zRam"
	fmv := polynomial.NewPolyZero()
	for i := 0; i <= n; i++ {
		if c[i].Sign() != 0 {
			fmv = fmv.Add(polynomial.NewPolyConst(new(big.Rat).SetInt(c[i])).Mul(polynomial.NewPolyMVTerm(zVar, i)))
		}
	}
	fpof, err := polynomial.PolyMVToPolyOverFieldByVar(fmv, zVar)
	if err != nil || fpof == nil {
		return nil, false
	}
	disc, err := polynomial.ComputeDiscriminant(fpof)
	if err != nil || disc == nil {
		return nil, false
	}
	dr := rationalFuncToConstRat(disc)
	lc := rationalFuncToConstRat(fpof.LeadingCoeff())
	if dr == nil || lc == nil {
		return nil, false
	}
	discLc := new(big.Rat).Mul(dr, lc)
	if discLc.Sign() == 0 || discLc.Denom().Cmp(big.NewInt(1)) != 0 {
		return nil, false
	}
	return new(big.Int).Set(discLc.Num()), true
}

func reverseBigInts(c []*big.Int) []*big.Int {
	out := make([]*big.Int, len(c))
	for i := range c {
		out[i] = new(big.Int).Set(c[len(c)-1-i])
	}
	return out
}

func lcmBig(a, b *big.Int) *big.Int {
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(1)
	}
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(a), new(big.Int).Abs(b))
	l := new(big.Int).Mul(new(big.Int).Abs(a), new(big.Int).Abs(b))
	return l.Quo(l, g)
}

// ecGoodReductionMordellK reports whether p (>= 5) is a prime of good reduction for
// E: Y^2 = X^3 - k mod p, i.e. p does not divide Δ = -432 k^2 (so p ∤ 2,3 and k ≢ 0).
func ecGoodReductionMordellK(kMod, p int64) bool {
	if p < 5 {
		return false
	}
	if kMod%p == 0 {
		return false // k ≡ 0: the reduced curve Y^2=X^3 is singular
	}
	// 432 = 2^4·3^3; p >= 5 already excludes 2,3.
	return true
}

// twoPrimeOrdersForceNonTorsion implements Schultz's two-prime non-torsion test
// (IntegrationOnCurves.md, the worked example: D mod 11 has order 24, mod 13 order 39, and
// 24·11^a = 39·13^b is unsolvable, so D is non-torsion). When a finite-order divisor is
// reduced at a good prime, its order can only DROP by a power of that prime: if D has order
// N, then ord(D mod p) = N / p^a for some a >= 0 (the prime-to-p part is preserved). So a
// torsion D admits a common N with N = ordP·p^a = ordQ·q^b for some a,b >= 0. Returns true
// (CERTIFIED non-torsion) when NO such common N exists, i.e. ordP·p^a = ordQ·q^b has no
// solution in non-negative integers within a generous search bound.
//
// Soundness: a false "non-torsion" would require missing a genuine common N; the search
// covers all a,b with the lifted value below the bound, and the lifted value of a true
// torsion order is N (finite), so a bound well above any plausible N is conservative. On
// budget exhaustion (no incompatibility found AND the search saturated) it returns false
// (no verdict) — never a wrong certificate.
func twoPrimeOrdersForceNonTorsion(ordP, p, ordQ, q int64) bool {
	if ordP <= 0 || ordQ <= 0 || p < 2 || q < 2 || p == q {
		return false
	}
	// The prime-to-p part of N equals the prime-to-p part of ordP; likewise for q. For a
	// common N to exist we need (prime-to-p part of N) consistent. Concretely: N = ordP·p^a
	// must be divisible by ordQ with quotient a power of q, for some a. Search a (bounded:
	// p^a beyond a large cap cannot yield the minimal common multiple if none small exists).
	const cap = int64(1) << 62
	for a := 0; a < 64; a++ {
		// N = ordP · p^a (guard overflow).
		N := ordP
		ok := true
		for i := 0; i < a; i++ {
			if N > cap/p {
				ok = false
				break
			}
			N *= p
		}
		if !ok {
			break
		}
		if N%ordQ != 0 {
			continue
		}
		// N/ordQ must be a power of q.
		m := N / ordQ
		for m%q == 0 {
			m /= q
		}
		if m == 1 {
			return false // common N exists -> compatible with torsion -> no certificate
		}
	}
	return true // no common N within the search -> non-torsion certificate
}

// ecSubgroupSizeFromDifferences returns |H| where H <= E(F_p) is the subgroup generated by
// ALL pairwise differences pts[i] - pts[j]. This object is LABELING-INDEPENDENT (it depends
// only on the SET of points), which is essential: the Galois conjugate reductions of a
// residue class carry no canonical labeling across primes, so the traceless test must use a
// Galois-invariant quantity. |H| reduces like a torsion order (the prime-to-p part is
// preserved), so it feeds twoPrimeOrdersForceNonTorsion.
func ecSubgroupSizeFromDifferences(pts []ecPointFp, a, b, p int64) int64 {
	type k2 [2]int64
	key := func(P ecPointFp) k2 {
		if P.inf {
			return k2{-1, -1}
		}
		return k2{P.x, P.y}
	}
	var gens []ecPointFp
	for i := range pts {
		for j := range pts {
			if i != j {
				gens = append(gens, ecAddFp(pts[i], ecNegFp(pts[j], p), a, p))
			}
		}
	}
	seen := map[k2]bool{key(ecInfinityFp()): true}
	queue := []ecPointFp{ecInfinityFp()}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, g := range gens {
			nx := ecAddFp(cur, g, a, p)
			kk := key(nx)
			if !seen[kk] {
				seen[kk] = true
				queue = append(queue, nx)
			}
		}
	}
	return int64(len(seen))
}

// certifyResidueOrbitTracelessNonTorsion certifies (soundly) that the TRACELESS part of a
// residue factor P's divisor-class orbit is non-torsion in J: the subgroup generated by the
// differences of its conjugate place classes is infinite. It is the multi-orbit witness, used
// where the orbit's splitting field is linearly disjoint from every other orbit's.
//
// Method: at each totally split good prime p (P has deg(P) distinct linear roots mod p and good
// reduction), reduce P's residue class at each conjugate root, form H_p = <pairwise differences>
// <= E(F_p), and record |H_p|. Two primes with twoPrimeOrdersForceNonTorsion(|H_p|, p, |H_q|, q)
// certify that H, the subgroup generated by the differences of ALL the orbit's conjugate places,
// is infinite. Returns (cert, true) on success; (nil, false) when out of scope or no witness within
// budget — never a wrong certificate.
//
// The split must be TOTAL. At a prime where P has only some roots, the points reduced are the
// conjugates over a p-dependent subfield, so H_p is the reduction of a p-dependent SUBGROUP of H,
// and two such sizes can differ while H is finite (audit 2026-10-19). At a total split, a degree-1
// prime 𝔓 of the Galois closure above p maps the deg(P) conjugate places onto the deg(P) reduced
// points, so H_p = H mod 𝔓 and, H being finite, |H_p| = |H| at every such good prime.
//
// model is the curve's own model (see certifyResidueClassNonTorsionDeg2).
//
// NOTE: this certifies the non-torsion FACT only. Whether it proves non-elementarity depends on
// the residue relations, which the caller settles (residue_orbit_relation_module.go).
func certifyResidueOrbitTracelessNonTorsion(
	P *polynomial.PolyOverField,
	model *genus1WeierstrassModel,
	rho, r *polynomial.RationalFunc,
) (*NonTorsionCertificate, bool) {
	if P == nil || P.Degree() < 2 || P.Var == "" || rho == nil || r == nil || !orbitCertificateModel(model) {
		return nil, false
	}
	zVar := P.Var
	Pmv := P.ToPolyMV()

	type primeH struct {
		p, h int64
	}
	var collected []primeH
	const primeBudget = 200
	tried := 0
	for p := int64(5); tried < primeBudget && p < 100000; p = nextPrimeInt64(p + 1) {
		bMod, okb := ratModP(model.curveB, p)
		if !okb || !ecGoodReductionMordellK(bMod, p) {
			continue
		}
		tried++
		roots, squarefree, okr := distinctRootsModP(Pmv, zVar, p)
		if !okr || !squarefree || len(roots) != P.Degree() {
			continue // need ALL the residue conjugates in F_p (a total split) and unramified
		}
		a, bEc := int64(0), bMod
		var pts []ecPointFp
		bad := false
		for _, zbar := range roots {
			rhoMod, ok1 := evalKElemAtRootModP(rho, zVar, zbar, p)
			ryMod, ok2 := evalKElemAtRootModP(r, zVar, zbar, p)
			if !ok1 || !ok2 {
				bad = true
				break
			}
			pt, okPt := model.pointModP(rhoMod, ryMod, p)
			if !okPt || !ecIsOnCurveFp(pt, a, bEc, p) {
				bad = true
				break
			}
			pts = append(pts, pt)
		}
		if bad || len(pts) < 2 {
			continue
		}
		h := ecSubgroupSizeFromDifferences(pts, a, bEc, p)
		if h <= 1 {
			continue // all conjugate reductions equal at p: no traceless information here
		}
		for _, prev := range collected {
			if twoPrimeOrdersForceNonTorsion(prev.h, prev.p, h, p) {
				return &NonTorsionCertificate{
					Prime:      p,
					RootA:      prev.p,
					RootB:      p,
					OrderA:     prev.h,
					OrderB:     h,
					GroupOrder: weierstrassOrderModP(a, bEc, p),
					FactorDeg:  P.Degree(),
					CurveK:     new(big.Rat).Set(model.curveB),
					Description: fmt.Sprintf(
						"the degree-%d residue orbit's TRACELESS part is non-torsion: the subgroup generated by pairwise differences of its conjugate reductions has size %d at the good prime %d and %d at %d, and these are incompatible with any common finite order (a torsion order can only drop by a power of the reduction prime). The traceless part being non-torsion is a rank-independent obstruction.",
						P.Degree(), prev.h, prev.p, h, p),
				}, true
			}
		}
		collected = append(collected, primeH{p: p, h: h})
	}
	return nil, false
}

// weierstrassSqrtCubicModel handles y^2 = M(x) with M a monic cubic: the curve is ALREADY a
// Weierstrass model, needing only the depression x = X - a2/3 that removes the x^2 term.
//
// Returns the shift to add to the x-coordinate and the resulting constant, so that
// Y^2 = X^3 + curveB with X = x + a2/3 and Y = y.
//
// It declines when the depressed cubic retains a linear term, because genus1WeierstrassModel
// can only express Y^2 = X^3 + b. Declining is the honest outcome: silently dropping the linear
// term would describe a different curve.
func weierstrassSqrtCubicModel(M *polynomial.PolyMV, xVar string) (shift, curveB, scale *big.Rat, ok bool) {
	coeffs, cok := polyCoeffsOverQ(M, xVar)
	if !cok || len(coeffs) == 0 {
		return nil, nil, nil, false
	}
	// polyCoeffsOverQ returns a map keyed by DEGREE holding only the nonzero terms, so absent
	// keys are zero and the map's length says nothing about the degree.
	at := func(d int) *big.Rat {
		if c, found := coeffs[d]; found && c != nil {
			return new(big.Rat).Set(c)
		}
		return new(big.Rat)
	}
	for d := range coeffs {
		if d > 3 {
			return nil, nil, nil, false // not a cubic
		}
	}
	a3, a2, a1, a0 := at(3), at(2), at(1), at(0)
	if a3.Sign() == 0 {
		return nil, nil, nil, false // not a cubic
	}
	// Normalise a NON-monic cubic instead of rejecting it. For
	//
	//	y^2 = a3*x^3 + a2*x^2 + a1*x + a0,   a3 != 0,
	//
	// multiply through by a3^2 and set X = a3*x, Y = a3*y:
	//
	//	(a3*y)^2 = (a3*x)^3 + a2*(a3*x)^2 + (a1*a3)*(a3*x) + a0*a3^2,
	//
	// i.e. Y^2 = X^3 + A*X^2 + B*X + C with A = a2, B = a1*a3, C = a0*a3^2 — monic, so the
	// existing depression below applies unchanged. Requiring a3 == 1 was a bookkeeping
	// restriction, not a mathematical one: Trager's procedure (Ch. 6) needs the defining
	// polynomial monic in Y, which y^2 - M(x) always is, and says nothing about M's leading
	// coefficient in x. Rejecting a3 != 1 made e.g. y^2 = 1 - x^3 — isomorphic to Y^2 = X^3 + 1
	// under X = -x, Y = -y — report its integrals as non-elementary.
	//
	// Note A = a2, so the depressing shift is unchanged by the scaling. Callers must apply
	// coordScale = a3 to BOTH coordinates when mapping a curve point to the model.
	scale = new(big.Rat).Set(a3)
	if a3.Cmp(big.NewRat(1, 1)) != 0 {
		a2 = new(big.Rat).Set(a2)
		a1 = new(big.Rat).Mul(a1, a3)
		a0 = new(big.Rat).Mul(a0, new(big.Rat).Mul(a3, a3))
	}
	third := big.NewRat(1, 3)
	sh := new(big.Rat).Mul(a2, third) // X = x + a2/3
	// p = a1 - a2^2/3 must vanish for the Y^2 = X^3 + b form.
	p := new(big.Rat).Sub(a1, new(big.Rat).Mul(new(big.Rat).Mul(a2, a2), third))
	if p.Sign() != 0 {
		return nil, nil, nil, false
	}
	// q = a0 - a1*a2/3 + 2*a2^3/27
	q := new(big.Rat).Sub(a0, new(big.Rat).Mul(new(big.Rat).Mul(a1, a2), third))
	q.Add(q, new(big.Rat).Mul(big.NewRat(2, 27), new(big.Rat).Mul(a2, new(big.Rat).Mul(a2, a2))))
	return sh, q, scale, true
}
