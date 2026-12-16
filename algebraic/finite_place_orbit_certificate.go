package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Wiring for the finite-place non-torsion certificate: turn an orbit of Trager's residue
// polynomial into a PROVED non-elementary verdict without building the splitting field.
//
// The pipeline decides elementarity by constructing the splitting field of R(z) over K
// (BuildSplitFieldComplete). For x/((10+x³+6√3)·√(1+x⁴)) that is a degree-6 R over ℚ(√3), and it
// does not finish in 60 minutes. The same question is a torsion question, and reduction mod good
// primes answers it in milliseconds — see finite_place_nontorsion.go for the kernel.
//
// SOUNDNESS (Ferratica-89ww). Non-torsion of one place-pair divisor proves
// non-elementarity only when that divisor is forced to be torsion on its own.
//
//	(a) Residue criterion. If f dx has an elementary integral, the logarithm coefficients can be
//	    chosen as a ℚ-basis of the ℚ-span of ALL residues of f dx (Trager Ch.5, printed p.273,
//	    Trager/images/Chapter 5/page_272.png; Schultz section 3, p.6). So if a residue r sits at P₊
//	    and −r at P₋, and r lies outside the ℚ-span W of the residues at every other place, extend
//	    r by a basis of W: the logand belonging to r has divisor N·(P₊ − P₋), so [P₊ − P₋] is
//	    torsion.
//	(b) Oddness. The numerator must be a₁(x)·y with no y⁰ part. Then y ↦ −y negates f dx, so the
//	    residues at (x₀, +y₀) and (x₀, −y₀) are negatives of each other, and a finite branch place
//	    carries no residue (only even powers of the local parameter occur; Trager section 5.4,
//	    printed pp.278-279, Trager/images/Chapter 5/page_277.png and page_278.png).
//	(c) Local isolation. Let p be an odd prime at which m (the minimal polynomial of α, K = ℚ(α))
//	    is integral with unit leading coefficient and a a SIMPLE root of m mod p. Hensel's lemma
//	    (Lang, Algebra, XII Cor 7.4, printed p.493) lifts a to a root of m in ℤ_p, i.e. an
//	    embedding K → ℚ_p under which N(α)/D(α) with D(a) ≠ 0 lands in ℤ_p and reduces to
//	    N(a)/D(a). With S = R(z)/z^k and q = z² + c: if q | S in K[z], q̄ | S̄, −c̄ is a non-residue,
//	    and S̄ has exactly deg S − 2 simple roots in F_p, then S̄ = λ·q̄·∏(z − ρᵢ) with distinct ρᵢ;
//	    each ρᵢ lifts to a root of S in ℤ_p (Cor 7.4 again), and −c is a unit of ℤ_p that is not a
//	    square mod p, hence not a square in ℚ_p. So S has deg S − 2 simple roots in ℚ_p and its
//	    other two roots are ±r, outside ℚ_p. Hence q is irreducible over K with multiplicity
//	    exactly 1 in R — exactly one place carries r and one carries −r (Trager printed p.278:
//	    multiplicity = number of places) — and every other nonzero finite residue lies in ℚ_p.
//
//	    Repeated residues (Ferratica-zcw62). Other nonzero residues may repeat in R, so S
//	    need not be squarefree and S̄ cannot have distinct roots; the test then runs on the
//	    squarefree part T of S, with two facts proved exactly in K[z]. (E1) S = T·G with G =
//	    const·∏Hⱼ and every Hⱼ | T: T = S/gcd(S, S'), then G is peeled by repeated gcds against T,
//	    each step an exact zero-remainder division, so S and T have EXACTLY the same roots; an
//	    unreliable gcd can only fail a check, never certify one. (E2) q | T in K[z]. The modular
//	    conditions are the above ones on T̄, plus (M3) q̄² ∤ S̄. M3 proves q² ∤ S in K[z]: if S =
//	    q²·C then, dividing by q² whose reduction has unit leading coefficient, C is p-integral and
//	    q̄² | S̄. So q has multiplicity exactly 1 in R, T has deg T − 2 simple roots in ℚ_p by Hensel
//	    and its other two roots are ±r, and by E1 these are all the roots of S: every other nonzero
//	    finite residue lies in ℚ_p, as in the squarefree case.
//	(d) Infinity, on any y² = M(x) with M ∈ ℚ[x] squarefree of degree ≥ 3 (genus g ≥ 1, lc the
//	    leading coefficient of M, t = 1/x). Every residue at a place over x = ∞ must land in ℚ_p
//	    under the isolation embedding K → ℚ_p of (c); then W lies in ℚ_p while r does not, so r is
//	    outside W and no residue-at-infinity computation is needed.
//	    - deg M odd: w = y·t^{g+1} satisfies w² = t·(lc + O(t)), so ONE place lies over ∞, totally
//	      ramified (e = 2) and of degree one, and ι fixes it. s = y/x^{g+1} is a prime element there
//	      (v(y) = −(2g+1), v(x) = −2) with ι*s = −s. ι acts on the completion by s ↦ −s and the
//	      expansion is unique (Stichtenoth Thm 4.2.6, printed p.164), so x, being ι-invariant, has
//	      an EVEN expansion in s; then dx/ds is odd (Prop 4.2.7, printed p.166), y = s·x^{g+1} odd and
//	      a(x) even, so f dx = a(x)·y·(dx/ds)·ds is even in s and its residue is 0. This is the
//	      infinity analogue of (b), and it needs no condition.
//	    - deg M even: w = y·t^{deg M/2} satisfies w² = lc + O(t), and T² − lc is separable, so
//	      Kummer's theorem (Stichtenoth Thm 3.3.7, printed p.86) gives two places of degree one when
//	      lc ∈ K², with residues in K (Def 4.2.8, printed p.167), and otherwise ONE unramified place
//	      of degree 2 with residue field K(√lc), which splits into two degree-one places over K(√lc)
//	      (Thm 3.6.3, printed p.114), with residues in K(√lc). Either way the residues at infinity lie
//	      in K(√lc), and the isolation embedding extends to K(√lc) → ℚ_p exactly when lc is a square
//	      in ℚ_p. So the witness prime must also have lc ∈ ℤ_p^× and (lc/p) = 1 (then √lc ∈ ℚ_p by
//	      Hensel, p odd); for lc ∈ ℚ², x⁴ + A included, the condition is vacuous. Alternatively, over
//	      K = ℚ where the degrees are exact, f dx may be holomorphic at the places over ∞: with
//	      f = a(x)·y they are unramified, v_t(dx) = −2 and v_t(f dx) = v_t(a) − deg M/2 − 2, and a
//	      nonnegative value makes the residues 0 ((4.17), printed p.167) with no condition at all.
//	      That covers −c·lc ∈ K², where (lc/p) = 1 and (−c/p) = −1 never hold together, because
//	      r ∈ K·√lc there.
//	    When neither case holds (r ∈ K(√lc) with a possibly nonzero residue at ∞, which may be a
//	    rational multiple of r) the witness scan finds nothing and the certificate declines.
//	(e) The pair. By (b) and multiplicity 1 the place with residue −r is the y ↦ −y conjugate of
//	    the place with residue r, so the pair is (x₀, ±y₀). Every K-automorphism sends r to ±r,
//	    hence fixes the pair and x₀: x₀ is a K-rational root of the pole polynomial and reduces to
//	    an F_p-rational root at every prime used for the orders. M(x₀) ≠ 0 because P₊ ≠ P₋, so x₀
//	    is still a root after the factors of M are divided out of the pole polynomial
//	    (stripRadicandFactorsFromPole, each division exact), which keeps primes where M̄ has a root
//	    in common with the pole polynomial from being skipped.
//	(f) K = Q and a single orbit (Ferratica-xffvm). Nothing in (a)-(e) needs an algebraic
//	    constant or a second orbit. With K = Q the embedding K → Q_p of (c) is the inclusion, so
//	    condition 1 reduces to "p odd"; every K-automorphism in (e) is the identity; and (d) holds
//	    verbatim (w² = 1 + A·t⁴ has the roots w = ±1 at t = 0 over any K). A field with no promoted
//	    algebraic constant is therefore treated as K = Q (constantFieldIsRationals). When R is the
//	    single orbit q = z² + c, possibly times a power of z, S = q and the witness only has to show
//	    −c is a non-residue mod p: there is no other finite residue, so W consists of the residues
//	    at infinity, which lie in K by (d). Rational coefficients of q over K = Q(α) change nothing
//	    either: the witness proves q irreducible over K under the embedding, whatever field its
//	    coefficients happen to lie in. The places P± = (x₀, ±y₀) are defined over K(r) = K(y₀),
//	    not over K; the orders are read at primes where y₀ reduces into F_p, i.e. at degree-one
//	    primes of K(r), where Trager Ch.6 Thm 6.4 / Cor 6.5 (printed p.283) apply as stated
//	    (reduction by a discrete valuation of the constant field, here K(r)).
//
// ORDERS (any genus, Ferratica-89ww follow-up). The order of [P̄₊ − P̄₋] mod p comes from
// finitePlaceCurve.atPrime (finite_place_nontorsion.go): the Weierstrass kernel for x⁴ + A,
// else the exact F_p Riemann-Roch test of the torsion log part on the curve y² = M̄ of good
// reduction, as the least divisor of the class number h = L(1) whose multiple of the class is
// principal. Trager's Thm 6.4 / Cor 6.5 (printed p.283) hold in every genus, so the two-prime
// incompatibility proves non-torsion on any of these curves.
//
// SCOPE (CLAUDE.md §7, sufficient test only, declines never guess): the witness shows r is outside
// K(all other residues), which is stronger than outside their ℚ-span, so it declines e.g. residues
// ±√2 next to ±√10 over ℚ(√5). The exact alternative is Trager's ℚ-basis of the residues in the
// splitting field (printed p.276), which is the construction this certificate exists to avoid. It
// also declines a residue r ∈ K (r lies in ℚ_p at every prime, so no witness exists), an orbit of
// multiplicity ≥ 2 (two place pairs share the residue), and primes beyond the class-number work
// bound finitePlaceCurveMaxClassNumberWork (fewer primes in higher genus).
//
// PLACE IDENTIFICATION. Comparing orders at two primes is only meaningful for the SAME global
// place. Rather than match an orbit to a pole root (which needs exact work in K), every
// F_p-rational pole place is measured at each prime and the verdict is required to hold for EVERY
// pairing: if each order at p is incompatible with each order at q, then whichever global place the
// orbit denotes, it is non-torsion. Sound regardless of the matching.
//
// The constant: either root of m mod p is a degree-one prime of K above p, and reduction at any
// good prime is injective on prime-to-p torsion (Trager Ch.6 Thm 6.4, printed p.283, in every
// genus; Silverman, AEC, VII Prop 3.1, printed p.192, is the genus-1 statement), so no conjugacy
// argument is needed.

// FinitePlaceOrbitCertificate is a proved non-elementary verdict from a finite pole place.
type FinitePlaceOrbitCertificate struct {
	OrbitDegree int
	// IsolationPrime and IsolationConstRoot are the Hensel isolation witness (p, a): the odd prime
	// and the simple root a of the minimal polynomial of the algebraic constant mod p under which
	// every other nonzero finite residue lands in Q_p while the orbit's ±r does not. Over K = Q
	// (RationalConstantField) there is no constant and IsolationConstRoot is 0.
	IsolationPrime        int64
	IsolationConstRoot    int64
	RationalConstantField bool
	PrimeP, PrimeQ        int64
	OrdersP               []int64
	OrdersQ               []int64
	// RadicandConst is A when the curve is y² = x⁴ + A (the Weierstrass kernel measured the
	// orders), 0 otherwise.
	RadicandConst int64
	// Radicand is M in y² = M(x), and Genus its genus.
	Radicand string
	Genus    int
	// InfinityArgument names the case of SOUNDNESS (d) that puts every residue at a place over
	// x = ∞ in Q_p.
	InfinityArgument string
	Description      string
	SourceCitations  []string
}

// henselIsolationPrimeLimit bounds the prime scan of henselIsolationWitness. It is a scan, not a
// mathematical bound: a prime either yields a witness or is skipped, and exhausting the scan is a
// decline (never a verdict).
const henselIsolationPrimeLimit = 2000

// evenQuadraticOrbit reports whether orbit is z² + c with no z¹ term, so its roots are ±r.
func evenQuadraticOrbit(orbit *polynomial.PolyOverField) bool {
	if orbit == nil || orbit.Degree() != 2 {
		return false
	}
	for t := orbit.Head; t != nil; t = t.Next {
		if t.Exp == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return false
		}
	}
	return true
}

// quarticRadicandConstant recognises the y² = x⁴ + A model and returns A, which is the only shape
// the finite-place kernel's Weierstrass reduction covers.
func quarticRadicandConstant(ext *AlgebraicExtension) (int64, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return 0, false
	}
	rad, ok := extensionRadicand(ext)
	if !ok || rad == nil {
		return 0, false
	}
	coeffs, okC := univariateRatCoeffs(rad, ext.BaseVar)
	if !okC || len(coeffs) != 5 {
		return 0, false // must be degree exactly 4
	}
	// x⁴ + A: leading 1, middle coefficients 0, constant A an integer.
	one := big.NewRat(1, 1)
	if coeffs[4] == nil || coeffs[4].Cmp(one) != 0 {
		return 0, false
	}
	for i := 1; i <= 3; i++ {
		if coeffs[i] != nil && coeffs[i].Sign() != 0 {
			return 0, false
		}
	}
	if coeffs[0] == nil || !coeffs[0].IsInt() {
		return 0, false
	}
	// The constant feeds every good-reduction order as an int64. Num().Int64() is undefined outside
	// int64 (2^64+1 wraps to 1, so the orders would be those of y^2 = x^4 + 1, not of the requested
	// curve), so a constant that does not fit declines (Codex review of PR #232).
	if !coeffs[0].Num().IsInt64() {
		return 0, false
	}
	return coeffs[0].Num().Int64(), true
}

// constantFieldMinimalPolyModP reduces the minimal polynomial m of the field's single algebraic
// constant modulo p, returning its dense coefficients (low to high, length deg m + 1) and the
// constant's variable name. ok=false when m is not p-integral or its leading coefficient vanishes
// mod p: alpha is then not integral at p (Lang, Algebra, VII Prop 1.10, printed p.339), so
// reducing alpha to a root of m mod p is not defined and p is unusable.
func constantFieldMinimalPolyModP(field *polynomial.DifferentialField, p int64) ([]int64, string, bool) {
	if field == nil || field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		return nil, "", false
	}
	ac := field.ConstField.AlgebraicConstants[0]
	if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.Var == "" {
		return nil, "", false
	}
	coeffs, ok := univariateRatCoeffs(ac.MinimalPoly, ac.MinimalPoly.Var)
	if !ok || len(coeffs) < 2 {
		return nil, "", false
	}
	modCoeffs, okR := reduceRatCoeffsModP(coeffs, p)
	if !okR {
		return nil, "", false
	}
	// reduceRatCoeffsModP trims trailing zeros, so a shorter result means the leading
	// coefficient of m is divisible by p.
	if len(modCoeffs) != len(coeffs) {
		return nil, "", false
	}
	return modCoeffs, ac.MinimalPoly.Var, true
}

// constantFieldIsRationals reports whether K = Q: the field carries no promoted algebraic
// constant (SOUNDNESS (f)). The embedding K → Q_p is then the inclusion and there is nothing to
// reduce, so the root helpers below return the placeholder root 0 with an EMPTY constant variable.
// Nothing is substituted: evalPolyMVAtConstantModP accepts no variable at all when the constant
// variable is empty, so a coefficient that still carries a symbolic parameter, or an algebraic
// constant left as a tower generator, makes the reduction fail, which declines.
func constantFieldIsRationals(field *polynomial.DifferentialField) bool {
	return field != nil && !field.HasAlgebraicConstants()
}

// constantFieldRootModP reduces the field's single algebraic constant: a root of its minimal
// polynomial in F_p. ok=false when p is inert (no root) or lc(m) ≡ 0 mod p, which simply makes p
// unusable. It returns the first root, simple or not: the order measurement does not need
// simplicity (either root of m mod p is a degree-one prime of K above p). For K = Q every odd
// prime is usable (see constantFieldIsRationals).
func constantFieldRootModP(field *polynomial.DifferentialField, p int64) (int64, string, bool) {
	if constantFieldIsRationals(field) {
		return 0, "", true
	}
	modCoeffs, constVar, ok := constantFieldMinimalPolyModP(field, p)
	if !ok {
		return 0, "", false
	}
	for r := int64(0); r < p; r++ {
		if evalCoeffsModP(modCoeffs, r, p) == 0 {
			return r, constVar, true
		}
	}
	return 0, "", false
}

// constantFieldSimpleRootsModP returns every SIMPLE root a of the minimal polynomial m of the
// algebraic constant in F_p (m(a) = 0 and m'(a) ≠ 0 mod p), in ascending order. Simplicity is what
// lets Hensel's lemma lift a to a root of m in Z_p (Lang, Algebra, XII Cor 7.4, printed p.493).
// ok=false when p is unusable (see constantFieldMinimalPolyModP) or m has no simple root mod p.
// For K = Q there is no m: the single placeholder root stands for the inclusion Q → Q_p (see
// constantFieldIsRationals).
func constantFieldSimpleRootsModP(field *polynomial.DifferentialField, p int64) ([]int64, string, bool) {
	if constantFieldIsRationals(field) {
		return []int64{0}, "", true
	}
	modCoeffs, constVar, ok := constantFieldMinimalPolyModP(field, p)
	if !ok {
		return nil, "", false
	}
	der := make([]int64, 0, len(modCoeffs)-1)
	for i := 1; i < len(modCoeffs); i++ {
		der = append(der, modFp(int64(i)*modCoeffs[i], p))
	}
	var roots []int64
	for r := int64(0); r < p; r++ {
		if evalCoeffsModP(modCoeffs, r, p) == 0 && evalCoeffsModP(der, r, p) != 0 {
			roots = append(roots, r)
		}
	}
	return roots, constVar, len(roots) > 0
}

// reducePolyOverKModP reduces a polynomial whose coefficients lie in K = ℚ(alpha) by substituting
// alpha ↦ alphaP, returning the dense coefficients low to high (length deg+1, the entry at deg
// possibly 0 mod p: callers decide whether a dropped degree matters). ok=false when some
// coefficient has a denominator vanishing at alphaP, or depends on something other than the
// algebraic constant.
func reducePolyOverKModP(poly *polynomial.PolyOverField, constVar string, alphaP, p int64) ([]int64, bool) {
	if poly == nil || poly.IsZero() {
		return nil, false
	}
	deg := poly.Degree()
	coeffs := make([]int64, deg+1)
	evalCoeff := func(rf *polynomial.RationalFunc) (int64, bool) {
		if rf == nil {
			return 0, true
		}
		num, okN := evalPolyMVAtConstantModP(rf.Num, constVar, alphaP, p)
		if !okN {
			return 0, false
		}
		den, okD := evalPolyMVAtConstantModP(rf.Den, constVar, alphaP, p)
		if !okD || modFp(den, p) == 0 {
			return 0, false
		}
		inv, okI := modpInv(modFp(den, p), p)
		if !okI {
			return 0, false
		}
		return modFp(modFp(num, p)*inv, p), true
	}
	c0, ok := evalCoeff(poly.Const)
	if !ok {
		return nil, false
	}
	coeffs[0] = c0
	for t := poly.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		v, okC := evalCoeff(t.Coeff)
		if !okC {
			return nil, false
		}
		coeffs[t.Exp] = v
	}
	return coeffs, true
}

// poleRootsModP reduces a pole polynomial whose coefficients lie in K = ℚ(alpha) by substituting
// alpha ↦ alphaP, then returns its roots in F_p.
func poleRootsModP(pole *polynomial.PolyOverField, constVar string, alphaP, p int64) ([]int64, bool) {
	if pole == nil || pole.Degree() < 1 {
		return nil, false
	}
	deg := pole.Degree()
	coeffs, ok := reducePolyOverKModP(pole, constVar, alphaP, p)
	if !ok {
		return nil, false
	}
	if modFp(coeffs[deg], p) == 0 {
		return nil, false // degree dropped mod p: not a good prime for this pole polynomial
	}
	var roots []int64
	for x := int64(0); x < p; x++ {
		if evalCoeffsModP(coeffs, x, p) == 0 {
			roots = append(roots, x)
		}
	}
	return roots, len(roots) > 0
}

// evalPolyMVAtConstantModP evaluates a PolyMV that is univariate in constVar (or constant) at
// constVar = alphaP in F_p.
func evalPolyMVAtConstantModP(p *polynomial.PolyMV, constVar string, alphaP, prime int64) (int64, bool) {
	if p == nil {
		return 0, true
	}
	if p.Var == "" {
		if p.Const == nil {
			return 0, true
		}
		out, ok := reduceRatCoeffsModP([]*big.Rat{p.Const}, prime)
		if !ok {
			return 0, false
		}
		if len(out) == 0 {
			return 0, true // reduceRatCoeffsModP trims zeros: the constant is ≡ 0 mod prime
		}
		return out[0], true
	}
	if constVar == "" || p.Var != constVar {
		// Depends on something other than the algebraic constant; with K = Q (constVar empty)
		// every variable is such a thing.
		return 0, false
	}
	coeffs, ok := univariateRatCoeffs(p, constVar)
	if !ok {
		return 0, false
	}
	mod, okR := reduceRatCoeffsModP(coeffs, prime)
	if !okR {
		return 0, false
	}
	return evalCoeffsModP(mod, alphaP, prime), true
}

// divideByEvenQuadraticModP divides a dense polynomial over F_p (coefficients low to high) by the
// monic even quadratic z² + cbar, returning the quotient (length max(len(coeffs)−2, 0), not
// trimmed) and the remainder rem0 + rem1·z. It is synthetic division: no inverse is needed because
// the divisor is monic.
func divideByEvenQuadraticModP(coeffs []int64, cbar, p int64) (quot []int64, rem0, rem1 int64) {
	rem := make([]int64, len(coeffs))
	for i, c := range coeffs {
		rem[i] = modFp(c, p)
	}
	if len(rem) >= 3 {
		quot = make([]int64, len(rem)-2)
		for k := len(rem) - 1; k >= 2; k-- {
			c := rem[k]
			quot[k-2] = c
			rem[k-2] = modFp(rem[k-2]-c*cbar, p)
		}
	}
	if len(rem) > 0 {
		rem0 = rem[0]
	}
	if len(rem) > 1 {
		rem1 = rem[1]
	}
	return quot, rem0, rem1
}

// henselWitnessHoldsModP checks the modular conditions 2-5 of the isolation witness for one pair
// (p, a), where a is a simple root of m mod p. S is Rz with its power of z removed, T its
// squarefree part (T = S when S is squarefree) and q = z² + c the candidate orbit; all three are
// reduced under alpha ↦ a.
//
//  2. T and q reduce (no coefficient denominator vanishes at a) with nonzero reduced leading
//     coefficients;
//  3. q̄ = a₂z² + c₀ with a₂ ≠ 0, no z-term and c₀ ≠ 0, and −c̄ = −c₀/a₂ is a quadratic
//     non-residue mod p (Euler's criterion);
//  4. q̄ | T̄ in F_p[z] (division by z² + c̄ leaves remainder 0), and T̄ has exactly deg T − 2 roots
//     in F_p, every one simple;
//  5. S reduces with nonzero leading coefficient and q̄² ∤ S̄: writing S̄ = (z² + c̄)·U + rem, rem
//     = 0 and z² + c̄ ∤ U. This is what makes the multiplicity of q in S exactly 1 when S is not
//     squarefree (see "Repeated residues" in the SOUNDNESS block).
//
// Condition 1 (p odd, m integral with unit leading coefficient, a simple) is the caller's, and so
// are the exact characteristic-0 facts about T (see henselIsolationWitness).
func henselWitnessHoldsModP(T, S, q *polynomial.PolyOverField, constVar string, a, p int64) bool {
	tBar, okT := reducePolyOverKModP(T, constVar, a, p)
	if !okT {
		return false
	}
	qBar, okQ := reducePolyOverKModP(q, constVar, a, p)
	if !okQ || len(qBar) != 3 {
		return false
	}
	degT := len(tBar) - 1
	if degT < 2 || tBar[degT] == 0 {
		return false
	}
	a2, c1, c0 := qBar[2], qBar[1], qBar[0]
	if a2 == 0 || c1 != 0 || c0 == 0 {
		return false
	}
	inv, okI := modpInv(a2, p)
	if !okI {
		return false
	}
	cbar := modFp(c0*inv, p)
	if powModInt(modFp(-cbar, p), (p-1)/2, p) != p-1 {
		return false // −c̄ is a square mod p, so ±r would lie in Q_p
	}

	// q̄ | T̄: the remainder on division by z² + c̄ must vanish.
	if _, r0, r1 := divideByEvenQuadraticModP(tBar, cbar, p); r0 != 0 || r1 != 0 {
		return false
	}

	// T̄ has exactly deg T − 2 roots in F_p, all simple. q̄ has none (−c̄ is a non-residue), so
	// these are the roots of T̄/q̄, which therefore splits into distinct linear factors.
	der := make([]int64, 0, degT)
	for i := 1; i <= degT; i++ {
		der = append(der, modFp(int64(i)*tBar[i], p))
	}
	count := 0
	for x := int64(0); x < p; x++ {
		if evalCoeffsModP(tBar, x, p) != 0 {
			continue
		}
		if evalCoeffsModP(der, x, p) == 0 {
			return false // repeated root: it need not lift into Q_p
		}
		count++
	}
	if count != degT-2 {
		return false
	}

	// q̄² ∤ S̄ (multiplicity of q in S is exactly 1). The quotient U of S̄ by z² + c̄ has the
	// leading coefficient of S̄, so it is nonzero and a zero remainder on U means q̄ | U.
	sBar, okS := reducePolyOverKModP(S, constVar, a, p)
	if !okS || sBar[len(sBar)-1] == 0 {
		return false
	}
	u, r0, r1 := divideByEvenQuadraticModP(sBar, cbar, p)
	if r0 != 0 || r1 != 0 {
		return false
	}
	_, u0, u1 := divideByEvenQuadraticModP(u, cbar, p)
	return u0 != 0 || u1 != 0
}

// henselSquarefreePrecheckPairs is how many usable pairs (p, a) the squarefreeness pre-check of
// henselIsolationWitness tries before falling back to the exact gcd. It is a cost guard, not a
// soundness bound: any pair at which S̄ is squarefree already proves S squarefree, and running out
// of pairs only means the exact computation runs.
const henselSquarefreePrecheckPairs = 8

// squarefreeModSomeSimplePair reports whether S̄ is squarefree mod p for one of the first
// henselSquarefreePrecheckPairs pairs (p, a) over primes, a a simple root of m mod p, at which S
// reduces with its degree intact. True PROVES S squarefree in K[z]: a is a simple root so it lifts
// to an embedding K → Q_p (Lang, Algebra, XII Cor 7.4), under which Res(S, S') is the p-adic
// integer reducing to Res(S̄, S̄') ≠ 0 (unit leading coefficient), hence Res(S, S') ≠ 0. False
// proves nothing.
func squarefreeModSomeSimplePair(
	S *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
	primes []int64,
) bool {
	tried := 0
	for _, prime := range primes {
		roots, constVar, okR := constantFieldSimpleRootsModP(field, prime)
		if !okR {
			continue
		}
		for _, a := range roots {
			sBar, okS := reducePolyOverKModP(S, constVar, a, prime)
			if !okS || sBar[len(sBar)-1] == 0 {
				continue
			}
			if modpIsSquarefree(sBar, prime) {
				return true
			}
			tried++
			if tried >= henselSquarefreePrecheckPairs {
				return false
			}
		}
	}
	return false
}

// squarefreePartOverKVerified computes the squarefree part T of S in K[z] with every claim checked
// by an exact zero-remainder division (CLAUDE.md "declining is not a proof": an unreliable gcd can
// only make a check fail, never certify one). With G = gcd(S, S'):
//
//   - deg G < 1: S is squarefree as far as this computation can tell; it returns (S, false, true).
//   - otherwise T = S/G must divide exactly, and G is peeled against T: while deg C ≥ 1, H =
//     gcd(C, T) must have degree ≥ 1, divide both T and C exactly, and C ← C/H (at most deg S
//     rounds). Then G = const·∏Hⱼ with every Hⱼ | T, so S = T·G and T have EXACTLY the same roots.
//
// ok=false on any error or failed check, in which case the caller must decline.
func squarefreePartOverKVerified(
	S *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (T *polynomial.PolyOverField, repeated bool, ok bool) {
	if S == nil || S.IsZero() || S.Degree() < 1 || field == nil {
		return nil, false, false
	}
	dS, err := S.Differentiate()
	if err != nil {
		return nil, false, false
	}
	G, err := polynomial.PolyGCDModuloField(S, dS, field)
	if err != nil || G == nil || G.IsZero() {
		return nil, false, false
	}
	if G.Degree() < 1 {
		return S, false, true
	}
	T, rem, err := polynomial.PolyDivideModuloField(S, G, field)
	if err != nil || T == nil || rem == nil || !rem.IsZero() || T.Degree() < 1 {
		return nil, false, false
	}
	C := G
	for round := 0; C.Degree() >= 1; round++ {
		if round >= S.Degree() {
			return nil, false, false
		}
		H, errH := polynomial.PolyGCDModuloField(C, T, field)
		if errH != nil || H == nil || H.IsZero() || H.Degree() < 1 {
			return nil, false, false
		}
		_, remT, errT := polynomial.PolyDivideModuloField(T, H, field)
		if errT != nil || remT == nil || !remT.IsZero() {
			return nil, false, false
		}
		quotC, remC, errC := polynomial.PolyDivideModuloField(C, H, field)
		if errC != nil || quotC == nil || remC == nil || !remC.IsZero() {
			return nil, false, false
		}
		C = quotC
	}
	return T, true, true
}

// henselIsolationWitness searches for an isolation witness (p, a) for the even quadratic orbit q =
// z² + c of Rz: an odd prime p and a simple root a of the minimal polynomial of the algebraic
// constant mod p under which conditions 1-5 of henselWitnessHoldsModP hold, plus the exact
// characteristic-0 condition 6 that q divides T in K[z], where T is the squarefree part of S = Rz/z^k
// (T = S when S is squarefree). A witness proves q is irreducible over K with multiplicity 1 in R
// and that every other nonzero finite residue lies in Q_p while ±r does not: see the SOUNDNESS block
// above.
//
// Pass 1 takes T = S and its results are the historical ones. Pass 2 runs only when pass 1 found no
// modular candidate: it first rules out a repeated residue cheaply (S̄ squarefree at one of a few
// pairs proves S squarefree, so pass 1 was complete), then computes the verified squarefree part T
// with 2 ≤ deg T < deg S and scans again. The scan tries every simple root a at each prime, in
// ascending order. ok=false is a decline (no witness found, including a failed exact division or a
// failed squarefree-part check), never a verdict.
func henselIsolationWitness(
	Rz, orbit *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (p, alphaP int64, ok bool) {
	return henselIsolationWitnessWithSquare(Rz, orbit, field, nil)
}

// henselIsolationWitnessWithSquare is henselIsolationWitness with the infinity condition of
// SOUNDNESS (d): when lcSquare is non-nil (even deg M, leading coefficient lc ∉ Q², f dx not known
// holomorphic at infinity) the witness prime must also make lc a p-adic unit and a square mod p, so
// that √lc ∈ Q_p and the residues at the places over x = ∞, which lie in K(√lc), land in Q_p.
func henselIsolationWitnessWithSquare(
	Rz, orbit *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
	lcSquare *big.Rat,
) (p, alphaP int64, ok bool) {
	if Rz == nil || field == nil || !evenQuadraticOrbit(orbit) {
		return 0, 0, false
	}
	S, _ := splitResidueMonomialFactor(Rz)
	if S == nil || S.Degree() < 2 {
		return 0, 0, false
	}
	primes := smallOddPrimesForReduction(henselIsolationPrimeLimit)

	// scan returns the first pair (p, a) at which the modular conditions hold for the squarefree
	// part T of S.
	scan := func(T *polynomial.PolyOverField) (int64, int64, bool) {
		for _, prime := range primes {
			if lcSquare != nil && !ratIsUnitSquareModP(lcSquare, prime) {
				continue
			}
			roots, constVar, okR := constantFieldSimpleRootsModP(field, prime)
			if !okR {
				continue
			}
			for _, a := range roots {
				if henselWitnessHoldsModP(T, S, orbit, constVar, a, prime) {
					return prime, a, true
				}
			}
		}
		return 0, 0, false
	}

	// Pass 1: S squarefree (T = S). Condition 6 does not depend on the prime, so a failure at the
	// first modular candidate ends the search.
	if prime, a, found := scan(S); found {
		if !orbitDividesResidueExactly(S, orbit, field) {
			return 0, 0, false
		}
		return prime, a, true
	}

	// Pass 2: S not squarefree (Ferratica-zcw62).
	if squarefreeModSomeSimplePair(S, field, primes) {
		return 0, 0, false // S is squarefree, so pass 1 was already the complete test
	}
	T, repeated, okT := squarefreePartOverKVerified(S, field)
	if !okT || !repeated || T.Degree() < 2 || T.Degree() >= S.Degree() {
		return 0, 0, false
	}
	if prime, a, found := scan(T); found {
		if !orbitDividesResidueExactly(T, orbit, field) {
			return 0, 0, false
		}
		return prime, a, true
	}
	return 0, 0, false
}

// orbitDividesResidueExactly reports whether q divides S in K[z], with exact coefficient-field
// arithmetic. Any error is a decline.
func orbitDividesResidueExactly(S, q *polynomial.PolyOverField, field *polynomial.DifferentialField) bool {
	_, rem, err := polynomial.PolyDivideModuloField(S, q, field)
	return err == nil && rem != nil && rem.IsZero()
}

// ratIsUnitSquareModP reports that r is a p-adic unit whose reduction is a nonzero square mod p
// (Euler's criterion), so that √r ∈ Q_p by Hensel's lemma for p odd.
func ratIsUnitSquareModP(r *big.Rat, p int64) bool {
	red, ok := reduceRatCoeffsModP([]*big.Rat{r}, p)
	if !ok || len(red) == 0 || red[0] == 0 {
		return false
	}
	return powModInt(red[0], (p-1)/2, p) == 1
}

// ratIsSquare reports that r ≥ 0 is the square of a rational number.
func ratIsSquare(r *big.Rat) bool {
	if r == nil || r.Sign() < 0 {
		return false
	}
	isSq := func(n *big.Int) bool {
		s := new(big.Int).Sqrt(n)
		return new(big.Int).Mul(s, s).Cmp(n) == 0
	}
	return isSq(r.Num()) && isSq(r.Denom())
}

// finitePlaceHolomorphicAtInfinity reports that f dx = (A/denom)·dx, f = a(x)·y, is holomorphic at
// both places over x = ∞ of an even-degree model (SOUNDNESS (d)): they are unramified, so with
// t = 1/x, v_t(dx) = −2, v_t(y) = −deg M/2 and v_t(f dx) = v_t(a) − deg M/2 − 2. Only over K = Q,
// where a coefficient is zero exactly when it is syntactically zero, so the degrees are exact; any
// doubt returns false, which only adds the witness condition.
func finitePlaceHolomorphicAtInfinity(
	curve finitePlaceCurve,
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) bool {
	if curve.degM%2 != 0 || !constantFieldIsRationals(field) || A == nil || A.Rep == nil ||
		A.Rep.Degree() != 1 || denom == nil || denom.IsZero() {
		return false
	}
	var a1 *polynomial.RationalFunc
	for t := A.Rep.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			a1 = t.Coeff
		}
	}
	if a1 == nil || a1.IsZero() || a1.Num == nil || a1.Den == nil {
		return false
	}
	num := polynomial.PolyMVToPolyOverField(a1.Num, curve.xVar)
	den := polynomial.PolyMVToPolyOverField(a1.Den, curve.xVar)
	if num == nil || den == nil || num.IsZero() || den.IsZero() {
		return false
	}
	vA := denom.Degree() + den.Degree() - num.Degree()
	return vA-curve.degM/2-2 >= 0
}

// finitePlaceInfinityCondition decides SOUNDNESS (d) for the curve. It returns the rational whose
// squareness mod p the isolation witness must also prove (nil: none) and the case, for the
// certificate.
func finitePlaceInfinityCondition(
	curve finitePlaceCurve,
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (*big.Rat, string) {
	switch {
	case curve.degM%2 == 1:
		return nil, "one place over x = ∞, fixed by y ↦ −y (odd degree), so its residue is 0"
	case ratIsSquare(curve.lc):
		return nil, "two degree-one places over x = ∞, so their residues lie in K"
	case finitePlaceHolomorphicAtInfinity(curve, A, denom, field):
		return nil, "f dx is holomorphic at the places over x = ∞, so their residues are 0"
	}
	return curve.lc, fmt.Sprintf("the residues at the places over x = ∞ lie in K(√%s), and %s is a square at the witness prime",
		curve.lc.RatString(), curve.lc.RatString())
}

// stripRadicandFactorsFromPole divides the factors of M out of the pole polynomial (SOUNDNESS (e)):
// the orbit's x₀ is a root of the pole polynomial and not of M, so it is still a root of the result,
// and the branch roots no longer make a prime unusable. Each step divides by g = gcd(pole, M) only
// after checking exactly that g divides both, so the argument does not depend on the gcd being
// right; any failure returns the pole unchanged, which is merely more conservative.
func stripRadicandFactorsFromPole(
	pole *polynomial.PolyOverField,
	curve finitePlaceCurve,
	field *polynomial.DifferentialField,
) *polynomial.PolyOverField {
	if pole == nil || pole.Degree() < 1 || curve.M == nil {
		return pole
	}
	mPoly := polynomial.PolyMVToPolyOverField(curve.M, curve.xVar)
	if mPoly == nil || mPoly.Degree() < 1 {
		return pole
	}
	cur := pole
	for round := 0; round <= pole.Degree(); round++ {
		g, err := polynomial.PolyGCDModuloField(cur, mPoly, field)
		if err != nil || g == nil || g.IsZero() {
			return pole
		}
		if g.Degree() < 1 {
			break
		}
		q, rem, err := polynomial.PolyDivideModuloField(cur, g, field)
		if err != nil || q == nil || rem == nil || !rem.IsZero() {
			return pole
		}
		if _, remM, errM := polynomial.PolyDivideModuloField(mPoly, g, field); errM != nil || remM == nil || !remM.IsZero() {
			return pole
		}
		cur = q
	}
	if cur.Degree() < 1 {
		return pole
	}
	return cur
}

// finitePlaceOrbitMaxMeasuredPrimes is how many primes with measured orders the certificate
// collects; finitePlaceOrbitMaxOrderAttempts bounds the primes at which the general kernel computes
// a class number (the Weierstrass kernel of x⁴ + A never does). Both are scan budgets (CLAUDE.md §7): running out of primes is a decline, never a
// verdict.
const (
	finitePlaceOrbitMaxMeasuredPrimes = 8
	finitePlaceOrbitMaxOrderAttempts  = 16
)

// certifyFinitePlaceOrbitNonElementary proves non-elementarity from an even quadratic orbit of the
// residue polynomial Rz that carries a Hensel isolation witness, on an integrand whose numerator
// is odd in y, on y² = M(x) with M ∈ Q[x] squarefree of degree ≥ 3 (see SOUNDNESS above). pole is the
// residue elimination target and denom the full pole denominator, with A = f·denom. ok=false is
// always a decline, never a verdict.
func certifyFinitePlaceOrbitNonElementary(
	Rz *polynomial.PolyOverField,
	orbits []*polynomial.PolyOverField,
	A *AlgebraicFunction,
	pole, denom *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) (*FinitePlaceOrbitCertificate, bool) {
	// Oddness (SOUNDNESS (b)): the numerator must be a₁(x)·y. PolyOverField.Const is exactly the
	// y⁰ component (see reducedResidueEliminationTarget), so a nil or zero Const means it vanishes.
	if A == nil || A.Rep == nil || ext == nil || A.Rep.Var != ext.ExtVar || A.Rep.Degree() != 1 {
		return nil, false
	}
	if A.Rep.Const != nil && !A.Rep.Const.IsZero() {
		return nil, false
	}
	curve, okC := finitePlaceCurveModel(ext)
	if !okC {
		return nil, false
	}
	lcSquare, infinity := finitePlaceInfinityCondition(curve, A, denom, field)
	var chosen *polynomial.PolyOverField
	var isoP, isoAlpha int64
	for _, o := range orbits {
		if !evenQuadraticOrbit(o) {
			continue
		}
		if p, a, ok := henselIsolationWitnessWithSquare(Rz, o, field, lcSquare); ok {
			chosen, isoP, isoAlpha = o, p, a
			break
		}
	}
	if chosen == nil {
		return nil, false
	}
	pole = stripRadicandFactorsFromPole(pole, curve, field)

	// Orders of every F_p-rational pole place-pair, per prime. Require EVERY pairing across two
	// primes to force non-torsion, so the verdict does not depend on matching the orbit to a
	// particular pole root.
	type primeOrders struct {
		p      int64
		orders []int64
	}
	everyPairingIncompatible := func(a, b primeOrders) bool {
		for _, m1 := range a.orders {
			for _, m2 := range b.orders {
				if !twoPrimeOrdersForceNonTorsion(m1, a.p, m2, b.p) {
					return false
				}
			}
		}
		return true
	}
	var measured []primeOrders
	attempts := 0
	for _, p := range smallOddPrimesForReduction(600) {
		if len(measured) >= finitePlaceOrbitMaxMeasuredPrimes || attempts >= finitePlaceOrbitMaxOrderAttempts {
			break
		}
		alphaP, constVar, okR := constantFieldRootModP(field, p)
		if !okR {
			continue
		}
		roots, okR := poleRootsModP(pole, constVar, alphaP, p)
		if !okR {
			continue
		}
		red := curve.atPrime(p)
		if red == nil {
			continue
		}
		var ords []int64
		bad := false
		for _, x0 := range roots {
			m, okM := red.order(x0)
			if !okM {
				bad = true
				break
			}
			ords = append(ords, m)
		}
		if red.classNumberComputed() {
			attempts++
		}
		if bad || len(ords) == 0 {
			continue
		}
		cur := primeOrders{p, ords}
		for _, prev := range measured {
			if !everyPairingIncompatible(prev, cur) {
				continue
			}
			return newFinitePlaceOrbitCertificate(curve, chosen, isoP, isoAlpha, infinity,
				prev.p, prev.orders, cur.p, cur.orders, constantFieldIsRationals(field)), true
		}
		measured = append(measured, cur)
	}
	return nil, false
}

// newFinitePlaceOrbitCertificate assembles the certificate and its evidence text.
func newFinitePlaceOrbitCertificate(
	curve finitePlaceCurve,
	orbit *polynomial.PolyOverField,
	isoP, isoAlpha int64,
	infinity string,
	p int64, ordersP []int64,
	q int64, ordersQ []int64,
	rational bool,
) *FinitePlaceOrbitCertificate {
	witness := fmt.Sprintf("p = %d, alpha ≡ %d", isoP, isoAlpha)
	if rational {
		witness = fmt.Sprintf("p = %d (K = Q)", isoP)
	}
	radicand := curve.M.String()
	kernel := "Weierstrass map of y² = x⁴ + A"
	citations := []string{
		"Trager/images/Chapter 5/page_272.png (printed p.273): the logarithm coefficients are a Q-basis of the residues",
		"Trager/images/Chapter 5/page_277.png (printed p.278): a root of R has as many places as its multiplicity; pp.278-279 (page_278.png): branch places carry no residue",
		"Schultz, Trager's Algorithm for Integration of Algebraic Functions Revisited, section 3, p.6",
		"Lang, Algebra, XII Cor 7.4, p.493 (Hensel)",
		"Stichtenoth, Algebraic Function Fields and Codes 2nd ed., Thm 3.3.7 p.86 (places over x = ∞), Thm 4.2.6 p.164 / Def 4.2.8 p.167 (residue at a degree-one place lies in K), Thm 3.6.3 p.114 (constant field extension)",
		"Trager/images/Chapter 6/page_280.png (printed p.282): good reduction; page_281.png (printed p.283): Thm 6.4 / Cor 6.5, reduction is injective on prime-to-p torsion (two-prime order incompatibility)",
	}
	if curve.quartic {
		citations = append(citations, "y² = x⁴ + A ≅ Y² = X³ − 4AX via X = 2(y+x²), Y = 4x(y+x²)")
	} else {
		kernel = "exact F_p Riemann-Roch principality test, order dividing h = L(1)"
		citations = append(citations,
			"order of the reduced class: the least d | h with d·(P̄₊−P̄₋) principal, by the exact F_p Riemann-Roch test of the torsion log part (fpAntiInvariantClassOrder); h = L(1), Stichtenoth Thm 5.1.15 p.193")
	}
	c := &FinitePlaceOrbitCertificate{
		OrbitDegree:           orbit.Degree(),
		IsolationPrime:        isoP,
		IsolationConstRoot:    isoAlpha,
		RationalConstantField: rational,
		PrimeP:                p, OrdersP: ordersP,
		PrimeQ: q, OrdersQ: ordersQ,
		Radicand:         radicand,
		Genus:            curve.genus,
		InfinityArgument: infinity,
		Description: fmt.Sprintf(
			"residue orbit %s is z²+c (roots ±r, one place pair) isolated by the Hensel witness at %s (it divides R exactly once, −c is a non-residue there, and every other nonzero finite residue lies in Q_p), %s, and the numerator is odd in y, so Liouville forces [P₊−P₋] to be torsion; on y² = %s (genus %d) every F_p-rational pole place has order in %v mod %d and %v mod %d (%s), and every pairing is incompatible for a single global torsion order, so the class is NON-torsion and the integral is NOT elementary",
			orbit, witness, infinity, radicand, curve.genus, ordersP, p, ordersQ, q, kernel),
		SourceCitations: citations,
	}
	if curve.quartic {
		c.RadicandConst = curve.quarticA
	}
	return c
}

// finitePlaceOrbitLogPartProof runs the finite-place orbit certificate from the log part's own data,
// whatever the number of residue orbits (Ferratica-xffvm). The residue-lattice shortcut in
// TryMixedResidueLatticeCertificateOutcome is reached only from the multi-orbit rescues, so a
// single orbit never got there: for x/((x+√2)·√(1+x⁴)), R = z² − 2/5 over K = Q(√2), the degree-2
// curve's orbit construction appends a branch-blind argument without verifying it, and the
// integrator ends undecided. The certificate checks every condition the proof needs (SOUNDNESS
// (a)-(f)); this wrapper adds only the cheap shape gates, so most integrands never reach it.
//
// A is the unscaled Trager numerator f·denomPoly: oddness in y (SOUNDNESS (b)) is a property of
// f dx, and the eq (4.10) scaling by an integer r changes neither it nor the pole target. nil is a
// decline, never a verdict.
func finitePlaceOrbitLogPartProof(
	Rz *polynomial.PolyOverField,
	factors []*polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime, denomPoly *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) *NonElementaryLogPartError {
	if _, ok := finitePlaceCurveModel(ext); !ok {
		return nil
	}
	orbits := nonzeroResidueOrbits(factors)
	hasEvenQuadratic := false
	for _, o := range orbits {
		if evenQuadraticOrbit(o) {
			hasEvenQuadratic = true
			break
		}
	}
	if !hasEvenQuadratic {
		return nil
	}
	pole := reducedResidueEliminationTarget(A, denomPoly, DPrime, ext, field)
	fc, ok := certifyFinitePlaceOrbitNonElementary(Rz, orbits, A, pole, denomPoly, ext, field)
	if !ok || fc == nil {
		return nil
	}
	return &NonElementaryLogPartError{
		Reason:                  "certified non-elementary: " + fc.Description,
		Status:                  finitePlaceOrbitStatus,
		MixedResidueCertificate: finitePlaceOrbitMixedCertificate(fc),
	}
}
