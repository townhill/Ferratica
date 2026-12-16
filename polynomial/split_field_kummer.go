package polynomial

import (
	"math/big"
)

// splitBinomialByRootsOfUnity splits a binomial factor fa = L·z^n + C of the splitting-field input
// over the current tower WITHOUT a tower norm, when the tower already holds one root of fa and the
// n-th roots of unity. buildSplitFieldInto calls it only where the norm-degree budget would
// otherwise refuse the refactor, so every build that succeeded before is unchanged.
//
// THE MATH. Lang, Algebra (GTM 211), Ch.VI §6 Thm 6.2(ii) and its proof (printed p.289): if k
// contains a primitive n-th root of unity ζ and α is a root of X^n − a, then αζ^i (i = 1, …, n) are
// roots too, and they are distinct, so X^n − a = ∏_i (X − αζ^i) over k(α). Over the tower T: if
// r ∈ T has L·r^n + C = 0 and μ_n ⊂ T, then fa = L·∏_{u ∈ μ_n} (z − r·u), and fa splits over T.
//
// WHY IT IS NEEDED. Residue polynomials of pure radical integrands y^e on y^n = M have the shape
// R(z) = Q(z^n), because ρ(x, y) = (x, ζ_n y) multiplies every residue by ζ_n^e. The 3x3 corpus rows
// have R = 343z^6 ± 49z^3 + c: after three adjunctions the tower is the full splitting field
// Q(β1, ω, β2), of dimension 36, and the last cubic z^3 − w2 has its root β2 = c as the top level
// generator. Refactoring it over the tower needs a norm of degree 3·36 = 108, above
// splitFieldNormDegreeBudget, but its roots are β2, β2·ω and β2·ω², products of known elements
// (docs/reviews/2026-10-19-isolated-orbit-relation-module.md, follow-up 1).
//
// Trager Ch.5 (printed pp.275-276, Trager/images/Chapter 5/page_274.png and page_275.png) needs
// every root of R as an exact element of one field and leaves HOW the roots are found open ("[55]
// gives an algorithm for computing the splitting field of R using algebraic factoring"). A verified
// exact factorization of fa into linear factors is what the norm route would have produced, so the
// downstream residue lattice is the same.
//
// WHERE μ_n COMES FROM. From the roots of f already in the tower (the level generators and the
// roots of the linear factors): two of them with the same n-th power differ by an n-th root of
// unity, and a known root that is itself an n-th root of unity counts directly; −1 is rational and
// counts for even n. The subgroup they generate is μ_n exactly when it has n elements, since a
// field holds at most n n-th roots of unity. In R = Q(z^n) the roots of the first binomial z^n − w1
// supply μ_n before the second binomial is reached.
//
// SOUNDNESS. Nothing here is inferred from the shape alone. The shortcut is accepted only when:
//   - the product identity fa = L·∏_j (z − r_j) holds coefficient by coefficient in the tower, so
//     the linear factors ARE a factorization of fa over T, as the norm route would return;
//   - the n roots r_j are pairwise distinct;
//   - every root of fa the tower already holds (a level generator or a found root) is one of them,
//     as it must be in a field (see the check in the body for the non-field tower it rules out);
//   - every r_j satisfies f exactly (EvalRationalPolyAtRoot), as BuildSplittingFieldViaTower and
//     BuildCommonResidueField check every root.
//
// Anything else is ok=false, and the caller declines exactly as it did before (CLAUDE.md §7: the
// norm-degree budget stays the hang guard for every factor this shortcut does not cover).
//
// WHAT THE CHECKS ABOVE DO NOT PROVE. The product identity holds in any commutative ring, and the
// known-root check sees only the generators and the roots found so far, not a root that is a
// product of three or more generators. The review of PR #245 built
// (z^2-2)(z^2-3)(z^2-5)(z^2-7)(z^2-210): the tower adjoined e with e^2 = 210 beside
// √2·√3·√5·√7, and this split then completed a ring of dimension 32 that is not a field (the true
// splitting field has degree 16). So the tower this split runs in is certified to be a FIELD
// before buildSplitFieldInto returns it (tower_field_certificate.go: a primitive element's
// characteristic polynomial irreducible over Q), and the finished build declines otherwise. The
// checks above stay as the cheap early declines they are.
func splitBinomialByRootsOfUnity(fa, f *PolyOverField, ext *NestedAlgebraicExtension, linear []*PolyOverField) ([]*PolyOverField, bool) {
	if fa == nil || f == nil || ext == nil || len(ext.Levels) == 0 {
		return nil, false
	}
	n := fa.Degree()
	if n < 2 {
		return nil, false
	}
	sf := splitFieldShellFromExt(ext)
	coeffs, ok := binomialCoeffCoords(sf, fa)
	if !ok {
		return nil, false
	}

	known := knownRootsInTower(sf, linear)

	// One root of fa in the tower. The top level is tried first: when fa is the factor whose root
	// was just adjoined, that level's generator is the root. Every known root of fa is kept for the
	// field check below.
	var r []*big.Rat
	var knownRootsOfFa [][]*big.Rat
	for i := len(known) - 1; i >= 0; i-- {
		v, vok := sf.EvalEmbeddedPolyAtRoot(coeffs, known[i])
		if vok && sf.IsZeroVec(v) {
			knownRootsOfFa = append(knownRootsOfFa, known[i])
			if r == nil {
				r = known[i]
			}
		}
	}
	if r == nil {
		return nil, false
	}

	units, ok := nthRootsOfUnityFromRoots(sf, known, n)
	if !ok {
		return nil, false
	}

	roots := make([][]*big.Rat, 0, n)
	seen := map[string]bool{}
	for _, u := range units {
		root, mok := sf.Mul(r, u)
		if !mok {
			return nil, false
		}
		key := coordKey(root)
		if seen[key] {
			return nil, false
		}
		seen[key] = true
		val, eok := sf.EvalRationalPolyAtRoot(f, root)
		if !eok || !sf.IsZeroVec(val) {
			return nil, false
		}
		roots = append(roots, root)
	}
	// In a field, fa has no roots besides these n. A known root of fa outside them means the tower
	// is not a field: the unshifted norm route can treat a factor that already has a root in the
	// tower as irreducible and adjoin a second copy of it (z^3 − 3 over Q(∛2, ω, ∛3) adjoining d
	// with d^3 = 3 beside c = ∛3). Splitting fa in such a ring would turn the budget's decline into
	// a "field" that is not one, so it declines instead.
	for _, s := range knownRootsOfFa {
		if !seen[coordKey(s)] {
			return nil, false
		}
	}
	prod, ok := monicProductFromRoots(sf, roots)
	if !ok {
		return nil, false
	}
	lead := coeffs[n]
	for d := 0; d <= n; d++ {
		want, mok := sf.Mul(lead, prod[d])
		if !mok || coordKey(want) != coordKey(coeffs[d]) {
			return nil, false
		}
	}

	out := make([]*PolyOverField, 0, n)
	for _, root := range roots {
		rootMV := sf.coordsToPolyMV(root)
		lin := NewPolyOverFieldVar(fa.Var).Sub(NewPolyOverFieldConst(NewRationalFunc(rootMV, NewPolyConst(big.NewRat(1, 1)))))
		if lin == nil || lin.Degree() != 1 {
			return nil, false
		}
		out = append(out, lin)
	}
	return out, true
}

// binomialCoeffCoords returns fa's coefficients as tower coordinate vectors, indexed by degree, when
// fa = L·z^n + C with L, C nonzero and n ≥ 2; ok=false for any other shape or a coefficient that is
// not an element of the tower.
func binomialCoeffCoords(sf *SplitField, fa *PolyOverField) ([][]*big.Rat, bool) {
	n := fa.Degree()
	coeffs := make([][]*big.Rat, n+1)
	for d := range coeffs {
		coeffs[d] = sf.Scalar(new(big.Rat))
	}
	c0, ok := sf.coeffToCoords(fa.Const)
	if !ok || sf.IsZeroVec(c0) {
		return nil, false
	}
	coeffs[0] = c0
	for t := fa.Head; t != nil; t = t.Next {
		if t.Exp < 1 || t.Exp > n {
			return nil, false
		}
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp != n {
			return nil, false // a middle term: not a binomial
		}
		cn, cok := sf.coeffToCoords(t.Coeff)
		if !cok || sf.IsZeroVec(cn) {
			return nil, false
		}
		coeffs[n] = cn
	}
	if sf.IsZeroVec(coeffs[n]) {
		return nil, false
	}
	return coeffs, true
}

// knownRootsInTower lists the roots of the splitting-field input that the tower already holds: the
// level generators (each level's minimal polynomial is a factor of the input) and the roots of the
// linear factors found so far. Elements that cannot be expressed in the basis are skipped; they are
// candidates only, and every use is verified.
func knownRootsInTower(sf *SplitField, linear []*PolyOverField) [][]*big.Rat {
	var known [][]*big.Rat
	seen := map[string]bool{}
	add := func(e *PolyMV) {
		coords, ok := polyMVToTowerCoords(reduceModTower(e, sf.ext), sf)
		if !ok {
			return
		}
		key := coordKey(coords)
		if seen[key] {
			return
		}
		seen[key] = true
		known = append(known, coords)
	}
	for _, lin := range linear {
		if lin == nil || lin.Degree() != 1 {
			continue
		}
		if rootMV, ok := linearFactorRootMV(lin, sf.ext, sf.Vars); ok {
			add(rootMV)
		}
	}
	for _, v := range sf.Vars {
		add(NewPolyVar(v))
	}
	return known
}

// nthRootsOfUnityFromRoots returns μ_n as elements of the tower, generated from the known roots:
// ratios s/t of two known roots with s^n = t^n, known roots with s^n = 1, and −1 for even n. Each
// generator is verified to satisfy u^n = 1. ok=true only when the generated subgroup has exactly n
// elements, which in a field is all of μ_n; more than n elements means the tower is not a field,
// and that declines too.
func nthRootsOfUnityFromRoots(sf *SplitField, known [][]*big.Rat, n int) ([][]*big.Rat, bool) {
	one := sf.One()
	oneKey := coordKey(one)
	var gens [][]*big.Rat
	if n%2 == 0 {
		gens = append(gens, sf.Scalar(big.NewRat(-1, 1)))
	}
	classes := map[string][][]*big.Rat{}
	var classOrder []string
	for _, s := range known {
		if sf.IsZeroVec(s) {
			continue
		}
		p, ok := towerPow(sf, s, n)
		if !ok {
			continue
		}
		key := coordKey(p)
		if key == oneKey {
			gens = append(gens, s)
			continue
		}
		if _, seen := classes[key]; !seen {
			classOrder = append(classOrder, key)
		}
		classes[key] = append(classes[key], s)
	}
	for _, key := range classOrder {
		class := classes[key]
		if len(class) < 2 {
			continue
		}
		tInv, ok := sf.Inv(class[0])
		if !ok {
			continue
		}
		for _, s := range class[1:] {
			u, mok := sf.Mul(s, tInv)
			if !mok {
				continue
			}
			p, pok := towerPow(sf, u, n)
			if !pok || coordKey(p) != oneKey {
				continue
			}
			gens = append(gens, u)
		}
	}

	units := [][]*big.Rat{one}
	have := map[string]bool{oneKey: true}
	for _, g := range gens {
		for grew := true; grew; {
			grew = false
			for _, x := range append([][]*big.Rat(nil), units...) {
				y, ok := sf.Mul(x, g)
				if !ok {
					return nil, false
				}
				key := coordKey(y)
				if have[key] {
					continue
				}
				have[key] = true
				units = append(units, y)
				grew = true
				if len(units) > n {
					return nil, false
				}
			}
		}
		if len(units) == n {
			return units, true
		}
	}
	return nil, false
}

// towerPow returns a^k (k ≥ 1) in the tower by repeated squaring.
func towerPow(sf *SplitField, a []*big.Rat, k int) ([]*big.Rat, bool) {
	result := sf.One()
	base := a
	for k > 0 {
		if k&1 == 1 {
			var ok bool
			if result, ok = sf.Mul(result, base); !ok {
				return nil, false
			}
		}
		k >>= 1
		if k > 0 {
			var ok bool
			if base, ok = sf.Mul(base, base); !ok {
				return nil, false
			}
		}
	}
	return result, true
}

// monicProductFromRoots returns the coefficients (indexed by degree) of ∏_j (z − roots[j]) in the
// tower.
func monicProductFromRoots(sf *SplitField, roots [][]*big.Rat) ([][]*big.Rat, bool) {
	prod := [][]*big.Rat{sf.One()}
	for _, r := range roots {
		next := make([][]*big.Rat, len(prod)+1)
		for d := range next {
			next[d] = sf.Scalar(new(big.Rat))
		}
		for d, c := range prod {
			// (Σ c_d z^d)(z − r): c_d moves up to z^{d+1}, and −r·c_d stays at z^d.
			for i := range c {
				next[d+1][i].Add(next[d+1][i], c[i])
			}
			rc, ok := sf.Mul(r, c)
			if !ok {
				return nil, false
			}
			for i := range rc {
				next[d][i].Sub(next[d][i], rc[i])
			}
		}
		prod = next
	}
	return prod, true
}
