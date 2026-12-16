package polynomial

import "fmt"

// A FIELD CERTIFICATE for a nested extension tower.
//
// THE DEFECT IT CLOSES. Every tower constructor in this package (buildSplitFieldInto,
// splitPolyOverTower in BuildSplittingFieldViaTower, AdjoinRootOfPolynomial) adjoins a new level
// whenever the factorization over the current tower leaves a factor unsplit. That factorization is
// Trager's norm method, which only splits a factor when its norm is squarefree. Without the shift
// (the default), a factor that already has a root in the tower has a norm that is a perfect power,
// so the factor comes back "irreducible" and is adjoined AGAIN: the level is reducible over its
// prefix and the tower is a product of fields, not a field. The candidate-root search
// (tryLinearFactorsInNestedExtension) hides this for the common cases, because it tries the
// generators and their pairwise products, and nothing else:
//
//	(z^2-2)(z^2-3)(z^2-5)(z^2-30)              √30 = √2·√3·√5, a product of THREE generators:
//	                                           BuildSplitField returned "dim 16" (true degree 8);
//	(z^2-2)(z^2-3)(z^2-5)(z^2-7)(z^2-210)       √210 = √2·√3·√5·√7: "dim 32" (true degree 16), the
//	                                           case the review of PR #245 found;
//	(343z^6+49z^3+2)(z^2+3)                     ω already supplies √−3, so z^2+3 splits over the
//	                                           dimension-36 field, yet BuildSplittingFieldViaTower
//	                                           adjoined it as a fourth level: "dim 72".
//
// The mixed 2x3 corpus ("independent mixed 2x3 sum", models 42 and 66) was such a case: its
// residue polynomial R(z) is a polynomial in z^3, the sextic orbit's splitting field holds ω, and
// the "common residue field of dimension 288" that BuildCommonResidueField built from it (levels
// 6·2·2·3·2·2) was a product of fields whose first stage, the sextic orbit's "dimension 24", is
// two fields of degree 12. The true common residue field has dimension 12.
//
// Such a tower is not harmless downstream. In a product of fields E = K × K the two components
// are two different embeddings of the roots, so an exact identity that holds in K under one
// labeling of the roots (√210 = √2·√3·√5·√7) is FALSE in E; a residue lattice computed over E then
// misses relations among the residues, and a missed relation is a false non-elementary verdict.
// The certificate below makes "ok = true" mean "E is a field" for every constructor.
//
// THE CERTIFICATE. Let E = Q(a_1, …, a_n) be the tower, N = dim_Q E = Π deg_i, and for an integer
// k let ξ_k = Σ_i k^(i−1)·a_i, the same family primitiveShiftCoeffs searches. Its characteristic
// polynomial is χ_k(T) = N_{E/Q}(T − ξ_k), the determinant of T − m_{ξ} with m_{ξ} multiplication by
// ξ on E (Lang, Algebra, GTM 211, VI Prop 5.6, printed p.288, which identifies N_{E/k}(α) with
// det(m_α); the tower norm computes it level by level). χ_k has degree N and is computed exactly.
//
//   - If χ_k is IRREDUCIBLE over Q, then E is a field. Proof: χ_k(ξ_k) = 0 by Cayley-Hamilton
//     (Lang XIV Thm 3.1, printed p.561), so the minimal polynomial m of ξ_k divides χ_k, hence
//     m = χ_k, hence Q[ξ_k] ≅ Q[T]/(χ_k) is a field of dimension N = dim E inside E, i.e.
//     E = Q[ξ_k] is a field.
//   - If χ_k is SQUAREFREE and reducible, then E is NOT a field. Proof: a squarefree characteristic
//     polynomial equals the minimal polynomial (they have the same irreducible factors, and each
//     appears once in χ_k), so again E = Q[ξ_k] ≅ Q[T]/(χ_k), which by the Chinese remainder
//     theorem (Lang II Thm 2.1, printed p.94) is a product of as many fields as χ_k has factors.
//   - If χ_k has a repeated factor, ξ_k does not generate E and says nothing; the next k is tried.
//
// COMPLETENESS. When E is a field, Lang V Thm 4.6 (the primitive element theorem, printed
// pp.243-244) shows that ξ_k is primitive for all but finitely many k, and for a primitive ξ_k
// χ_k = Irr(ξ_k) is irreducible (Prop 5.6's proof: N_{E/k}(α) = N_{k(α)/k}(α)^[E:k(α)]). The search
// is k = 1..towerPrimitiveShiftMaxK, the §7 cap documented at that constant; a field whose first
// good k is past the cap is not certified and the constructor declines, which is sound. When E is
// a product of fields the first squarefree χ_k refutes it, so a non-field never burns the cap.
//
// WHY FACTOR, AND WHY NOT isSquarefreeOverQ. Irreducibility of χ_k cannot be read mod p: the
// splitting field of a polynomial with a non-cyclic Galois group has χ_k reducible modulo every
// prime (an irreducible χ_k mod p needs an N-cycle in the Galois group). So χ_k is factored over Q
// by FactorUnivariateQCertified, the factorizer whose irreducibility verdicts are certified
// (factorization_certified.go), and an uncertified factorization certifies nothing. The rational
// gcd behind isSquarefreeOverQ took 137 s on a degree-72 χ_1 with 19,000-bit coefficients, where
// the certified factorization of the same polynomial takes 0.1 s, so squarefreeness is read off
// the factor list (every factor is repeated by its multiplicity) and never computed separately.
//
// WHAT A REFUTATION TRIGGERS. BuildSplitField and BuildSplittingFieldViaTower rebuild a REFUTED
// tower once with Trager's shifted factorization (fieldRefuted), which sees the roots the plain
// norm missed: the corpus field above then builds at dimension 12, and (z^4-2)(z^4-3) through the
// tower route at 32 instead of a refuted 64. A rebuild that is refuted again, or any decline that
// was not a refutation, is a decline.
//
// COST. One tower norm of a LINEAR polynomial per k tried plus one factorization over Q: 0.03 s
// on the dimension-36 field of the 3x3 corpus rows, 1.7 s at dimension 32 for five independent
// square roots, about 1 s at dimension 72. The work is billed to the tower's work budget under a
// fresh allowance of splitFieldWorkBudget bits, so the certificate can neither hang nor fail a
// build that stayed within its own budget; an allowance spent before a verdict is reached
// certifies nothing.

// towerFieldVerdict caches certifiedField's DECISIVE outcome for one tower shape, keyed like the
// primitive-element cache: the height and the identity of the top level.
type towerFieldVerdict struct {
	levels int
	last   *AlgebraicExtensionLevel
	field  bool
}

// certifiedField reports whether the tower is certified to be a FIELD (see the file comment).
// false means "not certified": a product of fields, an undecided search (cap or allowance spent),
// or a norm or factorization that failed. Only decisive outcomes are cached. The empty tower is Q.
func (ne *NestedAlgebraicExtension) certifiedField() bool {
	if ne == nil {
		return false
	}
	n := len(ne.Levels)
	if n == 0 {
		return true
	}
	ne.fieldMu.Lock()
	defer ne.fieldMu.Unlock()
	if v := ne.field; v != nil && v.levels == n && v.last == ne.Levels[n-1] {
		return v.field
	}
	// A fresh allowance for the certificate alone: the limit is raised by splitFieldWorkBudget
	// above what has been spent so far and restored afterwards, so the search is bounded without
	// charging the build's own budget. The spend stays measurable through WorkSpent.
	savedBudget := ne.WorkBudget
	ne.WorkBudget = ne.workSpent + splitFieldWorkBudget
	verdict, decisive := ne.searchFieldCertificate()
	ne.WorkBudget = savedBudget
	if decisive {
		ne.field = &towerFieldVerdict{levels: n, last: ne.Levels[n-1], field: verdict}
	}
	return verdict
}

// fieldRefuted reports whether certifiedField has DECIDED that the tower, in its current shape, is
// a product of fields (a squarefree, reducible χ_k). It is false when nothing was decided, so a
// budget or cap decline is never mistaken for a refutation. The constructors retry a refuted
// tower with Trager's shifted factorization, which sees the roots the unshifted norm missed.
func (ne *NestedAlgebraicExtension) fieldRefuted() bool {
	if ne == nil {
		return false
	}
	n := len(ne.Levels)
	if n == 0 {
		return false
	}
	ne.fieldMu.Lock()
	defer ne.fieldMu.Unlock()
	v := ne.field
	return v != nil && v.levels == n && v.last == ne.Levels[n-1] && !v.field
}

// searchFieldCertificate runs the search of the file comment. decisive is false when nothing was
// proved either way: the allowance or the cap on k was reached, or a norm or factorization failed.
func (ne *NestedAlgebraicExtension) searchFieldCertificate() (field bool, decisive bool) {
	n := len(ne.Levels)
	N := ne.TotalDegree()
	if N < 1 {
		return false, false
	}
	tvar := ne.towerCharPolyVar()
	maxK := towerPrimitiveShiftMaxK
	if n == 1 {
		// Every scaling of the single generator generates the same algebra: χ_k is the level's
		// own polynomial for every k, so one factorization decides.
		maxK = 1
	}
	for k := 1; k <= maxK; k++ {
		if ne.workExhausted() {
			return false, false
		}
		chi, err := ne.towerCharPoly(towerPrimitiveCoeffsForK(n, k), tvar)
		if err != nil || chi == nil || chi.Degree() != N {
			return false, false
		}
		if ne.chargeWork(polyOverFieldCoefficientBits(chi, 0)) {
			return false, false
		}
		factors, certified, ferr := FactorUnivariateQCertifiedWithOptions(chi, ne.factorizationOptions())
		if ferr != nil || !certified {
			return false, false
		}
		var irreducibles []*PolyOverField
		for _, g := range factors {
			if g != nil && g.Degree() >= 1 {
				irreducibles = append(irreducibles, g)
			}
		}
		squarefree := polysPairwiseNonProportional(irreducibles)
		if splitFieldDebug {
			degs := make([]int, 0, len(irreducibles))
			for _, g := range irreducibles {
				degs = append(degs, g.Degree())
			}
			fmt.Printf("[certifiedField] levels=%d N=%d k=%d chi bits=%d factors=%v squarefree=%v\n",
				n, N, k, polyOverFieldCoefficientBits(chi, 0), degs, squarefree)
		}
		if len(irreducibles) == 1 && irreducibles[0].Degree() == N {
			return true, true
		}
		if squarefree {
			// Squarefree and reducible: E = Q[ξ_k] is a product of fields.
			return false, true
		}
		// A repeated factor: ξ_k is not primitive. Try the next k.
	}
	return false, false
}

// polysPairwiseNonProportional reports whether no two of the polynomials are scalar multiples of
// each other, i.e. whether a certified factor list (factors repeated by multiplicity, a layer's
// scalar folded into its first factor) is squarefree.
func polysPairwiseNonProportional(ps []*PolyOverField) bool {
	for i := 0; i < len(ps); i++ {
		for j := i + 1; j < len(ps); j++ {
			if polysProportional(ps[i], ps[j]) {
				return false
			}
		}
	}
	return true
}

// polysProportional reports whether a and b are nonzero scalar multiples of each other:
// a·lc(b) − b·lc(a) = 0 with equal degrees.
func polysProportional(a, b *PolyOverField) bool {
	if a == nil || b == nil || a.IsZero() || b.IsZero() || a.Degree() != b.Degree() {
		return false
	}
	la, lb := a.LeadingCoeff(), b.LeadingCoeff()
	if la == nil || lb == nil || la.IsZero() || lb.IsZero() {
		return false
	}
	return a.Mul(NewPolyOverFieldConst(lb)).Sub(b.Mul(NewPolyOverFieldConst(la))).IsZero()
}
