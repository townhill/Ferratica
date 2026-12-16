package algebraic

import (
	"sort"
	"fmt"
	"math/big"
	"time"

	"ferratica/polynomial"
)

// Phase B of implementation_plan_mixed_piece_residue_lattice_certificate.md: the EXACT common
// residue field. All nonzero residues (roots of the residue polynomial R) are represented as
// exact ℚ-coordinate vectors in a single algebraic field K (the splitting field of R), so the
// residue ℚ-lattice (Phase C) can be computed by exact coordinate arithmetic — never inferred
// from non-canonical modular root labels (soundness rule §2).

// CommonResidueRoot is one nonzero residue, tied to its irreducible orbit factor and carried
// as an exact element of the common field K.
type CommonResidueRoot struct {
	OrbitIndex  int                       // index into CommonResidueField.Factors
	OrbitFactor *polynomial.PolyOverField // the irreducible ℚ-factor this residue satisfies
	Coords      []*big.Rat                // coordinate vector in K (length SF.Dim)
}

// CommonResidueField holds the splitting field of R and every nonzero residue as an exact
// element of it, grouped by orbit.
type CommonResidueField struct {
	SF      *polynomial.SplitField
	Factors []*polynomial.PolyOverField // the irreducible factors of R (the orbits), over ℚ or over K
	Roots   []CommonResidueRoot         // one entry per nonzero residue (root of R)

	// Emb is the FIXED embedding of the algebraic constant field K into SF, set only when R's
	// coefficients are not rational. Every consumer must use this value rather than re-deriving
	// the image of the constant: mixing conjugate embeddings silently yields a primitive of
	// neither the integrand nor its conjugate. Nil means K = ℚ and no embedding is involved.
	Emb *ConstEmbedding

	// OrbitMultiplicity[i] is the multiplicity of Factors[i] in R(z), i.e. by Trager Ch.5 (printed
	// p.278, Trager/images/Chapter 5/page_277.png) the number of places where the integrand has
	// residue equal to a root of that orbit (unramified places). Over K it is the multiplicity of
	// the orbit's residues as roots of R under Emb, counted in SF (residueMultiplicitiesUnderEmbedding).
	// nil means the multiplicity was not recorded (the count was inconsistent); consumers must then
	// treat it as unknown, never as 1 (Ferratica-lbk5).
	OrbitMultiplicity []int
}

// BuildCommonResidueField constructs the exact common residue field for the residue polynomial
// Rz. It returns ok=false (a typed budget decline, NOT a guess) when the splitting-field
// dimension or a deterministic number-field structural bound is exceeded. Every returned
// root is exactly verified to satisfy its orbit factor in K. Zero-residue factors (a bare
// `z`) are excluded. timeBudget is retained for API compatibility but no longer selects a
// result; elapsed time is not an invariant of Trager's construction.
func BuildCommonResidueField(Rz *polynomial.PolyOverField, dimBudget int, timeBudget time.Duration) (*CommonResidueField, bool, error) {
	_ = timeBudget
	if Rz == nil || Rz.Degree() < 1 {
		return nil, false, fmt.Errorf("BuildCommonResidueField: empty residue polynomial")
	}
	mainVar := Rz.Var
	if mainVar == "" {
		mainVar = "z"
	}
	factors, err := polynomial.FactorUnivariateQ(Rz)
	if err != nil {
		return nil, false, fmt.Errorf("BuildCommonResidueField: factor R: %w", err)
	}
	// Keep only the genuine nonzero-residue orbit factors (drop constants and a bare `z`), each
	// ONCE. FactorUnivariateQ returns one entry per MULTIPLICITY (z^2*(108z^3-1)^3 comes back as
	// [z, z, c, c, c]), and a repeated irreducible factor is the ordinary case here, not an
	// inconsistency: in Trager's Ch.5 §5.3 (printed p.278, Trager/images/Chapter 5/page_277.png)
	// the multiplicity of a residue r in R is the number of places where the integrand has
	// residue r. Collecting the entries as-is made every root "satisfy two factors" below and
	// killed the whole mixed residue-lattice certificate before any torsion reasoning
	// (Ferratica-d4r5). The orbits are the DISTINCT irreducible factors, compared up to a
	// nonzero rational scalar; the per-root check below is then a genuine consistency check again.
	var orbits []*polynomial.PolyOverField
	repeated := false // some irreducible factor of R (the bare z included) occurs more than once
	var distinctAll []*polynomial.PolyOverField
	for _, f := range factors {
		if f == nil || f.Degree() < 1 {
			continue
		}
		if containsAssociate(distinctAll, f) {
			repeated = true
			continue
		}
		distinctAll = append(distinctAll, f)
		if f.Degree() == 1 && (f.Const == nil || f.Const.IsZero()) {
			continue // c·z: residue 0, no logarithmic contribution
		}
		orbits = append(orbits, f)
	}
	if len(orbits) == 0 {
		return nil, false, fmt.Errorf("BuildCommonResidueField: no nonzero-residue factors")
	}

	// The splitting field is that of the SQUAREFREE part of R (the product of the distinct
	// nonzero-residue orbit factors): repeating a factor adds no root and no field degree, only
	// work and a multiset of roots. A squarefree R is passed through untouched, so its behaviour
	// is exactly the historic one.
	splitInput := Rz
	if repeated {
		splitInput = productOfOrbits(orbits, mainVar)
	}

	// Primary path: build the common field as a TOWER, splitting the largest orbit once and
	// adjoining the rest relatively (never flattening to an exploding absolute generator). This
	// closes the mixed 2x3 corpus: its common residue field has dimension 12 (the tower of
	// dimension 288 this used to build was a product of fields, refuted by the tower field
	// certificate and rebuilt with the shifted factorization, polynomial/tower_field_certificate.go).
	// Fall back to the direct tower-factoring builder for small inputs where it is already adequate.
	sf, ok, err := polynomial.BuildSplittingFieldViaTower(splitInput, mainVar, dimBudget, time.Time{})
	if err != nil {
		return nil, false, err
	}
	if !ok || sf == nil {
		sf, ok, err = polynomial.BuildSplitFieldWithDeadline(splitInput, mainVar, dimBudget, time.Time{})
		if err != nil {
			return nil, false, err
		}
	}
	if !ok || sf == nil {
		return nil, false, nil // typed budget/scope decline (unsupported_common_residue_field)
	}

	crf := &CommonResidueField{SF: sf, Factors: orbits}
	// Record how often each orbit occurs in R (FactorUnivariateQ returns one entry per
	// multiplicity), so place-finding can tell "one place per residue" from "several places share
	// this residue" (Ferratica-lbk5).
	crf.OrbitMultiplicity = make([]int, len(orbits))
	for _, f := range factors {
		if f == nil || f.Degree() < 1 {
			continue
		}
		for i, orb := range orbits {
			if orb.Degree() == f.Degree() && monicPolyOverFieldEqual(orb, f) {
				crf.OrbitMultiplicity[i]++
				break
			}
		}
	}
	for _, coords := range sf.Roots {
		// Skip the zero residue (the root z=0), if present.
		if sf.IsZeroVec(coords) {
			continue
		}
		// Assign the root to the unique orbit factor it satisfies in K (exact verification).
		matched := -1
		for i, orb := range orbits {
			val, vok := sf.EvalRationalPolyAtRoot(orb, coords)
			if !vok {
				return nil, false, nil
			}
			if sf.IsZeroVec(val) {
				if matched != -1 {
					// A residue cannot satisfy two distinct irreducible factors; if it does,
					// our factorization/representation is inconsistent — decline, never guess.
					return nil, false, fmt.Errorf("BuildCommonResidueField: residue satisfies two factors")
				}
				matched = i
			}
		}
		if matched == -1 {
			return nil, false, fmt.Errorf("BuildCommonResidueField: residue satisfies no orbit factor in K")
		}
		crf.Roots = append(crf.Roots, CommonResidueRoot{
			OrbitIndex:  matched,
			OrbitFactor: orbits[matched],
			Coords:      coords,
		})
	}
	return crf, true, nil
}

// containsAssociate reports whether list already holds a scalar multiple of f (exact test:
// equal after making both monic). Used to reduce FactorUnivariateQ's one-entry-per-multiplicity
// output to the distinct irreducible factors (Ferratica-d4r5).
func containsAssociate(list []*polynomial.PolyOverField, f *polynomial.PolyOverField) bool {
	for _, g := range list {
		if g != nil && g.Degree() == f.Degree() && monicPolyOverFieldEqual(g, f) {
			return true
		}
	}
	return false
}

// IsZeroResidueForm reports whether the ℚ-linear combination Σ_k coeffs[k]·Roots[k] is exactly
// zero in K. This is the exact relation test that the residue ℚ-lattice (Phase C) is built on.
func (c *CommonResidueField) IsZeroResidueForm(coeffs []*big.Rat) bool {
	if len(coeffs) != len(c.Roots) {
		return false
	}
	acc := make([]*big.Rat, c.SF.Dim)
	for i := range acc {
		acc[i] = new(big.Rat)
	}
	for k, q := range coeffs {
		if q == nil || q.Sign() == 0 {
			continue
		}
		for i, x := range c.Roots[k].Coords {
			acc[i].Add(acc[i], new(big.Rat).Mul(q, x))
		}
	}
	return c.SF.IsZeroVec(acc)
}

// ResidueCoordMatrix returns the residues as rows of a rational matrix (row k = Roots[k] in the
// K-basis). Phase C row-reduces this to obtain the ℚ-basis and coordinate matrix m.
func (c *CommonResidueField) ResidueCoordMatrix() [][]*big.Rat {
	m := make([][]*big.Rat, len(c.Roots))
	for k := range c.Roots {
		m[k] = c.Roots[k].Coords
	}
	return m
}

// BuildCommonResidueFieldOverK is the K != Q entry point for Trager Ch.5 p.275: "the
// coefficients of R will come from some finitely generated extension of Q. This occurs when the
// integrand contains ... algebraic numbers. Let K be the field generated by the coefficients of
// R." It produces the same CommonResidueField that BuildCommonResidueField produces over Q, so
// the downstream Q-lattice (ResidueLattice, Trager's p.275 Gaussian elimination) is reused
// unchanged.
//
// Construction:
//  1. Descend: N = Norm_{K/Q}(Rz), and N* = N * m_K so that L contains K as well as every root
//     of R (the m_K factor is load-bearing — see polynomial.SplittingInputWithConstant).
//  2. Build L as the splitting field of N* over Q with the existing Q-only builders.
//  3. Fix ONE embedding phi: K -> L and keep only the roots of N satisfying R under phi. The
//     remaining roots belong to the conjugate integrand R^sigma and have no places on our
//     curve; admitting them would span a larger space than Trager's construction allows and
//     silently corrupt the residue basis.
//
// The caller supplies which embedding to use. Since phi and its conjugates give Galois-conjugate
// answers, a caller that cannot decide a priori should try each and keep the one whose assembled
// log part satisfies the exact derivative identity in the ORIGINAL field.
func BuildCommonResidueFieldOverK(
	Rz *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
	orbits []*polynomial.PolyOverField,
	branch int,
	dimBudget int,
) (*CommonResidueField, *ConstEmbedding, bool, error) {
	if Rz == nil || Rz.Degree() < 1 {
		return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: empty residue polynomial")
	}
	if field == nil || !field.HasAlgebraicConstants() ||
		field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: needs exactly one algebraic constant")
	}
	ac := field.ConstField.AlgebraicConstants[0]
	if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.Var == "" {
		return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: algebraic constant has no minimal polynomial")
	}
	constVar := ac.MinimalPoly.Var
	minPoly, err := polynomial.PolyMVToPolyOverFieldByVar(ac.MinimalPoly, constVar)
	if err != nil {
		return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: minimal polynomial: %w", err)
	}

	// Build L from the NONZERO residue part only. The bare z^k factor of R is the zero residues
	// at the branch places (Trager 5.4: for a single unnested radical the differential is regular
	// there); they contribute no logarithm and would only inflate the splitting field, which is
	// the one cost Trager says cannot be recovered later ("no escaping this expense", p.275).
	nonzero := productOfOrbits(orbits, Rz.Var)
	if nonzero == nil || nonzero.Degree() < 1 {
		return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: no nonzero residue orbits")
	}
	// Choose the SMALLEST field that actually works rather than splitting everything. Trager
	// p.275 warns the splitting field "may be of degree n factorial" and that "there is no
	// escaping this expense" — so it is worth not incurring more of it than the problem needs.
	// Splitting one norm factor frequently already produces a field containing every residue:
	// for this integrand the degree-4 factor's splitting field has dimension 8 and so contains
	// rho, zeta_3 and sqrt(3), hence rho*zeta and rho*zeta^2 as well. The degree-8 factor never
	// has to be split at all.
	//
	// Correctness does not rest on that being true: each candidate field is ACCEPTED only if the
	// embedding filter finds the full complement of deg(nonzero) residues in it. A field that is
	// too small is rejected, never silently used with a short residue list.
	norm, err := polynomial.NormToQ(nonzero, minPoly, constVar)
	if err != nil {
		return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: norm: %w", err)
	}
	normFactors, err := polynomial.FactorUnivariateQ(norm)
	if err != nil {
		return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: factoring the norm: %w", err)
	}
	want := nonzero.Degree()
	minInZ := polynomial.RenameMainVarPolyOverField(minPoly, nonzero.Var)

	for _, cand := range splittingCandidates(normFactors, norm, minInZ) {
		sf, ok, serr := polynomial.BuildSplitFieldComplete(cand, cand.Var, dimBudget)
		if serr != nil || !ok || sf == nil {
			continue
		}
		embs, eok, eerr := ConstEmbeddings(sf, minPoly, constVar)
		if eerr != nil || !eok || len(embs) == 0 {
			continue // this field does not contain K
		}
		if branch < 0 || branch >= len(embs) {
			return nil, nil, false, fmt.Errorf("BuildCommonResidueFieldOverK: branch %d out of range (%d embeddings)", branch, len(embs))
		}
		emb := embs[branch]
		roots, rerr := residuesUnderEmbedding(sf, emb, nonzero, orbits)
		if rerr != nil {
			return nil, nil, false, rerr
		}
		if len(roots) != want {
			continue // field too small: it does not contain every residue
		}
		crf := &CommonResidueField{SF: sf, Factors: orbits, Roots: roots, Emb: emb}
		// The multiplicities are counted in L, where the residues live, and left unrecorded
		// (nil, "unknown") when the count is inconsistent: see residueMultiplicitiesUnderEmbedding.
		if mult, mok := residueMultiplicitiesUnderEmbedding(sf, emb, Rz, roots, len(orbits)); mok {
			crf.OrbitMultiplicity = mult
		}
		return crf, emb, true, nil
	}
	return nil, nil, false, nil // typed decline: no adequate splitting field within budget
}

// residueMultiplicitiesUnderEmbedding returns, for each orbit, the multiplicity of its residues as
// roots of R under the fixed embedding phi: K -> L. This is the quantity Trager Ch.5 counts (printed
// p.278, Trager/images/Chapter 5/page_277.png): with R(Z) = prod (Z·D' - g) over the places above
// the roots of D (printed p.275, eq. (7) on p.276), "the degree of N1 will be the same as the number
// of places where the integrand had residue r, that is the same as the multiplicity of r in R".
// It is the K counterpart of the FactorUnivariateQ count in BuildCommonResidueField.
//
// It is counted in L rather than read off a factorization over K. factorResiduePolynomial returns
// the DISTINCT irreducible factors over K, one entry each, so it carries no multiplicity at all; and
// its square-free step (polynomial.Squarefree) works in Q(c)[z] with the constant c transcendental,
// where a factor repeated only modulo c's minimal polynomial (z^2 - 2c·z + 3 = (z - c)^2 when
// c^2 = 3) is invisible. In L both problems disappear: the multiplicity of a root r of R^phi is the
// least m with (R^phi)^(m)(r) != 0, because the characteristic is 0.
//
// ok=false (no record, so consumers treat the multiplicity as unknown, never as 1) unless every
// count is exact and consistent: each residue is a root of R^phi; all residues of one orbit share
// one multiplicity, as they must since they are conjugate over phi(K) and R^phi has coefficients in
// phi(K); and the multiplicities of the distinct residues add up to the number of NONZERO roots of
// R^phi counted with multiplicity, so the residues listed are all of them.
func residueMultiplicitiesUnderEmbedding(
	sf *polynomial.SplitField,
	emb *ConstEmbedding,
	Rz *polynomial.PolyOverField,
	roots []CommonResidueRoot,
	nOrbits int,
) ([]int, bool) {
	if sf == nil || emb == nil || Rz == nil || nOrbits < 1 || len(roots) == 0 {
		return nil, false
	}
	coeffs, ok := emb.EmbedPoly(Rz)
	if !ok || len(coeffs) == 0 {
		return nil, false
	}
	// Degree and order at 0 of R^phi, read off the embedded coefficients so a coefficient that is
	// zero in K but not syntactically zero is not miscounted.
	top, low := -1, -1
	for d, c := range coeffs {
		if c == nil || sf.IsZeroVec(c) {
			continue
		}
		if low < 0 {
			low = d
		}
		top = d
	}
	if top < 1 {
		return nil, false
	}
	nonzeroRoots := top - low

	mult := make([]int, nOrbits)
	total := 0
	for _, root := range roots {
		if root.OrbitIndex < 0 || root.OrbitIndex >= nOrbits || sf.IsZeroVec(root.Coords) {
			return nil, false
		}
		m := 0
		cur := coeffs[:top+1]
		for m <= top {
			val, vok := sf.EvalEmbeddedPolyAtRoot(cur, root.Coords)
			if !vok {
				return nil, false
			}
			if !sf.IsZeroVec(val) {
				break
			}
			m++
			cur = embeddedPolyDerivative(cur)
		}
		if m < 1 || m > top {
			return nil, false // not a root of R^phi, or every derivative vanished
		}
		if prev := mult[root.OrbitIndex]; prev != 0 && prev != m {
			return nil, false // conjugate residues with different multiplicities: inconsistent input
		}
		mult[root.OrbitIndex] = m
		total += m
	}
	for _, m := range mult {
		if m < 1 {
			return nil, false // an orbit with no residue in the list
		}
	}
	if total != nonzeroRoots {
		return nil, false
	}
	return mult, true
}

// embeddedPolyDerivative differentiates a polynomial given by its coefficient vectors in L, indexed
// by degree (the form ConstEmbedding.EmbedPoly returns).
func embeddedPolyDerivative(coeffs [][]*big.Rat) [][]*big.Rat {
	if len(coeffs) <= 1 {
		return [][]*big.Rat{nil}
	}
	out := make([][]*big.Rat, len(coeffs)-1)
	for d := 1; d < len(coeffs); d++ {
		c := coeffs[d]
		if c == nil {
			continue
		}
		scale := big.NewRat(int64(d), 1)
		v := make([]*big.Rat, len(c))
		for i, x := range c {
			if x == nil {
				v[i] = new(big.Rat)
				continue
			}
			v[i] = new(big.Rat).Mul(scale, x)
		}
		out[d-1] = v
	}
	return out
}

// residuesUnderEmbedding keeps exactly those elements of L that satisfy Rz under emb, and
// assigns each to the unique K-orbit factor it satisfies. Roots of the conjugate R^sigma are
// rejected here — that rejection is the whole point (Trager p.275).
func residuesUnderEmbedding(
	sf *polynomial.SplitField,
	emb *ConstEmbedding,
	Rz *polynomial.PolyOverField,
	orbits []*polynomial.PolyOverField,
) ([]CommonResidueRoot, error) {
	candidates, err := candidateRootsInField(sf, emb, Rz)
	if err != nil {
		return nil, err
	}
	var out []CommonResidueRoot
	for _, r := range candidates {
		if sf.IsZeroVec(r) {
			continue // the zero residue contributes no logarithm
		}
		isRes, rerr := emb.IsRootOfEmbedded(Rz, r)
		if rerr != nil {
			return nil, rerr
		}
		if !isRes {
			continue // belongs to the conjugate integrand
		}
		matched := -1
		for i, orb := range orbits {
			if orb == nil || orb.Degree() < 1 {
				continue
			}
			hit, oerr := emb.IsRootOfEmbedded(orb, r)
			if oerr != nil {
				return nil, oerr
			}
			if hit {
				if matched != -1 {
					return nil, fmt.Errorf("residuesUnderEmbedding: residue satisfies two distinct orbit factors")
				}
				matched = i
			}
		}
		if matched == -1 {
			return nil, fmt.Errorf("residuesUnderEmbedding: residue satisfies no orbit factor over K")
		}
		out = append(out, CommonResidueRoot{
			OrbitIndex:  matched,
			OrbitFactor: orbits[matched],
			Coords:      r,
		})
	}
	return out, nil
}

// candidateRootsInField collects the elements of L that could be residues: the roots of the
// rational factors of Norm_{K/Q}(Rz) that split completely in L.
//
// This is deliberately collected FACTOR BY FACTOR rather than in one call.
// RootsOfPolynomialInField is all-or-nothing (it requires len(roots) == deg f), so a single
// conjugate factor that does not split in L would otherwise discard every root we can obtain,
// including the residues we actually need. A factor that fails to split simply contributes
// nothing here; the caller's exact residue-count check is what decides whether the field was
// adequate, so a short list is rejected rather than silently used.
func candidateRootsInField(
	sf *polynomial.SplitField,
	emb *ConstEmbedding,
	Rz *polynomial.PolyOverField,
) ([][]*big.Rat, error) {
	search := Rz
	if norm, err := polynomial.NormToQ(Rz, emb.MinPoly, emb.ConstVar); err == nil && norm != nil {
		search = norm
	}
	factors, err := polynomial.FactorUnivariateQ(search)
	if err != nil || len(factors) == 0 {
		factors = []*polynomial.PolyOverField{search}
	}
	seen := make(map[string]bool)
	var out [][]*big.Rat
	for _, fac := range factors {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		roots, ok, rerr := sf.RootsOfPolynomialInField(fac, fac.Var)
		if rerr != nil || !ok {
			continue // this conjugate factor does not split in L; it need not
		}
		for _, r := range roots {
			key := fmt.Sprint(r)
			if seen[key] {
				continue
			}
			seen[key] = true
			out = append(out, r)
		}
	}
	return out, nil
}

// productOfOrbits multiplies the nonzero residue orbit factors together, giving the squarefree
// nonzero part of R.
func productOfOrbits(orbits []*polynomial.PolyOverField, mainVar string) *polynomial.PolyOverField {
	var acc *polynomial.PolyOverField
	for _, o := range orbits {
		if o == nil || o.Degree() < 1 {
			continue
		}
		if acc == nil {
			acc = o
			continue
		}
		acc = acc.Mul(o)
	}
	return acc
}

// splittingCandidates orders the polynomials whose splitting fields are worth trying, cheapest
// first: each individual norm factor (times the constant's minimal polynomial, so K is always
// present), then the whole norm as a last resort.
func splittingCandidates(
	normFactors []*polynomial.PolyOverField,
	norm, minInZ *polynomial.PolyOverField,
) []*polynomial.PolyOverField {
	var cands []*polynomial.PolyOverField
	sorted := append([]*polynomial.PolyOverField(nil), normFactors...)
	sort.SliceStable(sorted, func(i, j int) bool {
		if sorted[i] == nil || sorted[j] == nil {
			return sorted[j] == nil
		}
		return sorted[i].Degree() < sorted[j].Degree()
	})
	for _, f := range sorted {
		if f == nil || f.Degree() < 1 {
			continue
		}
		cands = append(cands, f.Mul(minInZ))
	}
	if norm != nil && norm.Degree() >= 1 {
		cands = append(cands, norm.Mul(minInZ))
	}
	return cands
}
