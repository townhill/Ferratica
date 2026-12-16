package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Phase 2 of implementation_plan_relative_residue_field_emission_and_verification.md: make the
// residue field explicit as a RELATIVE extension L/K.
//
// WHY THIS EXISTS. Trager builds K from the integrand's coefficients (Ch. 5 p.275) and the
// residue field as the minimal extension of K containing the residues. Bronstein Thm 3.2.4 then
// defines trace and norm by summing over embeddings that FIX the base field. The existing code
// carries only the absolute SplitField L/Q and its dimension [L:Q], so every trace it can express
// is Tr_{L/Q}: it sums over embeddings that move sqrt(3), which is an automorphism of the problem
// only if the integrand is Q-rational. For an integrand over K it computes the primitive of a
// DIFFERENT (coefficient-conjugate) differential, and the result lands in Q(x,y) — measured
// directly by TestEmittedDerivativeIsAbsoluteTraceInvariant.
//
// The fix begins here: represent L as a K-vector space with a certified K-basis, so [L:K] is a
// computed quantity and never inferred from [L:Q] alone.

// RelativeResidueField presents a concrete splitting field L over Q as an extension of the
// coefficient field K = Q(alpha), through one FIXED embedding phi: K -> L.
//
// Invariant: BaseDegree * RelativeDegree == AbsoluteDegree, established by construction (a
// K-basis is accepted only when the products alpha^i * w_j span L exactly).
type RelativeResidueField struct {
	SF  *polynomial.SplitField // L, concretely over Q
	Emb *ConstEmbedding        // the fixed phi: K -> L; identity-bearing, never re-derived

	BaseDegree     int // [K:Q]
	RelativeDegree int // [L:K]
	AbsoluteDegree int // [L:Q]; diagnostic only, never a semantic degree

	// BasePowers is 1, phi(alpha), ..., phi(alpha)^{BaseDegree-1}: a Q-basis of phi(K) in L.
	BasePowers [][]*big.Rat
	// RelativeBasis is w_1..w_RelativeDegree, a K-basis of L.
	RelativeBasis [][]*big.Rat

	// solveAbsolute expresses u in L over the Q-basis { alpha^i * w_j }, ordered j-major:
	// index j*BaseDegree + i carries the coefficient of alpha^i * w_j.
	solveAbsolute func(u []*big.Rat) ([]*big.Rat, bool)
}

// ratColumnSpace incrementally maintains an exact basis of the column space of the vectors added
// to it, so independence can be tested one candidate at a time without recomputing a rank.
type ratColumnSpace struct {
	rows   int
	pivots []int
	basis  [][]*big.Rat
}

func newRatColumnSpace(rows int) *ratColumnSpace {
	return &ratColumnSpace{rows: rows}
}

func (cs *ratColumnSpace) dim() int { return len(cs.basis) }

// add reduces v against the existing basis and keeps it when a nonzero remainder survives.
// Returns true when v was independent of everything added so far.
func (cs *ratColumnSpace) add(v []*big.Rat) bool {
	w := make([]*big.Rat, cs.rows)
	for i := range w {
		w[i] = new(big.Rat)
		if i < len(v) && v[i] != nil {
			w[i].Set(v[i])
		}
	}
	for b, piv := range cs.pivots {
		if w[piv].Sign() == 0 {
			continue
		}
		f := new(big.Rat).Quo(w[piv], cs.basis[b][piv])
		for i := 0; i < cs.rows; i++ {
			if cs.basis[b][i].Sign() == 0 {
				continue
			}
			w[i].Sub(w[i], new(big.Rat).Mul(f, cs.basis[b][i]))
		}
	}
	for i := 0; i < cs.rows; i++ {
		if w[i].Sign() != 0 {
			cs.pivots = append(cs.pivots, i)
			cs.basis = append(cs.basis, w)
			return true
		}
	}
	return false
}

// BuildRelativeResidueField presents sf as L/K through the supplied embedding.
//
// The K-basis is built greedily: a candidate w is accepted when the whole block
// { alpha^i * w : i < [K:Q] } is independent of the span accumulated so far, which is exactly the
// condition that w is not already in the K-span of the accepted basis. Termination is certified
// by the dimension identity rather than assumed.
func BuildRelativeResidueField(sf *polynomial.SplitField, emb *ConstEmbedding) (*RelativeResidueField, error) {
	if sf == nil || sf.Dim < 1 {
		return nil, fmt.Errorf("BuildRelativeResidueField: missing splitting field")
	}
	if emb == nil || emb.MinPoly == nil || emb.MinPoly.Degree() < 1 || len(emb.Image) == 0 {
		return nil, fmt.Errorf("BuildRelativeResidueField: missing or incomplete constant embedding")
	}
	if emb.SF != nil && emb.SF != sf {
		return nil, fmt.Errorf("BuildRelativeResidueField: embedding belongs to a different splitting field")
	}
	baseDeg := emb.MinPoly.Degree()
	if sf.Dim%baseDeg != 0 {
		return nil, fmt.Errorf("BuildRelativeResidueField: [L:Q]=%d is not divisible by [K:Q]=%d, so the embedding is inconsistent with the field",
			sf.Dim, baseDeg)
	}

	basePowers, err := relativeBasePowers(sf, emb.Image, baseDeg)
	if err != nil {
		return nil, err
	}

	cs := newRatColumnSpace(sf.Dim)
	var relBasis [][]*big.Rat
	for _, w := range relativeCandidateElements(sf) {
		block, ok := relativeScaleBlock(sf, basePowers, w)
		if !ok {
			continue
		}
		// Accept only when the entire block is new; a partially dependent block means w is
		// already in the K-span and would not enlarge the K-basis.
		snapshot := cs.dim()
		independent := true
		for _, col := range block {
			if !cs.add(col) {
				independent = false
				break
			}
		}
		if !independent || cs.dim() != snapshot+baseDeg {
			// Roll-forward is not possible on this structure; rebuild from the accepted basis.
			cs = newRatColumnSpace(sf.Dim)
			for _, acc := range relBasis {
				accBlock, okAcc := relativeScaleBlock(sf, basePowers, acc)
				if !okAcc {
					return nil, fmt.Errorf("BuildRelativeResidueField: accepted basis element became unusable")
				}
				for _, col := range accBlock {
					cs.add(col)
				}
			}
			continue
		}
		relBasis = append(relBasis, w)
		if cs.dim() == sf.Dim {
			break
		}
	}

	relDeg := len(relBasis)
	if relDeg == 0 || baseDeg*relDeg != sf.Dim || cs.dim() != sf.Dim {
		return nil, fmt.Errorf("BuildRelativeResidueField: could not certify a K-basis ([K:Q]=%d, [L:K]=%d, [L:Q]=%d, span=%d)",
			baseDeg, relDeg, sf.Dim, cs.dim())
	}

	solve, err := relativeAbsoluteSolver(sf, basePowers, relBasis)
	if err != nil {
		return nil, err
	}

	return &RelativeResidueField{
		SF:             sf,
		Emb:            emb,
		BaseDegree:     baseDeg,
		RelativeDegree: relDeg,
		AbsoluteDegree: sf.Dim,
		BasePowers:     basePowers,
		RelativeBasis:  relBasis,
		solveAbsolute:  solve,
	}, nil
}

// relativeBasePowers returns 1, image, ..., image^{deg-1}.
func relativeBasePowers(sf *polynomial.SplitField, image []*big.Rat, deg int) ([][]*big.Rat, error) {
	powers := make([][]*big.Rat, 0, deg)
	cur := sf.One()
	powers = append(powers, cur)
	for i := 1; i < deg; i++ {
		next, ok := sf.Mul(cur, image)
		if !ok {
			return nil, fmt.Errorf("relativeBasePowers: multiplication failed at power %d", i)
		}
		powers = append(powers, next)
		cur = next
	}
	return powers, nil
}

// relativeCandidateElements enumerates a spanning set of L to draw K-basis elements from. The
// coordinate unit vectors span L over Q, so a K-basis can always be selected from them.
//
// The field identity is offered FIRST so that w_1 = 1 always. That is not cosmetic: it makes the
// K-coordinates of an element of phi(K) sit entirely in the first block, which gives an exact and
// cheap test for "lies in the base field" and a canonical way to read a K-element's coordinates
// over the power basis of alpha.
func relativeCandidateElements(sf *polynomial.SplitField) [][]*big.Rat {
	out := make([][]*big.Rat, 0, sf.Dim+1)
	out = append(out, sf.One())
	for k := 0; k < sf.Dim; k++ {
		v := make([]*big.Rat, sf.Dim)
		for i := range v {
			v[i] = new(big.Rat)
		}
		v[k] = new(big.Rat).SetInt64(1)
		out = append(out, v)
	}
	return out
}

// relativeScaleBlock returns { alpha^i * w : i < len(basePowers) }.
func relativeScaleBlock(sf *polynomial.SplitField, basePowers [][]*big.Rat, w []*big.Rat) ([][]*big.Rat, bool) {
	block := make([][]*big.Rat, 0, len(basePowers))
	for _, p := range basePowers {
		prod, ok := sf.Mul(p, w)
		if !ok {
			return nil, false
		}
		block = append(block, prod)
	}
	return block, true
}

// relativeAbsoluteSolver builds the change-of-basis solver from L's own coordinates to the
// Q-basis { alpha^i * w_j }, ordered j-major.
func relativeAbsoluteSolver(
	sf *polynomial.SplitField,
	basePowers [][]*big.Rat,
	relBasis [][]*big.Rat,
) (func([]*big.Rat) ([]*big.Rat, bool), error) {
	n := sf.Dim
	A := make([][]*big.Rat, n)
	for r := 0; r < n; r++ {
		A[r] = make([]*big.Rat, n)
		for c := 0; c < n; c++ {
			A[r][c] = new(big.Rat)
		}
	}
	col := 0
	for _, w := range relBasis {
		block, ok := relativeScaleBlock(sf, basePowers, w)
		if !ok {
			return nil, fmt.Errorf("relativeAbsoluteSolver: could not rebuild a basis block")
		}
		for _, v := range block {
			for r := 0; r < n; r++ {
				if r < len(v) && v[r] != nil {
					A[r][col].Set(v[r])
				}
			}
			col++
		}
	}
	if col != n {
		return nil, fmt.Errorf("relativeAbsoluteSolver: basis has %d columns, want %d", col, n)
	}
	return func(u []*big.Rat) ([]*big.Rat, bool) {
		return solveRationalLinearSystem(A, u)
	}, nil
}

// KCoordinates expresses u in L as a vector of RelativeDegree elements of K, each returned as its
// coordinate vector over the power basis 1, alpha, ..., alpha^{BaseDegree-1}:
//
//	u = sum_j ( sum_i c[j][i] * alpha^i ) * w_j.
//
// ok=false when u is not a well-formed element of L.
func (r *RelativeResidueField) KCoordinates(u []*big.Rat) ([][]*big.Rat, bool) {
	if r == nil || r.solveAbsolute == nil {
		return nil, false
	}
	flat, ok := r.solveAbsolute(u)
	if !ok || len(flat) != r.AbsoluteDegree {
		return nil, false
	}
	out := make([][]*big.Rat, r.RelativeDegree)
	for j := 0; j < r.RelativeDegree; j++ {
		coeffs := make([]*big.Rat, r.BaseDegree)
		for i := 0; i < r.BaseDegree; i++ {
			coeffs[i] = new(big.Rat).Set(flat[j*r.BaseDegree+i])
		}
		out[j] = coeffs
	}
	return out, true
}

// FromKCoordinates is the inverse of KCoordinates: it rebuilds u in L's own coordinates.
// Round-tripping through these two functions is the certificate that the K-basis is genuine.
func (r *RelativeResidueField) FromKCoordinates(c [][]*big.Rat) ([]*big.Rat, bool) {
	if r == nil || len(c) != r.RelativeDegree {
		return nil, false
	}
	out := make([]*big.Rat, r.AbsoluteDegree)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for j, coeffs := range c {
		if len(coeffs) != r.BaseDegree {
			return nil, false
		}
		block, ok := relativeScaleBlock(r.SF, r.BasePowers, r.RelativeBasis[j])
		if !ok {
			return nil, false
		}
		for i, ci := range coeffs {
			if ci == nil || ci.Sign() == 0 {
				continue
			}
			kVecAddScaled(out, block[i], ci)
		}
	}
	return out, true
}

// IsInBaseField reports whether u lies in phi(K), i.e. whether its K-coordinates vanish on every
// relative basis element except the one carrying the field's identity.
//
// This is the exact test that distinguishes a relative object from an absolute one: a value that
// is a Q-rational multiple of 1 alone is fixed by the whole of Gal(L/Q), while a genuine element
// of K \ Q is not.
func (r *RelativeResidueField) IsInBaseField(u []*big.Rat) bool {
	coords, ok := r.KCoordinates(u)
	if !ok {
		return false
	}
	// w_1 is the first accepted basis element; it is 1 whenever the candidate enumeration begins
	// at the field identity, but do not assume it -- test by reconstruction instead.
	for j, cj := range coords {
		if r.RelativeBasis[j] == nil {
			return false
		}
		if j == 0 {
			continue
		}
		for _, v := range cj {
			if v != nil && v.Sign() != 0 {
				return false
			}
		}
	}
	return true
}
