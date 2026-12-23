// algebraic/mixed_log_part_trace.go
//
// Non-elementarity from Q-DEPENDENT algebraic residues, without leaving the field of one root
// (Ferratica-klnpt). mixed_log_part_algebraic.go proves non-elementarity from one
// divisor X(c) only when c is no Q-combination of the other residues. This file gives the test
// for the other cases: residues that are dependent (z^3 − 2: the roots sum to 0), and residues c
// whose −c is not a residue.
//
// THE STATEMENT. Let V be the Q-span of the τ_p (Bronstein 1990, Prop 2.13, pp.141-142), r_1..r_l
// a basis, τ_p = Σ_i (q_ip/h_i)·r_i and D_i = Σ_p q_ip·p. For a Q-linear form λ on V put
//
//	D_λ = Σ_p λ(τ_p)·p = Σ_i (λ(r_i)/h_i)·D_i.
//
// If (E₂) has a solution, every D_i has a principal multiple (Prop 2.13; Prop 2.24 for (E₄)), so
// every D_λ has one. A D_λ without a principal multiple therefore proves that there is no
// solution. No basis is needed for that: any λ will do.
//
// THE FORMS USED. Let c be a root of a Q-irreducible factor of R(z), E = Q(c), L the splitting
// field of R, and μ a Q-linear form on E with μ(1) = 0. Put λ = μ ∘ Tr_{L/E}/[L:E] on L ⊇ V. The
// roots of R other than the rational ones are the roots of the irreducible factors G of R over E,
// and Tr_{L/E}/[L:E] sends every root of G to s_G/deg G, s_G ∈ E the sum of the roots of G (the
// trace is transitive, and the trace of a root of G over E is minus the second coefficient of G:
// Lang, Algebra, VI §5 Thm 5.1, p.285). The rational residues, at any place, are sent to 0 by μ.
// So
//
//	D_λ = Σ_G μ(s_G/deg G)·δ_G,   δ_G = Σ r_p·p over the places with τ_p/r_p a root of G,
//
// which is defined over E(x): δ_G is found by gcds in E(x)[θ] (cutPoly). The forms that vanish on
// 1 are spanned by the coordinates of z, …, z^(d−1) in the power basis of E. The μ taken give
// the same divisors up to Q-combinations (traceForms): the nonzero rows of the reduced row
// echelon form of the matrix (coordinate i of s_G/deg G), which have fewer and smaller entries.
// That matters because a principality test costs by the size of the divisor.
//
// With c independent of the other residues, X(c) is a combination of these D_λ, so nothing the
// one-divisor test proves is lost; it is kept because it needs no factor of degree ≥ 2.
//
// SCOPE (CLAUDE.md §7: declines, never decides). The residues at the places over θ = ∞ and at the
// special places enter δ_G like the finite ones (mixed_outer_places.go); a rational one is killed
// by μ. A place count that does not match the multiplicity declines. When no D_λ is proved to have no principal multiple (each one has one,
// or is undecided), nothing is concluded: the forms above need not separate V, and the matching
// positive construction (the generators of the D_λ, summed over the conjugates of c) is not
// implemented.
package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// rationalCoords returns the coordinates of e ∈ E in the power basis 1, z, …, z^(d−1), or false
// when e is not an element of E with rational coordinates.
func (F *mxField) rationalCoords(e *polynomial.RationalFunc) ([]*big.Rat, bool) {
	d := F.degree()
	cs, ok := F.k.powerBasisCoeffs(F.canon(e))
	if !ok {
		return nil, false
	}
	out := make([]*big.Rat, d)
	for i := range out {
		out[i] = new(big.Rat)
		if i < len(cs) && cs[i] != nil && !cs[i].IsZero() {
			v, isRat := mxRFRat(cs[i].Simplify())
			if !isRat {
				return nil, false
			}
			out[i] = v
		}
	}
	return out, true
}

// yMul multiplies two elements Σ a_i·y^i of k_E[θ][y]/(y^n − g).
func (d *mixedPlaceData) yMul(F *mxField, a, b []mxPoly) []mxPoly {
	out := make([]mxPoly, d.n)
	for i := range a {
		if mxIsZero(a[i]) {
			continue
		}
		for j := range b {
			if mxIsZero(b[j]) {
				continue
			}
			term, k := F.mul(a[i], b[j]), i+j
			if k >= d.n {
				term, k = F.mul(term, d.g), k-d.n
			}
			out[k] = mxAdd(out[k], term)
		}
	}
	return out
}

// cutPoly finds the places over the roots of T whose τ_p/r_p is a root of G(w) = Σ G[i]·w^i, G of
// degree ≥ 1 with coefficients in the field of F. At the place (α, β) that value is
// A(α, β)/T'(α) (Prop 2.6), so the condition is H(α, β) = 0 for the homogenized
//
//	H = Σ_i G[i]·A^i·T'^(m−i)   in k_E[θ][y]/(y^n − g),
//
// and cutBy reads the places off H as cut does off A − z₀·T', which is the case G = w − z₀.
// count is then the number of roots of G met, with multiplicity: deg G times the multiplicity of
// the factor of R that G divides.
func (d *mixedPlaceData) cutPoly(F *mxField, G []*polynomial.RationalFunc) (*mixedPlaceCut, bool) {
	m := len(G) - 1
	if m < 1 || mxRFZero(G[m]) || len(d.A) != d.n {
		return nil, false
	}
	H := make([]mxPoly, d.n)
	H[0] = mxConst(G[m])
	power := mxOne() // T'^(m−i)
	for i := m - 1; i >= 0; i-- {
		power = F.mul(power, d.TPrime)
		H = d.yMul(F, H, d.A)
		if !mxRFZero(G[i]) {
			H[0] = mxAdd(H[0], F.scale(power, G[i]))
		}
	}
	return d.cutBy(F, H)
}

// mixedTracePiece is δ_G for one factor G over E of the minimal polynomial of a residue, with the
// coordinates of s_G/deg G. δ_G has the finite normal places and the outer ones
// (mixed_outer_places.go).
type mixedTracePiece struct {
	cut    *mixedResidueCut
	coords []*big.Rat
}

// tracePieces factors the minimal polynomial of every irrational residue (the factors of R, and
// those of the values at the outer places) over E and cuts out δ_G for each factor G on which some
// form with μ(1) = 0 is nonzero. false is a decline.
func (e *mixedOrbitEngine) tracePieces(F *mxField) ([]mixedTracePiece, bool) {
	const w = mixedResultantZVar + "_w"
	var pieces []mixedTracePiece
	for _, fac := range e.factors {
		if hzDeg(fac.P) < 2 {
			continue // a rational residue: μ(1) = 0
		}
		parts, certified, err := factorOverNumberFieldCertifiedFn(hzToPOF(fac.P, w), F.k.P, F.zVar(), w)
		if err != nil || !certified {
			return nil, false
		}
		degree := 0
		for _, G := range parts {
			if G == nil || G.Degree() < 1 {
				continue
			}
			m := G.Degree()
			degree += m
			coeffs := make([]*polynomial.RationalFunc, m+1)
			for i, c := range coeffsFromPoly(G, m+1) {
				coeffs[i] = polynomial.NewRationalZero()
				if c != nil {
					coeffs[i] = F.canon(c)
				}
			}
			if !coeffs[m].Sub(polynomial.NewRationalOne()).IsZero() {
				return nil, false
			}
			v, ok := F.rationalCoords(coeffs[m-1].Neg())
			if !ok {
				return nil, false
			}
			vanishes := true
			for i := range v {
				v[i].Quo(v[i], big.NewRat(int64(m), 1))
				vanishes = vanishes && (i == 0 || v[i].Sign() == 0)
			}
			if vanishes {
				continue // s_G is rational: every form with μ(1) = 0 kills it
			}
			cut, ok := e.cutPoly(F, coeffs)
			if !ok || cut.finite.count != fac.mult*m || cut.count != (fac.mult+fac.outer)*m {
				return nil, false
			}
			pieces = append(pieces, mixedTracePiece{cut: cut, coords: v})
		}
		if degree != hzDeg(fac.P) {
			return nil, false
		}
	}
	return pieces, true
}

// mixedTraceForm is a form μ on E with μ(1) = 0, scaled so that its values on the pieces are
// integers without a common factor.
type mixedTraceForm struct {
	mu     []*big.Rat // μ(z), …, μ(z^(d−1))
	coeffs []*big.Int // μ(s_G/deg G), one per piece
}

// traceForms returns forms that span the forms vanishing on 1, as far as the pieces see them: the
// nonzero rows of the reduced row echelon form of M = (coordinate i of s_G/deg G), i = 1..d−1,
// each scaled to a primitive integer vector, the smallest divisors first. The row operations are
// carried on an identity block, which gives μ for the certificate.
func traceForms(pieces []mixedTracePiece, d int) []mixedTraceForm {
	cols := len(pieces)
	rows := make([][]*big.Rat, d-1)
	for i := range rows {
		rows[i] = make([]*big.Rat, cols+d-1)
		for g := range pieces {
			rows[i][g] = new(big.Rat).Set(pieces[g].coords[i+1])
		}
		for k := 0; k < d-1; k++ {
			rows[i][cols+k] = new(big.Rat)
		}
		rows[i][cols+i].SetInt64(1)
	}
	rank := 0
	for col := 0; col < cols && rank < len(rows); col++ {
		pivot := -1
		for r := rank; r < len(rows); r++ {
			if rows[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		rows[rank], rows[pivot] = rows[pivot], rows[rank]
		inv := new(big.Rat).Inv(rows[rank][col])
		for k := range rows[rank] {
			rows[rank][k] = new(big.Rat).Mul(rows[rank][k], inv)
		}
		for r := range rows {
			if r == rank || rows[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(rows[r][col])
			for k := range rows[r] {
				rows[r][k] = new(big.Rat).Sub(rows[r][k], new(big.Rat).Mul(factor, rows[rank][k]))
			}
		}
		rank++
	}
	forms := make([]mixedTraceForm, 0, rank)
	for _, row := range rows[:rank] {
		// The least N with N·row integral on the pieces, over the gcd of the numerators.
		lcm, gcd := big.NewInt(1), new(big.Int)
		for _, v := range row[:cols] {
			lcm.Mul(lcm, new(big.Int).Quo(v.Denom(), new(big.Int).GCD(nil, nil, lcm, v.Denom())))
		}
		for _, v := range row[:cols] {
			gcd.GCD(nil, nil, gcd, new(big.Int).Abs(new(big.Rat).Mul(v, new(big.Rat).SetInt(lcm)).Num()))
		}
		scale := new(big.Rat).SetFrac(lcm, gcd)
		form := mixedTraceForm{}
		for _, v := range row[:cols] {
			form.coeffs = append(form.coeffs, new(big.Rat).Mul(v, scale).Num())
		}
		for _, v := range row[cols:] {
			form.mu = append(form.mu, new(big.Rat).Mul(v, scale))
		}
		forms = append(forms, form)
	}
	size := func(f mixedTraceForm) *big.Int {
		s := new(big.Int)
		for g, k := range f.coeffs {
			s.Add(s, new(big.Int).Mul(new(big.Int).Abs(k), big.NewInt(int64(pieces[g].cut.count))))
		}
		return s
	}
	sort.SliceStable(forms, func(a, b int) bool { return size(forms[a]).Cmp(size(forms[b])) < 0 })
	return forms
}

// traceDivisor returns Σ_G coeffs[G]·δ_G, or nil when a coefficient does not fit a machine
// integer or the degree is not zero.
func (e *mixedOrbitEngine) traceDivisor(pieces []mixedTracePiece, coeffs []*big.Int) []MixedPlaceGroup {
	if len(coeffs) != len(pieces) {
		return nil
	}
	var divisor []MixedPlaceGroup
	degree := new(big.Int)
	for g, p := range pieces {
		k := coeffs[g]
		if k.Sign() == 0 {
			continue
		}
		if !k.IsInt64() || int64(int32(k.Int64())) != k.Int64() {
			return nil
		}
		divisor = append(divisor, e.groups(p.cut, int(k.Int64()))...)
		degree.Add(degree, new(big.Int).Mul(k, big.NewInt(int64(p.cut.count))))
	}
	if degree.Sign() != 0 {
		return nil // Σ μ(s_G)·mult = μ(a rational number) = 0: a nonzero degree is a wrong count
	}
	return divisor
}

// traceProof looks for a form λ of the head of this file whose D_λ has no principal multiple. It
// sets the proof and returns true, or returns false (a decline).
func (e *mixedOrbitEngine) traceProof(F *mxField, curve *MixedRadicalCurve, root string) bool {
	pieces, ok := e.tracePieces(F)
	if !ok || len(pieces) == 0 {
		return false
	}
	z := F.zVar()
	for _, form := range traceForms(pieces, F.degree()) {
		divisor := e.traceDivisor(pieces, form.coeffs)
		if len(divisor) == 0 {
			continue
		}
		tor, err := curve.DecideTorsion(divisor)
		if err != nil || tor == nil || tor.Status != MixedTorsionInfinite {
			continue
		}
		values := make([]string, len(form.mu))
		for k, v := range form.mu {
			values[k] = fmt.Sprintf("μ(%s^%d) = %s", z, k+1, v.RatString())
		}
		e.out.proof = &MixedLogCaseCertificate{
			Step: "log part",
			Reason: fmt.Sprintf("%s; for %s, with E = Q(%s) and L the splitting field of the residues, λ = μ ∘ Tr_{L/E}/[L:E], μ the Q-linear form on E with μ(1) = 0 and %s, is a Q-linear form on the residues that vanishes on Q, and D_λ = Σ_p λ(τ_p)·p = Σ_G λ(s_G/deg G)·δ_G, over the irreducible factors G over E of the minimal polynomials of the residues, with root sum s_G and δ_G the places with τ_p/r_p a root of G counted with r_p, is defined over E and no positive multiple of it is principal: %s. If %s had a solution, D_λ = Σ_i (λ(r_i)/h_i)·D_i would be a Q-combination of divisors with principal multiples",
				e.residues, root, z, strings.Join(values, ", "), tor.Reason, e.equation),
			Theorem: e.theorem + "; Trager Ch.5 §5.2, p.276, and Ch.6 Thm 6.4, Cor 6.5 and §6.3, pp.283–284; Lang, Algebra, VI §5 Thm 5.1, p.285; Stichtenoth Thm 3.6.3, p.114",
		}
		return true
	}
	return false
}
