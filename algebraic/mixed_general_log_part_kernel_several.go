package algebraic

import (
	"math/big"
	"sort"

	"ferratica/polynomial"
)

// The kernel vector of mixed_general_log_part_kernel.go when k has several generators, for
// instance Q(x, exp(x)) below a logarithm (Ferratica-6nbz4). The file comment there
// states the contract: a vector is returned only after it has been multiplied into every row
// exactly, and "no kernel" only on a nonzero minor.

// mgkSpecializedKernel is the route for several generators of k: the Kronecker substitution
// first, and elimination over k when it does not decide.
//
// For the elimination, the rank profile at a rational point gives pivot rows I and pivot columns
// J with the minor A[I, J] nonzero there, hence nonzero in k. If J is every column the matrix has
// full column rank and no kernel: proved by that minor. Otherwise the kernel lies in that of the
// rows I, where Gauss-Jordan elimination finds a vector, and the vector is checked against every
// row.
func mgkSpecializedKernel(rows [][]*polynomial.RationalFunc, ncols int, vars []string) ([]*polynomial.RationalFunc, mixedGeneralLogStatus) {
	if v, status, decided := mgkKroneckerKernel(rows, ncols, vars); decided {
		return v, status
	}
	prof, ok := mgkRationalProfile(rows, ncols, vars)
	if !ok {
		return mgkFirstSolution(mxNullspace(rows, ncols))
	}
	if len(prof.cols) == ncols {
		return nil, mixedGeneralLogNone
	}
	if len(prof.rows) < len(rows) {
		selected := make([][]*polynomial.RationalFunc, len(prof.rows))
		for a, i := range prof.rows {
			selected[a] = rows[i]
		}
		sols := mxNullspace(selected, ncols)
		if len(sols) == 0 {
			// The kernel of the whole matrix lies in that of the selected rows.
			return nil, mixedGeneralLogNone
		}
		if mgkAnnihilates(rows, sols[0]) {
			return sols[0], mixedGeneralLogFound
		}
	}
	return mgkFirstSolution(mxNullspace(rows, ncols))
}

// mgkRankProfile is the pivot rows and columns of a matrix at one point, both ascending.
type mgkRankProfile struct {
	rows, cols []int
}

// mgkKroneckerBases are the bases N of the substitution below, tried in turn.
var mgkKroneckerBases = []int{8, 32}

// mgkKroneckerMaxTerms bounds the size of a vector that is decoded and checked.
const mgkKroneckerMaxTerms = 4096

// mgkKroneckerKernel reduces several generators v_0, …, v_s of k to one by the substitution
// σ: v_i ↦ v_0^(N^i), and hands the matrix σ(A) over Q(v_0) to the modular solver. decided =
// false means that the caller must use another method.
//
// σ is a ring homomorphism on the polynomials in the generators, and it is injective on those of
// degree below N in each generator: the exponents (a_0, …, a_s) are the base-N digits of
// Σ a_i·N^i. Two conclusions are drawn, each exact:
//
//   - σ(A) of full column rank: a maximal minor of σ(A) is σ of the same minor of A times a
//     nonzero factor (the rows are cleared of denominators separately), so that minor of A is
//     not 0 and A has no kernel either.
//   - a kernel vector of σ(A): its entries are read back digit by digit, and the vector over k
//     that results is returned only if it annihilates EVERY row of A, which is checked in k.
//     A kernel vector of A with entries of degree N or more, or a rank that drops under σ,
//     fails that check, and the next base or the elimination takes over.
//
// The substitution is the device of Kronecker for reducing multivariate polynomial arithmetic to
// univariate (Modern Computer Algebra §8.4); nothing rests on it beyond the two points above.
// On the 12 by 5 systems of a quartic curve over Q(x, exp(x)) it replaces 3 s of elimination over
// k, for a vector that is 56 characters long.
func mgkKroneckerKernel(rows [][]*polynomial.RationalFunc, ncols int, vars []string) ([]*polynomial.RationalFunc, mixedGeneralLogStatus, bool) {
	if len(vars) < 2 {
		return nil, mixedGeneralLogOverBudget, false
	}
	for _, base := range mgkKroneckerBases {
		// The weights 1, N, N^2, …: past mgkMaxPoints the image of a vector could not be
		// interpolated within the budget of the modular solver anyway.
		weight := make(map[string]int, len(vars))
		w, fits := 1, true
		for _, v := range vars {
			weight[v] = w
			if w > mgkMaxPoints {
				fits = false
			}
			w *= base
		}
		if !fits {
			break
		}
		m, ok := mgkKroneckerMatrix(rows, ncols, vars[0], weight)
		if !ok {
			continue
		}
		image, status := m.kernelVector()
		switch status {
		case mixedGeneralLogNone:
			return nil, mixedGeneralLogNone, true
		case mixedGeneralLogFound:
			if v, ok := mgkKroneckerDecode(image, vars, base); ok && mgkAnnihilates(rows, v) {
				return v, mixedGeneralLogFound, true
			}
		}
	}
	return nil, mixedGeneralLogOverBudget, false
}

// mgkKroneckerMatrix is σ(A), cleared to integer polynomials in v row by row. ok = false when σ
// kills a denominator.
func mgkKroneckerMatrix(rows [][]*polynomial.RationalFunc, ncols int, v string, weight map[string]int) (*mgkMatrix, bool) {
	m := &mgkMatrix{v: v, ncols: ncols}
	for _, row := range rows {
		nums := make([]mxPoly, ncols)
		dens := make([]mxPoly, ncols)
		for j := 0; j < ncols && j < len(row); j++ {
			if mxRFZero(row[j]) {
				continue
			}
			num, ok := mgkKroneckerPoly(row[j].Num, weight)
			if !ok {
				return nil, false
			}
			den, ok := mgkKroneckerPoly(row[j].Den, weight)
			if !ok || mxIsZero(den) {
				return nil, false
			}
			// A monic denominator, as mxFromRF returns it: mgkIntegerRowOf reads a denominator
			// of degree 0 as 1.
			lcInv := polynomial.NewRationalOne().Div(mxLC(den))
			nums[j], dens[j] = mxScale(num, lcInv), mxScale(den, lcInv)
		}
		ints, ok := mgkIntegerRowOf(nums, dens)
		if !ok {
			return nil, false
		}
		if ints != nil {
			m.rows = append(m.rows, ints)
		}
	}
	return m, true
}

// mgkKroneckerPoly is σ(p) as a dense polynomial in v_0 with rational coefficients.
func mgkKroneckerPoly(p *polynomial.PolyMV, weight map[string]int) (mxPoly, bool) {
	terms := map[int]*big.Rat{}
	if !mgkKroneckerTerms(p, weight, 0, terms) {
		return nil, false
	}
	top := -1
	for e, c := range terms {
		if c.Sign() != 0 && e > top {
			top = e
		}
	}
	out := make(mxPoly, top+1)
	for e, c := range terms {
		if c.Sign() != 0 {
			out[e] = polynomial.NewRationalConst(c)
		}
	}
	return mxDense(out), true
}

// mgkKroneckerTerms adds the terms of p, shifted by the exponent already collected.
func mgkKroneckerTerms(p *polynomial.PolyMV, weight map[string]int, shift int, terms map[int]*big.Rat) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Var == "" {
		if p.Const == nil {
			return true
		}
		if terms[shift] == nil {
			terms[shift] = new(big.Rat)
		}
		terms[shift].Add(terms[shift], p.Const)
		return true
	}
	w, ok := weight[p.Var]
	if !ok {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 || !mgkKroneckerTerms(t.Coeff, weight, shift+t.Exp*w, terms) {
			return false
		}
	}
	return true
}

// mgkKroneckerDecode reads a vector of polynomials in v_0 back as polynomials in every generator:
// the exponent d stands for Π v_i^(a_i) with d = Σ a_i·base^i, 0 ≤ a_i < base.
func mgkKroneckerDecode(image []*polynomial.RationalFunc, vars []string, base int) ([]*polynomial.RationalFunc, bool) {
	out := make([]*polynomial.RationalFunc, len(image))
	budget := mgkKroneckerMaxTerms
	for j, entry := range image {
		out[j] = polynomial.NewRationalZero()
		if mxRFZero(entry) {
			continue
		}
		poly, err := mxPolyFromRF(entry, vars[0])
		if err != nil {
			return nil, false
		}
		for d := 0; d <= mxDeg(poly); d++ {
			c := mxAt(poly, d)
			if mxRFZero(c) {
				continue
			}
			if _, isRat := mxRFRat(c); !isRat {
				return nil, false
			}
			if budget--; budget < 0 {
				return nil, false
			}
			term, rest := c, d
			for _, v := range vars {
				for a := rest % base; a > 0; a-- {
					term = term.Mul(mxVarRF(v))
				}
				rest /= base
			}
			if rest != 0 {
				return nil, false
			}
			out[j] = out[j].Add(term)
		}
	}
	return out, true
}

// mgkRationalProfile returns the rank profile of the matrix at a rational point where every
// entry is defined: the one of highest rank among mgkProfileTries points, since the entries can
// share a factor that vanishes at one of them. ok = false when no candidate point is usable.
func mgkRationalProfile(rows [][]*polynomial.RationalFunc, ncols int, vars []string) (mgkRankProfile, bool) {
	var best mgkRankProfile
	found := false
	for shift := 0; shift < mgkProfileTries; shift++ {
		a, ok := mgkEvaluateRational(rows, ncols, mxRationalPoint(vars, shift))
		if !ok {
			continue
		}
		if prof := mgkRationalPivots(a); !found || len(prof.rows) > len(best.rows) {
			best, found = prof, true
		}
	}
	return best, found
}

// mxRationalPoint assigns distinct small integers to the variables; shift selects another point.
func mxRationalPoint(vars []string, shift int) map[string]*big.Rat {
	cands := mxSpecializationCandidates
	assign := make(map[string]*big.Rat, len(vars))
	for i, v := range vars {
		assign[v] = big.NewRat(cands[(shift*len(vars)+i)%len(cands)], 1)
	}
	return assign
}

func mgkEvaluateRational(rows [][]*polynomial.RationalFunc, ncols int, assign map[string]*big.Rat) ([][]*big.Rat, bool) {
	a := make([][]*big.Rat, len(rows))
	for i, row := range rows {
		a[i] = make([]*big.Rat, ncols)
		for j := range a[i] {
			a[i][j] = new(big.Rat)
			if j >= len(row) || mxRFZero(row[j]) {
				continue
			}
			val, why := parametricEvalRationalFunc(row[j], assign)
			if val == nil || why != "" {
				return nil, false
			}
			a[i][j] = val
		}
	}
	return a, true
}

// mgkRationalPivots eliminates over Q and returns the original indices of the pivot rows, and the
// pivot columns.
func mgkRationalPivots(a [][]*big.Rat) mgkRankProfile {
	index := make([]int, len(a))
	for i := range index {
		index[i] = i
	}
	var prof mgkRankProfile
	rank := 0
	for col := 0; rank < len(a) && col < len(a[rank]); col++ {
		piv := -1
		for r := rank; r < len(a); r++ {
			if a[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			continue
		}
		a[rank], a[piv] = a[piv], a[rank]
		index[rank], index[piv] = index[piv], index[rank]
		for r := rank + 1; r < len(a); r++ {
			if a[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(a[r][col], a[rank][col])
			for j := col; j < len(a[r]); j++ {
				a[r][j].Sub(a[r][j], new(big.Rat).Mul(f, a[rank][j]))
			}
		}
		prof.rows = append(prof.rows, index[rank])
		prof.cols = append(prof.cols, col)
		rank++
	}
	sort.Ints(prof.rows)
	return prof
}

// mgkAnnihilates reports whether rows·v = 0 exactly.
func mgkAnnihilates(rows [][]*polynomial.RationalFunc, v []*polynomial.RationalFunc) bool {
	for _, row := range rows {
		sum := polynomial.NewRationalZero()
		for j, c := range row {
			if j < len(v) && !mxRFZero(c) && !mxRFZero(v[j]) {
				sum = sum.Add(c.Mul(v[j]))
			}
		}
		if !sum.Simplify().IsZero() {
			return false
		}
	}
	return true
}
