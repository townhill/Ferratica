package polynomial

import (
	"math/big"
)

// Phase B′ wiring (step 1): turn a SplitField tower K = ℚ(a_1,…,a_n) into a SIMPLE absolute
// extension ℚ(γ) = ℚ[t]/(minPoly), so per-orbit fields can be merged by Compositum. A primitive
// element γ = Σ c_i a_i is chosen; its powers γ^0,…,γ^{D-1} (as coordinate vectors in the tower
// monomial basis) form an invertible D×D matrix exactly when γ generates K, which yields both the
// minimal polynomial (from γ^D) and the change-of-basis used to re-express any tower element
// (e.g. a residue root) as a polynomial in γ.

// TowerPrimitive holds the simple-extension presentation of a SplitField.
type TowerPrimitive struct {
	MinPoly      *PolyOverField // minimal polynomial of γ over ℚ, in var "t" (degree = sf.Dim)
	Gamma        []*big.Rat     // γ as a coordinate vector in the tower monomial basis
	coordToPower [][]*big.Rat   // D×D: maps a tower coordinate vector to its (1,γ,…,γ^{D-1}) coeffs
}

// ExpressInGamma writes a tower element v (coordinate vector in the monomial basis) as the
// coefficient list of a polynomial in γ, degree < Dim.
func (tp *TowerPrimitive) ExpressInGamma(v []*big.Rat) []*big.Rat {
	return ratMatVec(tp.coordToPower, v)
}

// TowerAbsolutePrimitive builds a simple-extension presentation ℚ(γ) of the tower sf, trying
// successively richer primitive-element coefficient choices until γ generates the whole field
// (its power matrix is invertible). Returns ok=false if no choice within the small search works
// (should not happen for a genuine splitting field) or sf is ℚ itself.
func TowerAbsolutePrimitive(sf *SplitField) (*TowerPrimitive, bool) {
	if sf == nil || sf.Dim < 1 {
		return nil, false
	}
	D := sf.Dim
	if D == 1 {
		// K = ℚ: γ = 0, minimal polynomial t.
		return &TowerPrimitive{
			MinPoly:      NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 1),
			Gamma:        []*big.Rat{new(big.Rat)},
			coordToPower: [][]*big.Rat{{big.NewRat(1, 1)}},
		}, true
	}
	// Index of each generator a_i (the basis monomial with exponent 1 in variable i).
	genIdx := make([]int, len(sf.Vars))
	for i := range sf.Vars {
		genIdx[i] = -1
		for m, mono := range sf.Monos {
			isGen := mono[i] == 1
			for k := range mono {
				if k != i && mono[k] != 0 {
					isGen = false
					break
				}
			}
			if isGen {
				genIdx[i] = m
				break
			}
		}
	}

	// Candidate coefficient patterns for γ = Σ c_i a_i. Try them all and keep the primitive
	// element whose minimal polynomial has the smallest coefficients — a cheap (non-LLL) hedge
	// against coefficient swell, which dominates the later Compositum merges.
	var best *TowerPrimitive
	var bestSize int
	patterns := primitiveElementCoeffPatterns(len(sf.Vars))
	for _, coeffs := range patterns {
		gamma := make([]*big.Rat, D)
		for i := range gamma {
			gamma[i] = new(big.Rat)
		}
		ok := true
		for i, ci := range coeffs {
			if genIdx[i] < 0 {
				ok = false
				break
			}
			gamma[genIdx[i]].Add(gamma[genIdx[i]], big.NewRat(int64(ci), 1))
		}
		if !ok {
			continue
		}
		// Powers γ^0..γ^D as coordinate vectors.
		powers := make([][]*big.Rat, D+1)
		powers[0] = unitCoord(D, sf, 0) // the element 1
		cur := powers[0]
		for k := 1; k <= D; k++ {
			prod, mok := sf.Mul(cur, gamma)
			if !mok {
				ok = false
				break
			}
			powers[k] = prod
			cur = prod
		}
		if !ok {
			continue
		}
		// A has columns γ^0..γ^{D-1}; solve A·c = γ^D for the minimal polynomial.
		A := make([][]*big.Rat, D)
		for r := 0; r < D; r++ {
			A[r] = make([]*big.Rat, D)
			for c := 0; c < D; c++ {
				A[r][c] = powers[c][r]
			}
		}
		Ainv, inv := ratMatInverse(A)
		if !inv {
			continue // γ not primitive for this pattern: try the next
		}
		coeffsMin := ratMatVec(Ainv, powers[D]) // γ^D = Σ coeffsMin[j] γ^j
		// minPoly = t^D − Σ coeffsMin[j] t^j.
		mp := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), D)
		for j := 0; j < D; j++ {
			if coeffsMin[j].Sign() == 0 {
				continue
			}
			neg := new(big.Rat).Neg(coeffsMin[j])
			if j == 0 {
				mp = mp.Add(NewPolyOverFieldConst(NewRationalConst(neg)))
			} else {
				mp = mp.Add(NewPolyOverFieldMonomial("t", NewRationalConst(neg), j))
			}
		}
		size := minPolyCoeffSize(coeffsMin)
		if best == nil || size < bestSize {
			best = &TowerPrimitive{MinPoly: mp, Gamma: gamma, coordToPower: Ainv}
			bestSize = size
		}
	}
	if best != nil {
		return best, true
	}
	return nil, false
}

// minPolyCoeffSize is a cheap proxy for coefficient swell: the total bit length of the numerators
// and denominators of the minimal-polynomial coefficients.
func minPolyCoeffSize(coeffs []*big.Rat) int {
	total := 0
	for _, c := range coeffs {
		if c == nil {
			continue
		}
		total += c.Num().BitLen() + c.Denom().BitLen()
	}
	return total
}

// unitCoord returns the coordinate vector of the basis monomial at index `idx` (idx 0 is the
// constant 1, since enumerateTowerMonomials lists the all-zero exponent first).
func unitCoord(D int, sf *SplitField, idx int) []*big.Rat {
	v := make([]*big.Rat, D)
	for i := range v {
		v[i] = new(big.Rat)
	}
	v[idx] = big.NewRat(1, 1)
	return v
}

// primitiveElementCoeffPatterns yields coefficient vectors (length n) to try for γ = Σ c_i a_i,
// starting with all-ones, then 1,2,3,… and small perturbations — enough to find a primitive
// element for separable towers (primitive element theorem guarantees one exists).
func primitiveElementCoeffPatterns(n int) [][]int {
	var out [][]int
	ones := make([]int, n)
	for i := range ones {
		ones[i] = 1
	}
	out = append(out, ones)
	for _, base := range []int{1, 2, 3, 5} {
		p := make([]int, n)
		for i := range p {
			p[i] = base*i + 1
		}
		out = append(out, p)
	}
	for _, mul := range []int{2, 3, 7} {
		p := make([]int, n)
		for i := range p {
			p[i] = pow_int(mul, i)
		}
		out = append(out, p)
	}
	return out
}

func pow_int(b, e int) int {
	r := 1
	for i := 0; i < e; i++ {
		r *= b
	}
	return r
}

// ---- exact rational linear algebra ----

// ratMatInverse returns the inverse of a square rational matrix via Gauss–Jordan elimination;
// inv=false if A is singular.
func ratMatInverse(A [][]*big.Rat) ([][]*big.Rat, bool) {
	n := len(A)
	// augmented [A | I]
	M := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*big.Rat, 2*n)
		for j := 0; j < n; j++ {
			M[i][j] = new(big.Rat).Set(A[i][j])
		}
		for j := n; j < 2*n; j++ {
			M[i][j] = new(big.Rat)
		}
		M[i][n+i] = big.NewRat(1, 1)
	}
	for col := 0; col < n; col++ {
		piv := -1
		for r := col; r < n; r++ {
			if M[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			return nil, false
		}
		M[col], M[piv] = M[piv], M[col]
		inv := new(big.Rat).Inv(M[col][col])
		for j := 0; j < 2*n; j++ {
			M[col][j].Mul(M[col][j], inv)
		}
		for r := 0; r < n; r++ {
			if r == col || M[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(M[r][col])
			for j := 0; j < 2*n; j++ {
				M[r][j].Sub(M[r][j], new(big.Rat).Mul(f, M[col][j]))
			}
		}
	}
	out := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			out[i][j] = M[i][n+j]
		}
	}
	return out, true
}

// ratSolveFractionFree solves A·w = rhs for a square rational matrix by Bareiss elimination on the
// integer system obtained by clearing the denominators row by row, and reports ok = false when A
// is singular. The solution of a nonsingular system is unique, so w is exactly what A⁻¹·rhs gives.
//
// It exists for the field inversions of SplitField.quotient: Gauss-Jordan over big.Rat normalizes
// every entry with a gcd on each operation and, for the inverse, carries n right-hand sides. On
// the 8x8 systems of a degree-8 tower with 1,800-bit entries that was about 190 ms per inversion;
// fraction-free elimination does n^3/3 integer multiplications and exact divisions, and one
// right-hand side. Sylvester's identity makes every division exact (a pivot swap only changes the
// sign of the minors), and the back-substitution is over rationals.
func ratSolveFractionFree(A [][]*big.Rat, rhs []*big.Rat) ([]*big.Rat, bool) {
	n := len(A)
	if n == 0 || len(rhs) != n {
		return nil, false
	}
	// Row i scaled by the lcm of its denominators: an integer row with the same solutions.
	M := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, false
		}
		lcm := big.NewInt(1)
		row := make([]*big.Rat, 0, n+1)
		row = append(row, A[i]...)
		row = append(row, rhs[i])
		for _, v := range row {
			d := v.Denom()
			g := new(big.Int).GCD(nil, nil, lcm, d)
			lcm.Mul(lcm, new(big.Int).Quo(d, g))
		}
		M[i] = make([]*big.Int, n+1)
		for j, v := range row {
			// v * lcm is an integer: Num * (lcm / Denom).
			M[i][j] = new(big.Int).Mul(v.Num(), new(big.Int).Quo(lcm, v.Denom()))
		}
	}
	prev := big.NewInt(1)
	tmp := new(big.Int)
	for k := 0; k < n-1; k++ {
		piv := -1
		for r := k; r < n; r++ {
			if M[r][k].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			return nil, false
		}
		M[k], M[piv] = M[piv], M[k]
		for i := k + 1; i < n; i++ {
			for j := k + 1; j <= n; j++ {
				e := new(big.Int).Mul(M[k][k], M[i][j])
				e.Sub(e, tmp.Mul(M[i][k], M[k][j]))
				M[i][j] = e.Quo(e, prev)
			}
			M[i][k] = new(big.Int)
		}
		prev = M[k][k]
	}
	if M[n-1][n-1].Sign() == 0 {
		return nil, false
	}
	w := make([]*big.Rat, n)
	for i := n - 1; i >= 0; i-- {
		acc := new(big.Rat).SetInt(M[i][n])
		for j := i + 1; j < n; j++ {
			acc.Sub(acc, new(big.Rat).Mul(new(big.Rat).SetInt(M[i][j]), w[j]))
		}
		w[i] = acc.Quo(acc, new(big.Rat).SetInt(M[i][i]))
	}
	return w, true
}

// ratMatVec returns M·v for a rational matrix and vector.
func ratMatVec(M [][]*big.Rat, v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(M))
	for i := range M {
		s := new(big.Rat)
		for j := range v {
			s.Add(s, new(big.Rat).Mul(M[i][j], v[j]))
		}
		out[i] = s
	}
	return out
}
