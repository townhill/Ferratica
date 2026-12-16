package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

var (
	lllHalf       = big.NewRat(1, 2)
	lllThreeQuads = big.NewRat(3, 4)
)

// lllBoundedMaxIterations caps the number of main-loop iterations (size-reduction passes /
// Lovász swaps) in BOUNDED LLL reductions (maxBits > 0). Measured across the full suite
// (factorization, radical, algebraic slices), no healthy van Hoeij recombination lattice ever
// exceeds 250 iterations; the ill-conditioned 7nt5 class (e.g. the dimension-22 lattice from
// x^(7/6)/(x^5-1)'s degree-30 norm polynomial) passes 4000+ and keeps swapping indefinitely with
// the bit guard never tripping. 2000 gives 8x headroom over every observed healthy run while
// tripping the pathological class within seconds. On breach the reduction returns a typed error
// and van Hoeij degrades to "no split" — an under-factorization that is correctness-preserving,
// never a hang. Unbounded callers (maxBits <= 0) are unaffected.
const lllBoundedMaxIterations = 2000

// LLLReduceIntBasis computes an LLL-reduced basis (delta=3/4) for an integer
// row-lattice basis.
//
// Reference: Modern Computer Algebra, Algorithm 16.10 (Basis reduction).
func LLLReduceIntBasis(basis [][]*big.Int) ([][]*big.Int, error) {
	return lllReduceIntBasisWithDelta(basis, lllThreeQuads, 0)
}

// LLLReduceIntBasisBounded is LLLReduceIntBasis with a guard (maxBits > 0) that aborts with an
// error if any Gram-Schmidt coefficient's numerator or denominator exceeds maxBits in bit-length.
// The exact-rational Gram-Schmidt can explode in bit-size on ill-conditioned lattices (e.g. the
// van Hoeij recombination lattice for a high-degree polynomial with >12 modular factors —
// Ferratica-7nt5); callers that can degrade gracefully (factorization → treat the remaining
// part as irreducible) use this so a pathological input declines cleanly instead of hanging in
// runaway big.Rat arithmetic. maxBits is generous, so it never trips on well-conditioned bases.
func LLLReduceIntBasisBounded(basis [][]*big.Int, maxBits int) ([][]*big.Int, error) {
	return lllReduceIntBasisWithDelta(basis, lllThreeQuads, maxBits)
}

type intLLLReducer interface {
	Name() string
	MaxBits() int
	ReduceIntBasis(basis [][]*big.Int) ([][]*big.Int, error)
}

type exactIntLLLReducer struct{}

func (exactIntLLLReducer) Name() string { return "exact" }
func (exactIntLLLReducer) MaxBits() int { return 0 }
func (exactIntLLLReducer) ReduceIntBasis(basis [][]*big.Int) ([][]*big.Int, error) {
	return LLLReduceIntBasis(basis)
}

type boundedExactIntLLLReducer struct {
	maxBits int
}

func (r boundedExactIntLLLReducer) Name() string { return "bounded_exact" }
func (r boundedExactIntLLLReducer) MaxBits() int { return r.maxBits }
func (r boundedExactIntLLLReducer) ReduceIntBasis(basis [][]*big.Int) ([][]*big.Int, error) {
	return LLLReduceIntBasisBounded(basis, r.maxBits)
}

type lllReductionMetrics struct {
	Reducer      string
	Rows         int
	Cols         int
	InputMaxBits int
	MaxBits      int
	Status       string
	GuardTripped bool
	Error        string
}

func reduceIntBasisWithMetrics(basis [][]*big.Int, reducer intLLLReducer) ([][]*big.Int, lllReductionMetrics) {
	if reducer == nil {
		reducer = exactIntLLLReducer{}
	}
	metrics := lllReductionMetrics{
		Reducer:      reducer.Name(),
		Rows:         len(basis),
		Cols:         lllBasisColumnCount(basis),
		InputMaxBits: lllBasisMaxBitLen(basis),
		MaxBits:      reducer.MaxBits(),
		Status:       "reduced",
	}
	reduced, err := reducer.ReduceIntBasis(basis)
	if err != nil {
		metrics.Status = "error"
		metrics.Error = err.Error()
		metrics.GuardTripped = strings.Contains(err.Error(), "gram-schmidt coefficient exceeded") ||
			strings.Contains(err.Error(), "iteration budget exceeded")
		return nil, metrics
	}
	return reduced, metrics
}

func lllBasisColumnCount(basis [][]*big.Int) int {
	if len(basis) == 0 || basis[0] == nil {
		return 0
	}
	return len(basis[0])
}

func lllBasisMaxBitLen(basis [][]*big.Int) int {
	maxBits := 0
	for _, row := range basis {
		for _, entry := range row {
			if entry == nil {
				continue
			}
			if bits := entry.BitLen(); bits > maxBits {
				maxBits = bits
			}
		}
	}
	return maxBits
}

// LLLReduceRatBasis computes an LLL-reduced basis (delta=3/4) for a rational
// row-lattice basis by lifting to Z^n with a common denominator, reducing, then
// scaling back.
func LLLReduceRatBasis(basis [][]*big.Rat) ([][]*big.Rat, error) {
	rows, cols, err := lllValidateRatBasis(basis)
	if err != nil {
		return nil, err
	}

	commonDen := big.NewInt(1)
	for i := 0; i < rows; i++ {
		for j := 0; j < cols; j++ {
			d := basis[i][j].Denom()
			commonDen = lllLCM(commonDen, d)
		}
	}
	if commonDen.Sign() == 0 {
		return nil, fmt.Errorf("lll: invalid common denominator 0")
	}

	intBasis := make([][]*big.Int, rows)
	for i := 0; i < rows; i++ {
		intBasis[i] = make([]*big.Int, cols)
		for j := 0; j < cols; j++ {
			num := new(big.Int).Set(basis[i][j].Num())
			den := new(big.Int).Set(basis[i][j].Denom())
			scale := new(big.Int).Quo(new(big.Int).Set(commonDen), den)
			intBasis[i][j] = new(big.Int).Mul(num, scale)
		}
	}

	reducedInt, err := lllReduceIntBasisWithDelta(intBasis, lllThreeQuads, 0)
	if err != nil {
		return nil, err
	}

	out := make([][]*big.Rat, len(reducedInt))
	for i := range reducedInt {
		out[i] = make([]*big.Rat, len(reducedInt[i]))
		for j := range reducedInt[i] {
			out[i][j] = new(big.Rat).SetFrac(new(big.Int).Set(reducedInt[i][j]), new(big.Int).Set(commonDen))
		}
	}
	return out, nil
}

func lllReduceIntBasisWithDelta(basis [][]*big.Int, delta *big.Rat, maxBits int) ([][]*big.Int, error) {
	rows, cols, err := lllValidateIntBasis(basis)
	if err != nil {
		return nil, err
	}
	if delta == nil || delta.Cmp(big.NewRat(1, 4)) <= 0 || delta.Cmp(big.NewRat(1, 1)) >= 0 {
		return nil, fmt.Errorf("lll: delta must satisfy 1/4 < delta < 1")
	}
	_ = cols

	B := lllCloneIntMatrix(basis)
	if rows == 1 {
		return B, nil
	}

	// Compute the Gram-Schmidt data ONCE; thereafter mu and normSq are maintained incrementally
	// under size reductions and swaps (Ferratica-7nt5 Phase B1; Cohen, A Course in
	// Computational Algebraic Number Theory, Algorithm 2.6.3). The textbook formulation
	// recomputes the full O(n^2 m) Gram-Schmidt after every single size reduction, which on an
	// ill-conditioned lattice (huge exact-rational coefficients) is the dominant, redundant cost.
	// Each size reduction leaves b*[k] and normSq invariant and changes only mu[k][i] (i<=j),
	// updatable in O(j); each swap updates mu/normSq in O(n) via the standard formulas. The
	// iteration order matches Algorithm 16.10 (Modern Computer Algebra) exactly, so the reduced
	// basis produced is identical to the previous full-recomputation implementation.
	_, mu, normSq, err := lllGramSchmidt(B)
	if err != nil {
		return nil, err
	}
	if lllGSExceedsBits(mu, normSq, maxBits) {
		return nil, lllGuardError(maxBits)
	}

	n := rows
	k := 1
	iterations := 0
	for k < n {
		// Iteration guard (bounded mode only): the bit-size guard caps the COST of each
		// iteration but not the NUMBER of iterations, and an ill-conditioned van Hoeij
		// lattice can keep swapping with slowly-growing exact rationals for hours without
		// ever exceeding the bit bound (Ferratica-7nt5 B0/B5 findings; hit by the
		// real input x^(7/6)/(x^5-1), whose degree-30 norm polynomial yields a dimension-22
		// recombination lattice that passes 4000+ iterations while every healthy
		// factorization in the suite stays under 2000). Together the two guards make the
		// total work genuinely bounded: iterations x bit-bounded arithmetic.
		iterations++
		if maxBits > 0 && iterations > lllBoundedMaxIterations {
			return nil, fmt.Errorf("lll: iteration budget exceeded (%d iterations, ill-conditioned lattice)", lllBoundedMaxIterations)
		}
		// Full size reduction of B[k] against B[k-1..0] (Algorithm 16.10 order), updating mu
		// incrementally. b*[k] and normSq are invariant under size reduction.
		for j := k - 1; j >= 0; j-- {
			if lllAbsRat(mu[k][j]).Cmp(lllHalf) == 1 {
				q := lllRoundNearestInt(mu[k][j])
				qRat := new(big.Rat).SetInt(q)
				B[k] = lllSubIntVecMul(B[k], B[j], q)
				// mu[k][j] -= q ; mu[k][i] -= q*mu[j][i] for i < j (mu[k][i], i>j, unchanged).
				mu[k][j] = new(big.Rat).Sub(mu[k][j], qRat)
				for i := 0; i < j; i++ {
					mu[k][i] = new(big.Rat).Sub(mu[k][i], new(big.Rat).Mul(qRat, mu[j][i]))
				}
				if lllGSExceedsBits(mu, normSq, maxBits) {
					return nil, lllGuardError(maxBits)
				}
			}
		}

		muSq := new(big.Rat).Mul(mu[k][k-1], mu[k][k-1])
		rightFactor := new(big.Rat).Sub(new(big.Rat).Set(delta), muSq)
		right := new(big.Rat).Mul(rightFactor, normSq[k-1])
		if normSq[k].Cmp(right) >= 0 {
			k++
			continue
		}

		// Lovász condition fails: swap B[k], B[k-1] and update mu/normSq incrementally.
		B[k], B[k-1] = B[k-1], B[k]
		lllSwapUpdateGS(mu, normSq, k, n)
		if lllGSExceedsBits(mu, normSq, maxBits) {
			return nil, lllGuardError(maxBits)
		}
		if k > 1 {
			k--
		} else {
			k = 1
		}
	}

	return B, nil
}

func lllGuardError(maxBits int) error {
	return fmt.Errorf("lll: gram-schmidt coefficient exceeded %d-bit bound (ill-conditioned lattice)", maxBits)
}

// lllSwapUpdateGS updates the Gram-Schmidt coefficients mu and squared norms normSq in place
// after the lattice vectors B[k] and B[k-1] have been swapped, in O(n) exact-rational operations
// (Cohen, Algorithm 2.6.3). It reproduces exactly what a full Gram-Schmidt recomputation on the
// swapped basis would yield.
func lllSwapUpdateGS(mu [][]*big.Rat, normSq []*big.Rat, k, n int) {
	// The projections onto b*[j] for j < k-1 simply follow the swapped rows.
	for j := 0; j < k-1; j++ {
		mu[k][j], mu[k-1][j] = mu[k-1][j], mu[k][j]
	}
	muOld := new(big.Rat).Set(mu[k][k-1])
	Bkm1 := new(big.Rat).Set(normSq[k-1])
	Bk := new(big.Rat).Set(normSq[k])
	// nu = |b*[k]|^2 + mu^2 |b*[k-1]|^2 is the new |b*[k-1]|^2 (always > 0).
	nu := new(big.Rat).Add(Bk, new(big.Rat).Mul(new(big.Rat).Mul(muOld, muOld), Bkm1))
	newMu := new(big.Rat).Quo(new(big.Rat).Mul(muOld, Bkm1), nu)
	mu[k][k-1] = newMu
	normSq[k] = new(big.Rat).Quo(new(big.Rat).Mul(Bkm1, Bk), nu)
	normSq[k-1] = nu
	// Rows below k mix their projections onto the swapped b*[k-1], b*[k].
	for i := k + 1; i < n; i++ {
		t := new(big.Rat).Set(mu[i][k])
		mu[i][k] = new(big.Rat).Sub(mu[i][k-1], new(big.Rat).Mul(muOld, t))
		mu[i][k-1] = new(big.Rat).Add(t, new(big.Rat).Mul(newMu, mu[i][k]))
	}
}

// lllGSExceedsBits reports whether any Gram-Schmidt coefficient (mu) or squared norm has a
// numerator or denominator exceeding maxBits in bit-length. maxBits <= 0 disables the check
// (unbounded, the default for general LLL callers). Used by LLLReduceIntBasisBounded to bail out of
// runaway exact-rational arithmetic on ill-conditioned lattices (Ferratica-7nt5).
func lllGSExceedsBits(mu [][]*big.Rat, normSq []*big.Rat, maxBits int) bool {
	if maxBits <= 0 {
		return false
	}
	over := func(r *big.Rat) bool {
		return r != nil && (r.Num().BitLen() > maxBits || r.Denom().BitLen() > maxBits)
	}
	for i := range mu {
		for j := range mu[i] {
			if over(mu[i][j]) {
				return true
			}
		}
	}
	for i := range normSq {
		if over(normSq[i]) {
			return true
		}
	}
	return false
}

func lllGramSchmidt(basis [][]*big.Int) ([][]*big.Rat, [][]*big.Rat, []*big.Rat, error) {
	n := len(basis)
	if n == 0 {
		return nil, nil, nil, nil
	}
	m := len(basis[0])

	bStar := make([][]*big.Rat, n)
	mu := make([][]*big.Rat, n)
	normSq := make([]*big.Rat, n)

	for i := 0; i < n; i++ {
		mu[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			mu[i][j] = new(big.Rat)
		}

		orig := lllIntVecToRat(basis[i])
		bStar[i] = lllCloneRatVec(orig)

		for j := 0; j < i; j++ {
			if normSq[j] == nil || normSq[j].Sign() == 0 {
				return nil, nil, nil, fmt.Errorf("lll: basis vectors are linearly dependent")
			}
			num := lllDotRat(orig, bStar[j])
			mu[i][j] = new(big.Rat).Quo(num, normSq[j])
			bStar[i] = lllSubRatVecMul(bStar[i], bStar[j], mu[i][j])
		}
		normSq[i] = lllDotRat(bStar[i], bStar[i])
		if normSq[i].Sign() == 0 {
			return nil, nil, nil, fmt.Errorf("lll: basis vectors are linearly dependent")
		}

		_ = m
	}

	return bStar, mu, normSq, nil
}

func lllValidateIntBasis(basis [][]*big.Int) (int, int, error) {
	if len(basis) == 0 {
		return 0, 0, fmt.Errorf("lll: empty basis")
	}
	cols := -1
	for i := range basis {
		if basis[i] == nil {
			return 0, 0, fmt.Errorf("lll: nil row at index %d", i)
		}
		if cols < 0 {
			cols = len(basis[i])
			if cols == 0 {
				return 0, 0, fmt.Errorf("lll: empty row at index %d", i)
			}
		} else if len(basis[i]) != cols {
			return 0, 0, fmt.Errorf("lll: non-rectangular basis")
		}
		zero := true
		for j := 0; j < cols; j++ {
			if basis[i][j] == nil {
				return 0, 0, fmt.Errorf("lll: nil entry at row %d col %d", i, j)
			}
			if basis[i][j].Sign() != 0 {
				zero = false
			}
		}
		if zero {
			return 0, 0, fmt.Errorf("lll: zero vector at row %d", i)
		}
	}
	return len(basis), cols, nil
}

func lllValidateRatBasis(basis [][]*big.Rat) (int, int, error) {
	if len(basis) == 0 {
		return 0, 0, fmt.Errorf("lll: empty basis")
	}
	cols := -1
	for i := range basis {
		if basis[i] == nil {
			return 0, 0, fmt.Errorf("lll: nil row at index %d", i)
		}
		if cols < 0 {
			cols = len(basis[i])
			if cols == 0 {
				return 0, 0, fmt.Errorf("lll: empty row at index %d", i)
			}
		} else if len(basis[i]) != cols {
			return 0, 0, fmt.Errorf("lll: non-rectangular basis")
		}
		zero := true
		for j := 0; j < cols; j++ {
			if basis[i][j] == nil {
				return 0, 0, fmt.Errorf("lll: nil entry at row %d col %d", i, j)
			}
			if basis[i][j].Sign() != 0 {
				zero = false
			}
		}
		if zero {
			return 0, 0, fmt.Errorf("lll: zero vector at row %d", i)
		}
	}
	return len(basis), cols, nil
}

func lllCloneIntMatrix(m [][]*big.Int) [][]*big.Int {
	out := make([][]*big.Int, len(m))
	for i := range m {
		out[i] = make([]*big.Int, len(m[i]))
		for j := range m[i] {
			out[i][j] = new(big.Int).Set(m[i][j])
		}
	}
	return out
}

func lllIntVecToRat(v []*big.Int) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i := range v {
		out[i] = new(big.Rat).SetInt(v[i])
	}
	return out
}

func lllCloneRatVec(v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i := range v {
		out[i] = new(big.Rat).Set(v[i])
	}
	return out
}

func lllDotRat(a, b []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for i := 0; i < len(a); i++ {
		sum.Add(sum, new(big.Rat).Mul(a[i], b[i]))
	}
	return sum
}

func lllSubRatVecMul(a, b []*big.Rat, scale *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i := 0; i < len(a); i++ {
		out[i] = new(big.Rat).Sub(new(big.Rat).Set(a[i]), new(big.Rat).Mul(scale, b[i]))
	}
	return out
}

func lllSubIntVecMul(a, b []*big.Int, scale *big.Int) []*big.Int {
	out := make([]*big.Int, len(a))
	for i := 0; i < len(a); i++ {
		out[i] = new(big.Int).Sub(new(big.Int).Set(a[i]), new(big.Int).Mul(scale, b[i]))
	}
	return out
}

func lllAbsRat(r *big.Rat) *big.Rat {
	return new(big.Rat).Abs(r)
}

func lllRoundNearestInt(r *big.Rat) *big.Int {
	n := new(big.Int).Set(r.Num())
	d := new(big.Int).Set(r.Denom())
	q := new(big.Int)
	rem := new(big.Int)
	q.QuoRem(n, d, rem)

	doubleRemAbs := new(big.Int).Lsh(new(big.Int).Abs(rem), 1)
	cmp := doubleRemAbs.Cmp(d)
	if cmp < 0 {
		return q
	}
	if n.Sign() >= 0 {
		return q.Add(q, big.NewInt(1))
	}
	return q.Sub(q, big.NewInt(1))
}

func lllLCM(a, b *big.Int) *big.Int {
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(0)
	}
	absA := new(big.Int).Abs(new(big.Int).Set(a))
	absB := new(big.Int).Abs(new(big.Int).Set(b))
	g := new(big.Int).GCD(nil, nil, absA, absB)
	return new(big.Int).Mul(new(big.Int).Quo(absA, g), absB)
}
