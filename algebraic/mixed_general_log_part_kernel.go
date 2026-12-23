package algebraic

import (
	"math/big"
	"sort"

	"ferratica/polynomial"
)

// One kernel vector of a matrix over k = Q(generators), for the Riemann-Roch search of
// mixed_general_log_part_conditions.go (Ferratica-6nbz4).
//
// WHY NOT ELIMINATION. The matrix has a small kernel vector (the coefficients of the generator u)
// and large entries: 36 rows by 18 columns of degree up to 137 in x for
// 2·log((y−x)/(y+x)) − 3·log(y−1) on y^4 − 2x·y^2 + x^2 − x − log(x). Gauss-Jordan elimination
// over Q(x) on it did not finish in minutes; a fraction-free elimination would carry minors of
// degree 17·137.
//
// METHOD for k = Q(x). The matrix is first cleared to Z[x], row by row.
//
//  1. Rank profile. The matrix is reduced modulo a prime p and evaluated at a point of F_p;
//     elimination there gives pivot rows and the first free column j0, so that columns 0..j0−1
//     are pivot columns. A minor that is nonzero modulo p at a point is a nonzero polynomial, so
//     a profile with NO free column proves that the kernel over Q(x) is 0.
//  2. Candidate. The kernel vector with v[j0] = 1 and support in columns 0..j0 solves the square
//     system A[I, 0..j0−1]·w = −A[I, j0] on the pivot rows I. Its image modulo p comes from
//     solving at points of F_p and Cauchy interpolation (Modern Computer Algebra §5.8,
//     Corollary 5.18); it is put over the monic least common denominator, which makes the image
//     of a polynomial vector that depends on the profile alone. The images are combined by the
//     Chinese remainder algorithm (MCA §5.4) and rational number reconstruction (MCA §5.10).
//  3. CERTIFICATE. The reconstructed vector is multiplied into EVERY row of the integer matrix,
//     exactly. Only a vector that passes is returned.
//
// The primes and the points choose the pivots and produce the candidate. Nothing is accepted on
// their evidence: step 3 is exact, and the caller differentiates the resulting log term exactly
// once more. An unlucky prime or point, a profile below the generic rank, or a candidate that
// fails step 3 ends in more primes or in a decline, never in a vector. The one conclusion drawn
// from a specialization is the one in step 1, which is a theorem.
//
// MCA is in the repo as pdf/done/Modern Computer Algebra.md, a transcription without page
// images; the statements used are only those that step 3 re-proves for each output.
//
// With several generators of k (for instance Q(x, exp(x)) below a logarithm) the matrix is first
// taken to one generator by a Kronecker substitution and solved as above; the vector read back
// is checked against every row over k (mgkKroneckerKernel). When that does not decide, the
// profile is taken at a rational point, where full column rank again proves the kernel 0, the
// pivot rows go to Gauss-Jordan elimination over k, and the vector is checked against every row;
// a failed check falls back to elimination on the whole matrix.
//
// CLAUDE.md §7 CAPS, search budgets whose exhaustion is a decline:
//   - mgkMaxPrimes bounds the coefficients of the vector (about 31·mgkMaxPrimes/2 bits each for
//     numerator and denominator). The correct version continues until the reconstruction
//     stabilizes, which a Hadamard bound on the minors guarantees.
//   - mgkMaxPoints bounds the degree in x of the vector (numerator plus denominator below it).
//     The correct version goes to the Cramer bound 2·j0·(maximal entry degree) + 1.
//   - mgkProfileTries profiles are compared and the one of highest rank kept. The correct
//     version retries with new points whenever the exact check fails.
//   - mgkKroneckerBases and mgkKroneckerMaxTerms bound the substitution for several
//     generators: a kernel vector with an entry of degree 32 or more in a generator is not found
//     that way and is left to elimination over k on the pivot rows, which is exact and slow.

const (
	// mgkFirstPrime: primes are taken downwards from 2^31 − 1, so that the product of two
	// residues fits an int64.
	mgkFirstPrime   = int64(1)<<31 - 1
	mgkMaxPrimes    = 48
	mgkMaxPoints    = 2048
	mgkStartPoints  = 8
	mgkCheckPoints  = 4
	mgkProfileTries = 3
)

// mixedGeneralLogKernelVector returns one nonzero v with rows·v = 0 over k. The status is
// mixedGeneralLogNone when the kernel is proved to be 0 and mixedGeneralLogOverBudget when the
// search gave up.
func mixedGeneralLogKernelVector(rows [][]*polynomial.RationalFunc, ncols int) ([]*polynomial.RationalFunc, mixedGeneralLogStatus) {
	if ncols < 1 {
		return nil, mixedGeneralLogNone
	}
	vars := mgkVariables(rows)
	switch len(vars) {
	case 0:
		return mgkFirstSolution(mxNullspace(rows, ncols))
	case 1:
		if m, ok := mgkIntegerMatrix(rows, ncols, vars[0]); ok {
			return m.kernelVector()
		}
		return mgkFirstSolution(mxNullspace(rows, ncols))
	}
	return mgkSpecializedKernel(rows, ncols, vars)
}

func mgkFirstSolution(sols [][]*polynomial.RationalFunc) ([]*polynomial.RationalFunc, mixedGeneralLogStatus) {
	if len(sols) == 0 {
		return nil, mixedGeneralLogNone
	}
	return sols[0], mixedGeneralLogFound
}

func mgkVariables(rows [][]*polynomial.RationalFunc) []string {
	seen := map[string]bool{}
	for _, row := range rows {
		for _, c := range row {
			if mxRFZero(c) {
				continue
			}
			for v := range polyMVVars(c.Num) {
				seen[v] = true
			}
			for v := range polyMVVars(c.Den) {
				seen[v] = true
			}
		}
	}
	vars := make([]string, 0, len(seen))
	for v := range seen {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	return vars
}

// mgkMatrix is a matrix over Z[x]: rows[i][j] holds the coefficients of x^0, x^1, …, and nil
// is 0. No row is zero.
type mgkMatrix struct {
	v     string
	ncols int
	rows  [][][]*big.Int
}

func mgkIntegerMatrix(rows [][]*polynomial.RationalFunc, ncols int, v string) (*mgkMatrix, bool) {
	m := &mgkMatrix{v: v, ncols: ncols}
	for _, row := range rows {
		ints, ok := mgkIntegerRow(row, ncols, v)
		if !ok {
			return nil, false
		}
		if ints != nil {
			m.rows = append(m.rows, ints)
		}
	}
	return m, true
}

// mgkIntegerRow multiplies a row over Q(x) by the element of Q(x) that makes its entries
// integer polynomials without a common integer factor. A zero row comes back nil.
func mgkIntegerRow(row []*polynomial.RationalFunc, ncols int, v string) ([][]*big.Int, bool) {
	nums := make([]mxPoly, ncols)
	dens := make([]mxPoly, ncols)
	for j := 0; j < ncols && j < len(row); j++ {
		if mxRFZero(row[j]) {
			continue
		}
		num, den, err := mxFromRF(row[j], v)
		if err != nil {
			return nil, false
		}
		nums[j], dens[j] = num, den
	}
	return mgkIntegerRowOf(nums, dens)
}

// mgkIntegerRowOf clears the row with entries nums[j]/dens[j], polynomials in one variable over
// Q with dens[j] monic, to primitive integer polynomials. A nil row is a zero row.
func mgkIntegerRowOf(nums, dens []mxPoly) ([][]*big.Int, bool) {
	ncols := len(nums)
	lcm := mxOne()
	nonzero := false
	for j, num := range nums {
		if mxIsZero(num) {
			continue
		}
		if mxDeg(dens[j]) > 0 {
			lcm = mxLCM(lcm, dens[j])
		}
		nonzero = true
	}
	if !nonzero {
		return nil, true
	}
	rats := make([][]*big.Rat, ncols)
	scale := big.NewInt(1)
	for j, num := range nums {
		if mxIsZero(num) {
			continue
		}
		if mxDeg(lcm) > 0 {
			cofactor, ok := mxExactDiv(lcm, dens[j])
			if !ok {
				return nil, false
			}
			num = mxMul(num, cofactor)
		}
		rats[j] = make([]*big.Rat, mxDeg(num)+1)
		for i := range rats[j] {
			c, ok := mxRFRat(mxAt(num, i))
			if !ok {
				return nil, false
			}
			rats[j][i] = c
			scale = mgkLCM(scale, c.Denom())
		}
	}
	return mgkPrimitiveIntegers(rats, scale), true
}

func mgkLCM(a, b *big.Int) *big.Int {
	g := new(big.Int).GCD(nil, nil, a, b)
	out := new(big.Int).Mul(a, b)
	return out.Abs(out.Div(out, g))
}

// mgkPrimitiveIntegers returns scale·rats divided by its integer content.
func mgkPrimitiveIntegers(rats [][]*big.Rat, scale *big.Int) [][]*big.Int {
	out := make([][]*big.Int, len(rats))
	content := new(big.Int)
	for j, poly := range rats {
		if poly == nil {
			continue
		}
		out[j] = make([]*big.Int, len(poly))
		for i, c := range poly {
			n := new(big.Int).Mul(c.Num(), scale)
			out[j][i] = n.Div(n, c.Denom())
			content.GCD(nil, nil, content, new(big.Int).Abs(out[j][i]))
		}
	}
	if content.Cmp(big.NewInt(1)) > 0 {
		for _, poly := range out {
			for _, c := range poly {
				c.Div(c, content)
			}
		}
	}
	return out
}

// mgkProfile is a rank profile at one point of F_p: the pivot rows of the pivot columns
// 0..free−1, in order, and the total rank. free = −1 when every column is a pivot column.
type mgkProfile struct {
	rows []int
	free int
	rank int
}

// kernelVector is steps 1-3 of the file comment.
func (m *mgkMatrix) kernelVector() ([]*polynomial.RationalFunc, mixedGeneralLogStatus) {
	primes := mgkPrimes(mgkMaxPrimes + mgkProfileTries)
	var best *mgkProfile
	for i := 0; i < mgkProfileTries; i++ {
		prof := m.profile(primes[i], int64(3+2*i))
		if prof.free < 0 {
			// Full column rank at a point modulo a prime: the kernel over Q(x) is 0.
			return nil, mixedGeneralLogNone
		}
		if best == nil || prof.rank > best.rank {
			best = &prof
		}
	}
	if best.free == 0 {
		// Column 0 vanishes on the pivot rows chosen; whether it vanishes identically is for
		// the exact check to say.
		return m.certified([][]*big.Int{{big.NewInt(1)}})
	}
	sys := &mgkSystem{m: m, rows: best.rows[:best.free], k: best.free}
	lift := &mgkLift{}
	points := mgkStartPoints
	// previous is the reconstruction from one prime fewer; rejected failed the exact check.
	var previous, rejected [][]*big.Rat
	for _, p := range primes[mgkProfileTries:] {
		image, used, ok := sys.image(p, points)
		if !ok {
			continue
		}
		points = used
		if !lift.add(image, p) {
			continue
		}
		candidate, ok := lift.rationals()
		if !ok {
			previous = nil
			continue
		}
		stable := previous != nil && mgkSameRationals(previous, candidate)
		previous = candidate
		if !stable || rejected != nil && mgkSameRationals(rejected, candidate) {
			continue
		}
		if v, status := m.certified(mgkClearDenominators(candidate)); status == mixedGeneralLogFound {
			return v, status
		}
		rejected = candidate
	}
	return nil, mixedGeneralLogOverBudget
}

// mgkPrimes returns the count largest primes up to mgkFirstPrime. ProbablyPrime is exact below
// 2^64 (math/big documents the Baillie-PSW test as such).
func mgkPrimes(count int) []int64 {
	primes := make([]int64, 0, count)
	for q := mgkFirstPrime; len(primes) < count && q > 2; q -= 2 {
		if big.NewInt(q).ProbablyPrime(0) {
			primes = append(primes, q)
		}
	}
	return primes
}

// reduce returns the entries of the listed rows in columns 0..ncols−1 modulo p.
func (m *mgkMatrix) reduce(p int64, rows []int, ncols int) [][][]int64 {
	bp := big.NewInt(p)
	tmp := new(big.Int)
	out := make([][][]int64, len(rows))
	for a, i := range rows {
		out[a] = make([][]int64, ncols)
		for j := 0; j < ncols; j++ {
			poly := m.rows[i][j]
			if poly == nil {
				continue
			}
			red := make([]int64, len(poly))
			for d, c := range poly {
				red[d] = tmp.Mod(c, bp).Int64()
			}
			out[a][j] = red
		}
	}
	return out
}

func mgkEval(poly []int64, x, p int64) int64 {
	acc := int64(0)
	for d := len(poly) - 1; d >= 0; d-- {
		acc = (acc*x + poly[d]) % p
	}
	return acc
}

// profile eliminates the matrix modulo p at x = x0.
func (m *mgkMatrix) profile(p, x0 int64) mgkProfile {
	all := make([]int, len(m.rows))
	for i := range all {
		all[i] = i
	}
	red := m.reduce(p, all, m.ncols)
	a := make([][]int64, len(red))
	for i, row := range red {
		a[i] = make([]int64, m.ncols)
		for j, poly := range row {
			a[i][j] = mgkEval(poly, x0, p)
		}
	}
	prof := mgkProfile{free: -1}
	for col := 0; col < m.ncols; col++ {
		piv := -1
		for r := prof.rank; r < len(a); r++ {
			if a[r][col] != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			if prof.free < 0 {
				prof.free = col
			}
			continue
		}
		a[prof.rank], a[piv] = a[piv], a[prof.rank]
		all[prof.rank], all[piv] = all[piv], all[prof.rank]
		mgkEliminate(a, prof.rank, col, prof.rank+1, p)
		if prof.free < 0 {
			prof.rows = append(prof.rows, all[prof.rank])
		}
		prof.rank++
	}
	return prof
}

// mgkEliminate clears column col in the rows from `from` on, other than the pivot row, with the
// pivot a[pivot][col] ≠ 0.
func mgkEliminate(a [][]int64, pivot, col, from int, p int64) {
	inv, _ := modpInv(a[pivot][col], p)
	for r := from; r < len(a); r++ {
		if r == pivot || a[r][col] == 0 {
			continue
		}
		f := a[r][col] * inv % p
		for j := col; j < len(a[r]); j++ {
			a[r][j] = ((a[r][j]-f*a[pivot][j])%p + p) % p
		}
	}
}

// mgkSystem is the square system A[rows, 0..k−1]·w = −A[rows, k] of step 2.
type mgkSystem struct {
	m    *mgkMatrix
	rows []int
	k    int
}

// solveAt returns w at x = x0 modulo p, or false when the matrix is singular there.
func (s *mgkSystem) solveAt(red [][][]int64, x0, p int64) ([]int64, bool) {
	a := make([][]int64, s.k)
	for i := range a {
		a[i] = make([]int64, s.k+1)
		for j := 0; j <= s.k; j++ {
			a[i][j] = mgkEval(red[i][j], x0, p)
		}
		a[i][s.k] = (p - a[i][s.k]) % p
	}
	for col := 0; col < s.k; col++ {
		piv := -1
		for r := col; r < s.k; r++ {
			if a[r][col] != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			return nil, false
		}
		a[col], a[piv] = a[piv], a[col]
		mgkEliminate(a, col, col, 0, p)
	}
	w := make([]int64, s.k)
	for i := range w {
		inv, _ := modpInv(a[i][i], p)
		w[i] = a[i][s.k] * inv % p
	}
	return w, true
}

// image returns the reduction modulo p of the polynomial kernel vector (V_0, …, V_k), V_k the
// monic least common denominator of w, from at least `points` interpolation points, and the
// number of points it needed. ok = false when the prime is of no use.
func (s *mgkSystem) image(p int64, points int) ([][]int64, int, bool) {
	red := s.m.reduce(p, s.rows, s.k+1)
	var xs []int64
	var values [][]int64 // values[i] = w at xs[i]
	next, singular := int64(1), 0
	for ; points <= mgkMaxPoints; points *= 2 {
		for len(xs) < points+mgkCheckPoints {
			w, ok := s.solveAt(red, next, p)
			if ok {
				xs, values = append(xs, next), append(values, w)
			} else if singular++; singular > 16+points {
				// The determinant vanishes at too many points: it is 0 modulo p.
				return nil, 0, false
			}
			next++
		}
		if image, ok := s.interpolate(xs, values, points, p); ok {
			return image, points, true
		}
	}
	return nil, 0, false
}

// interpolate reconstructs every coordinate of w from the first `points` values and accepts it
// when it also predicts the remaining ones.
func (s *mgkSystem) interpolate(xs []int64, values [][]int64, points int, p int64) ([][]int64, bool) {
	nums := make([][]int64, s.k)
	dens := make([][]int64, s.k)
	common := []int64{1}
	ys := make([]int64, points)
	for j := 0; j < s.k; j++ {
		for i := range ys {
			ys[i] = values[i][j]
		}
		num, den, ok := mgkCauchy(xs[:points], ys, p)
		if !ok {
			return nil, false
		}
		for i := points; i < len(xs); i++ {
			if mgkEval(num, xs[i], p) != values[i][j]*mgkEval(den, xs[i], p)%p {
				return nil, false
			}
		}
		nums[j], dens[j] = num, den
		quo, _, ok := modpDivMod(common, mgkGCD(common, den, p), p)
		if !ok {
			return nil, false
		}
		common = modpMul(quo, den, p)
	}
	image := make([][]int64, s.k+1)
	for j := range nums {
		cofactor, _, ok := modpDivMod(common, dens[j], p)
		if !ok {
			return nil, false
		}
		image[j] = modpMul(nums[j], cofactor, p)
	}
	image[s.k] = common
	return image, true
}

// mgkCauchy returns the canonical rational interpolant num/den, den monic, with deg num < k and
// deg den ≤ n − k for k = ⌈n/2⌉, from the row of the extended Euclidean algorithm for
// m = Π(x − xs[i]) and the interpolating polynomial g (MCA Corollary 5.18). ok = false when
// there is none.
func mgkCauchy(xs, ys []int64, p int64) (num, den []int64, ok bool) {
	var g []int64
	m := []int64{1}
	for i, x := range xs {
		inv, ok := modpInv(mgkEval(m, x, p), p)
		if !ok {
			return nil, nil, false
		}
		c := ((ys[i]-mgkEval(g, x, p))%p + p) % p * inv % p
		g = modpAdd(g, modpMul(m, []int64{c}, p), p)
		m = modpMul(m, []int64{(p - x%p) % p, 1}, p)
	}
	k := (len(xs) + 1) / 2
	r0, r1 := m, g
	var t0 []int64
	t1 := []int64{1}
	for len(r1) > k {
		quo, rem, ok := modpDivMod(r0, r1, p)
		if !ok {
			return nil, nil, false
		}
		r0, r1 = r1, rem
		t0, t1 = t1, modpSub(t0, modpMul(quo, t1, p), p)
	}
	if len(t1) == 0 || len(mgkGCD(r1, t1, p)) != 1 {
		return nil, nil, false
	}
	inv, _ := modpInv(t1[len(t1)-1], p)
	return modpMul(r1, []int64{inv}, p), modpMul(t1, []int64{inv}, p), true
}

// mgkGCD is the monic gcd in F_p[x]; the gcd of 0 and 0 is 0.
func mgkGCD(a, b []int64, p int64) []int64 {
	a, b = modpTrim(append([]int64(nil), a...)), modpTrim(append([]int64(nil), b...))
	for len(b) > 0 {
		_, rem, ok := modpDivMod(a, b, p)
		if !ok {
			return nil
		}
		a, b = b, rem
	}
	if len(a) == 0 {
		return nil
	}
	inv, _ := modpInv(a[len(a)-1], p)
	return modpMul(a, []int64{inv}, p)
}

// mgkLift accumulates the images of the polynomial vector by the Chinese remainder algorithm.
type mgkLift struct {
	residues [][]*big.Int
	modulus  *big.Int
}

// add takes the image modulo p into account. An image of another shape (degrees) is the mark of
// an unlucky prime: the smaller one is dropped. It reports whether the image was used.
func (l *mgkLift) add(image [][]int64, p int64) bool {
	if l.modulus != nil {
		if cmp := mgkShapeCompare(image, l.residues); cmp < 0 {
			return false
		} else if cmp > 0 {
			l.modulus = nil
		}
	}
	bp := big.NewInt(p)
	if l.modulus == nil {
		l.residues = make([][]*big.Int, len(image))
		for j, poly := range image {
			l.residues[j] = make([]*big.Int, len(poly))
			for d, c := range poly {
				l.residues[j][d] = big.NewInt(c)
			}
		}
		l.modulus = bp
		return true
	}
	inv, ok := modpInv(new(big.Int).Mod(l.modulus, bp).Int64(), p)
	if !ok {
		return false
	}
	tmp := new(big.Int)
	for j, poly := range image {
		for d, c := range poly {
			res := l.residues[j][d]
			diff := ((c-tmp.Mod(res, bp).Int64())%p + p) % p * inv % p
			res.Add(res, tmp.Mul(l.modulus, big.NewInt(diff)))
		}
	}
	l.modulus = new(big.Int).Mul(l.modulus, bp)
	return true
}

// mgkShapeCompare orders two vectors of polynomials by their total number of coefficients, and
// reports 0 only when every length agrees. Equal totals with different lengths count as larger,
// which restarts the lift.
func mgkShapeCompare(image [][]int64, residues [][]*big.Int) int {
	a, b, same := 0, 0, len(image) == len(residues)
	for j := range image {
		a += len(image[j])
		if j < len(residues) {
			same = same && len(image[j]) == len(residues[j])
		}
	}
	for j := range residues {
		b += len(residues[j])
	}
	switch {
	case same:
		return 0
	case a < b:
		return -1
	}
	return 1
}

// rationals reconstructs every coefficient as a rational number with numerator and denominator
// at most sqrt(modulus/2) (MCA §5.10); ok = false when one has no such form yet.
func (l *mgkLift) rationals() ([][]*big.Rat, bool) {
	bound := new(big.Int).Sqrt(new(big.Int).Rsh(l.modulus, 1))
	out := make([][]*big.Rat, len(l.residues))
	for j, poly := range l.residues {
		out[j] = make([]*big.Rat, len(poly))
		for d, c := range poly {
			r, ok := mgkRationalReconstruction(c, l.modulus, bound)
			if !ok {
				return nil, false
			}
			out[j][d] = r
		}
	}
	return out, true
}

// mgkRationalReconstruction returns r/t ≡ g modulo m with |r|, |t| ≤ bound and gcd(r, t) = 1,
// from the extended Euclidean algorithm for (m, g).
func mgkRationalReconstruction(g, m, bound *big.Int) (*big.Rat, bool) {
	r0, r1 := new(big.Int).Set(m), new(big.Int).Mod(g, m)
	if r1.Sign() == 0 {
		return new(big.Rat), true
	}
	t0, t1 := new(big.Int), big.NewInt(1)
	quo := new(big.Int)
	for r1.Cmp(bound) > 0 {
		rem := new(big.Int)
		quo.DivMod(r0, r1, rem)
		r0, r1 = r1, rem
		t0, t1 = t1, new(big.Int).Sub(t0, new(big.Int).Mul(quo, t1))
	}
	den := new(big.Int).Abs(t1)
	if r1.Sign() == 0 || den.Sign() == 0 || den.Cmp(bound) > 0 ||
		new(big.Int).GCD(nil, nil, den, r1).Cmp(big.NewInt(1)) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(r1, t1), true
}

func mgkSameRationals(a, b [][]*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for j := range a {
		if len(a[j]) != len(b[j]) {
			return false
		}
		for d := range a[j] {
			if a[j][d].Cmp(b[j][d]) != 0 {
				return false
			}
		}
	}
	return true
}

func mgkClearDenominators(v [][]*big.Rat) [][]*big.Int {
	scale := big.NewInt(1)
	for _, poly := range v {
		for _, c := range poly {
			scale = mgkLCM(scale, c.Denom())
		}
	}
	return mgkPrimitiveIntegers(v, scale)
}

// certified is step 3: it returns the vector only when every row of the matrix annihilates it.
// v lists the coordinates of columns 0..len(v)−1; the others are 0.
func (m *mgkMatrix) certified(v [][]*big.Int) ([]*polynomial.RationalFunc, mixedGeneralLogStatus) {
	var sum []*big.Int
	tmp := new(big.Int)
	for _, row := range m.rows {
		sum = sum[:0]
		for j, coord := range v {
			for a, ca := range row[j] {
				if ca.Sign() == 0 {
					continue
				}
				for b, cb := range coord {
					for len(sum) <= a+b {
						sum = append(sum, new(big.Int))
					}
					sum[a+b].Add(sum[a+b], tmp.Mul(ca, cb))
				}
			}
		}
		for _, c := range sum {
			if c.Sign() != 0 {
				return nil, mixedGeneralLogOverBudget
			}
		}
	}
	out := make([]*polynomial.RationalFunc, m.ncols)
	for j := range out {
		out[j] = polynomial.NewRationalZero()
		if j < len(v) {
			poly := make(mxPoly, len(v[j]))
			for d, c := range v[j] {
				poly[d] = polynomial.NewRationalConst(new(big.Rat).SetInt(c))
			}
			out[j] = mxToRF(mxDense(poly), m.v)
		}
	}
	return out, mixedGeneralLogFound
}
