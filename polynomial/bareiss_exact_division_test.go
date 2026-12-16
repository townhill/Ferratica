package polynomial

// Tests for the exact polynomial division in SolveLinearSystemAugmentedBareissNormalized
// (Ferratica-32hws).
//
// With polynomial entries and no normalizer, the Bareiss update divides by the previous pivot and
// the back-substitution divides by the diagonal; Sylvester's identity and Cramer's rule make all of
// those divisions exact. They used to be done as Div + Simplify, and Simplify relies on PolyMVGCD,
// which answers 1 once the operands together exceed maxGCDTermSize (500) counted terms. Past that
// size the division was silently not performed, the matrix stopped being polynomial, and the
// solution came back with degrees far above the Cramer bound. These tests pin:
//
//   - that the solutions are EXACT, by clearing denominators and cross-multiplying on PolyMV (no
//     Simplify anywhere in the check), on pseudo-random systems in one and in two variables;
//   - that singular systems still fail, with the error of the unchanged fallback;
//   - the regression itself: dense systems whose operands pass the gcd bailout stay polynomial and
//     within the Cramer degree bound;
//   - that a normalizer keeps the old path.

import (
	"math/big"
	"math/rand"
	"strings"
	"testing"
	"time"
)

// bxdMonomial returns c·Π vars[i]^exps[i].
func bxdMonomial(vars []string, exps []int, c int64) *PolyMV {
	p := NewPolyConst(big.NewRat(c, 1))
	for i, v := range vars {
		for e := 0; e < exps[i]; e++ {
			p = p.Mul(NewPolyVar(v))
		}
	}
	return p
}

// bxdRandomPoly returns a pseudo-random polynomial of total degree at most maxDeg in vars: each
// monomial is present with probability density, with a nonzero coefficient in [-3, 3].
func bxdRandomPoly(r *rand.Rand, vars []string, maxDeg int, density float64) *PolyMV {
	p := NewPolyZero()
	var walk func(i int, exps []int, remaining int)
	walk = func(i int, exps []int, remaining int) {
		if i == len(vars) {
			if r.Float64() < density {
				if c := int64(r.Intn(7) - 3); c != 0 {
					p = p.Add(bxdMonomial(vars, exps, c))
				}
			}
			return
		}
		for e := 0; e <= remaining; e++ {
			exps[i] = e
			walk(i+1, exps, remaining-e)
		}
	}
	walk(0, make([]int, len(vars)), maxDeg)
	return p
}

// bxdDenseUnivariate returns a dense polynomial of exactly the given degree in x: every coefficient
// is a nonzero integer in [-3, 3], so it has degree+1 terms.
func bxdDenseUnivariate(r *rand.Rand, degree int) *PolyMV {
	p := NewPolyZero()
	pow := NewPolyConst(big.NewRat(1, 1))
	x := NewPolyVar("x")
	for e := 0; e <= degree; e++ {
		c := int64(r.Intn(3) + 1)
		if r.Intn(2) == 0 {
			c = -c
		}
		p = p.Add(pow.Mul(NewPolyConst(big.NewRat(c, 1))))
		pow = pow.Mul(x)
	}
	return p
}

// bxdAsRF wraps a polynomial as a RationalFunc with denominator one.
func bxdAsRF(p *PolyMV) *RationalFunc { return NewRationalFunc(p, NewPolyConst(big.NewRat(1, 1))) }

// bxdRandomSystem is an n x (n+1) augmented system of pseudo-random polynomials. hollow zeroes the
// diagonal of the coefficient matrix, which forces row swaps in the elimination.
func bxdRandomSystem(r *rand.Rand, vars []string, maxDeg int, density float64, n int, hollow bool) *RFMatrix {
	aug := NewRFMatrix(n, n+1)
	for i := 0; i < n; i++ {
		for j := 0; j <= n; j++ {
			if hollow && i == j {
				continue
			}
			aug.Set(i, j, bxdAsRF(bxdRandomPoly(r, vars, maxDeg, density)))
		}
	}
	return aug
}

// bxdEval evaluates p at the given values of its variables.
func bxdEval(p *PolyMV, vals map[string]*big.Rat) *big.Rat {
	if p == nil || p.IsZero() {
		return new(big.Rat)
	}
	if p.Var == "" {
		return new(big.Rat).Set(p.Const)
	}
	x := vals[p.Var]
	sum := new(big.Rat)
	for t := p.Head; t != nil; t = t.Next {
		pow := big.NewRat(1, 1)
		for e := 0; e < t.Exp; e++ {
			pow.Mul(pow, x)
		}
		term := bxdEval(t.Coeff, vals)
		term.Mul(term, pow)
		sum.Add(sum, term)
	}
	return sum
}

// bxdDet is the determinant of a rational matrix by Gaussian elimination.
func bxdDet(m [][]*big.Rat) *big.Rat {
	n := len(m)
	det := big.NewRat(1, 1)
	for c := 0; c < n; c++ {
		pivot := -1
		for i := c; i < n; i++ {
			if m[i][c].Sign() != 0 {
				pivot = i
				break
			}
		}
		if pivot < 0 {
			return new(big.Rat)
		}
		if pivot != c {
			m[c], m[pivot] = m[pivot], m[c]
			det.Neg(det)
		}
		det.Mul(det, m[c][c])
		for i := c + 1; i < n; i++ {
			f := new(big.Rat).Quo(m[i][c], m[c][c])
			for j := c; j < n; j++ {
				m[i][j].Sub(m[i][j], new(big.Rat).Mul(f, m[c][j]))
			}
		}
	}
	return det
}

// bxdNonsingular reports whether the coefficient matrix of aug has a nonzero determinant at one of
// a few pseudo-random points. A nonzero value PROVES the polynomial matrix nonsingular; zero at all
// of them is treated as singular.
func bxdNonsingular(r *rand.Rand, aug *RFMatrix, vars []string) bool {
	n := aug.Rows
	for attempt := 0; attempt < 4; attempt++ {
		vals := map[string]*big.Rat{}
		for _, v := range vars {
			vals[v] = big.NewRat(int64(r.Intn(11)-5)+int64(attempt)*13+1, 1)
		}
		m := make([][]*big.Rat, n)
		for i := range m {
			m[i] = make([]*big.Rat, n)
			for j := range m[i] {
				m[i][j] = bxdEval(aug.Get(i, j).Num, vals)
			}
		}
		if bxdDet(m).Sign() != 0 {
			return true
		}
	}
	return false
}

// bxdLeadingConstant is the leading coefficient of p, as a rational number.
func bxdLeadingConstant(p *PolyMV) *big.Rat {
	for p != nil && !p.IsZero() && !p.IsConstant() {
		p = p.LeadingCoeff()
	}
	if p == nil || p.IsZero() {
		return new(big.Rat)
	}
	return new(big.Rat).Set(p.Const)
}

// bxdCommonDenominator writes every solution entry over one denominator. Entries whose denominators
// are equal, or constant multiples of the first, are folded without any product; only when they are
// not does it fall back to the product of all the denominators. Zero entries need no denominator.
func bxdCommonDenominator(sol []*RationalFunc) ([]*PolyMV, *PolyMV) {
	var den0 *PolyMV
	for _, s := range sol {
		if !s.Num.IsZero() {
			den0 = s.Den
			break
		}
	}
	nums := make([]*PolyMV, len(sol))
	if den0 == nil {
		for j := range nums {
			nums[j] = NewPolyZero()
		}
		return nums, NewPolyConst(big.NewRat(1, 1))
	}
	shared := true
	for j, s := range sol {
		switch {
		case s.Num.IsZero():
			nums[j] = NewPolyZero()
		case polyMVEqual(s.Den, den0):
			nums[j] = s.Num
		default:
			ratio := new(big.Rat).Quo(bxdLeadingConstant(s.Den), bxdLeadingConstant(den0))
			if ratio.Sign() != 0 && polyMVEqual(s.Den, den0.Mul(NewPolyConst(ratio))) {
				nums[j] = s.Num.Mul(NewPolyConst(new(big.Rat).Inv(ratio)))
			} else {
				shared = false
			}
		}
		if !shared {
			break
		}
	}
	if shared {
		return nums, den0
	}
	den := NewPolyConst(big.NewRat(1, 1))
	for _, s := range sol {
		den = den.Mul(s.Den)
	}
	for j, s := range sol {
		cofactor := NewPolyConst(big.NewRat(1, 1))
		for k, other := range sol {
			if k != j {
				cofactor = cofactor.Mul(other.Den)
			}
		}
		nums[j] = s.Num.Mul(cofactor)
	}
	return nums, den
}

// bxdVerifySolves checks A u = b EXACTLY by clearing denominators: with u_j = nums[j]/den, every
// row must satisfy sum_j A_ij nums[j] = b_i den as an identity of polynomials. Only PolyMV
// multiplication, addition and the zero test are used, so nothing here depends on Simplify or on
// PolyMVGCD.
func bxdVerifySolves(t *testing.T, label string, aug *RFMatrix, sol []*RationalFunc) {
	t.Helper()
	n := aug.Rows
	if len(sol) != n {
		t.Fatalf("%s: %d solution entries for %d unknowns", label, len(sol), n)
	}
	for i := 0; i < n; i++ {
		for j := 0; j <= n; j++ {
			if !aug.Get(i, j).Den.IsOne() {
				t.Fatalf("%s: the test system must be polynomial, entry (%d,%d) has a denominator", label, i, j)
			}
		}
	}
	nums, den := bxdCommonDenominator(sol)
	for i := 0; i < n; i++ {
		lhs := NewPolyZero()
		for j := 0; j < n; j++ {
			lhs = lhs.Add(aug.Get(i, j).Num.Mul(nums[j]))
		}
		if !lhs.Sub(aug.Get(i, n).Num.Mul(den)).IsZero() {
			t.Errorf("%s: row %d of A u = b does not hold exactly", label, i)
		}
	}
}

// TestBareissExactDivision_SolvesPolynomialSystemsExactly solves pseudo-random polynomial systems,
// n = 2..5, in one variable (degree at most 3) and in two (x and a parameter a, total degree at
// most 2), plus hollow systems whose zero diagonal forces row swaps, and verifies every answer
// EXACTLY. A system the solver rejects must really be singular: a nonzero determinant at some
// rational point proves it is not.
func TestBareissExactDivision_SolvesPolynomialSystemsExactly(t *testing.T) {
	r := rand.New(rand.NewSource(20261003))
	families := []struct {
		name    string
		vars    []string
		maxDeg  int
		density float64
		hollow  bool
		perSize int
	}{
		{"x, degree <= 3", []string{"x"}, 3, 0.8, false, 6},
		{"x and a, total degree <= 2", []string{"x", "a"}, 2, 0.6, false, 6},
		{"x, degree <= 3, zero diagonal (row swaps)", []string{"x"}, 3, 0.8, true, 3},
	}
	total, solved, singular := 0, 0, 0
	for _, f := range families {
		for n := 2; n <= 5; n++ {
			for c := 0; c < f.perSize; c++ {
				label := f.name + " n=" + string(rune('0'+n)) + " #" + string(rune('0'+c))
				aug := bxdRandomSystem(r, f.vars, f.maxDeg, f.density, n, f.hollow)
				total++
				sol, err := SolveLinearSystemAugmentedBareiss(aug)
				if err != nil {
					if bxdNonsingular(r, aug, f.vars) {
						t.Errorf("%s: the solver rejected a nonsingular system: %v", label, err)
					} else {
						singular++
					}
					continue
				}
				bxdVerifySolves(t, label, aug, sol)
				solved++
			}
		}
	}
	if total < 40 {
		t.Fatalf("only %d systems were generated, want at least 40", total)
	}
	if solved < 30 {
		t.Fatalf("only %d of %d systems were nonsingular, want at least 30", solved, total)
	}
	t.Logf("%d systems: %d solved and verified exactly, %d singular and rejected", total, solved, singular)
}

// TestBareissExactDivision_SingularSystemStillErrors: a singular system must still be an error, and
// the message is the one the unchanged loop produces. The zero column is found in the forward
// elimination; the 2x2 system with proportional rows reaches the back-substitution with a zero
// determinant, where the new path declines and the old loop reports it.
func TestBareissExactDivision_SingularSystemStillErrors(t *testing.T) {
	x := NewPolyVar("x")
	one := NewPolyConst(big.NewRat(1, 1))
	c := func(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }
	build := func(rows [][]*PolyMV) *RFMatrix {
		aug := NewRFMatrix(len(rows), len(rows)+1)
		for i, row := range rows {
			for j, p := range row {
				aug.Set(i, j, bxdAsRF(p))
			}
		}
		return aug
	}
	cases := []struct {
		name string
		aug  *RFMatrix
	}{
		{"zero column (3x3)", build([][]*PolyMV{
			{x, c(0), one, c(1)},
			{one, c(0), x, c(2)},
			{x.Add(one), c(0), c(2), c(3)},
		})},
		{"proportional rows (2x2, consistent)", build([][]*PolyMV{
			{x, one, c(1)},
			{x.Mul(c(2)), c(2), c(2)},
		})},
		{"proportional rows (3x3, inconsistent)", build([][]*PolyMV{
			{one, c(2), c(3), c(1)},
			{c(2), c(4), c(6), c(3)},
			{x, one, one, c(2)},
		})},
	}
	for _, tc := range cases {
		sol, err := SolveLinearSystemAugmentedBareiss(tc.aug)
		if err == nil {
			t.Errorf("%s: want an error, got the solution %v", tc.name, sol)
			continue
		}
		if !strings.Contains(err.Error(), "SolveLinearSystemAugmentedBareiss: singular matrix") {
			t.Errorf("%s: the error is not the singular-matrix error of the unchanged loop: %v", tc.name, err)
		}
	}
}

// TestBareissExactDivision_StaysPolynomialPastTheGCDBailout is the regression. A dense system of
// n x n polynomials of degree d in x has Cramer degree bound n*d for every numerator and for the
// denominator. Its step k = 3 operands are 576 counted terms (n = 5, d = 26), past the 500 at which
// PolyMVGCD answers 1, so the old Div + Simplify silently skipped the exact division and the
// denominators came back far above the bound. With exact division the solution stays polynomial
// over det A.
func TestBareissExactDivision_StaysPolynomialPastTheGCDBailout(t *testing.T) {
	cases := []struct {
		n, degree int
		note      string
	}{
		{5, 26, "step k=3 operands are 576 counted terms"},
		// On main this instance does not finish in hours: from step k=4 on the matrix is no longer
		// polynomial (the pivot is degree 192 over degree 72) and the back-substitution
		// cross-multiplies denominators of that size at every step.
		{6, 24, "on main this does not finish in hours"},
	}
	for _, tc := range cases {
		bound := tc.n * tc.degree
		r := rand.New(rand.NewSource(int64(1000*tc.n + tc.degree)))
		aug := NewRFMatrix(tc.n, tc.n+1)
		for i := 0; i < tc.n; i++ {
			for j := 0; j < tc.n; j++ {
				aug.Set(i, j, bxdAsRF(bxdDenseUnivariate(r, tc.degree)))
			}
		}
		aug.Set(0, tc.n, NewRationalOne()) // right-hand side e_0

		start := time.Now()
		sol, err := SolveLinearSystemAugmentedBareiss(aug)
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("n=%d degree=%d (%s): %v", tc.n, tc.degree, tc.note, err)
		}
		maxNum, maxDen := 0, 0
		overBound := false
		for i, s := range sol {
			if d := s.Num.Degree(); d > maxNum {
				maxNum = d
			}
			if d := s.Den.Degree(); d > maxDen {
				maxDen = d
			}
			if s.Num.Degree() > bound || s.Den.Degree() > bound {
				overBound = true
				t.Errorf("n=%d degree=%d: solution %d has x-degree %d over %d, above the Cramer bound %d",
					tc.n, tc.degree, i, s.Num.Degree(), s.Den.Degree(), bound)
			}
		}
		if overBound {
			// The solution is bloated, so cross-multiplying it would cost far more than it proves.
			continue
		}
		bxdVerifySolves(t, "dense n="+string(rune('0'+tc.n)), aug, sol)
		t.Logf("n=%d degree=%d (%s): solved in %s, largest numerator degree %d, largest denominator degree %d, bound %d",
			tc.n, tc.degree, tc.note, elapsed.Round(time.Millisecond), maxNum, maxDen, bound)
	}
}

// TestBareissExactDivision_NormalizedPathUnchanged: with a normalizer the entries live modulo
// algebraic relations, the identity is not exact in the free polynomial ring, and the old loop must
// run. An identity normalizer changes no value, so on every system the result must equal the
// result without a normalizer, compared by exact difference (the numerator of the difference must
// be the zero polynomial). The third system has genuine denominators, which the new path never
// takes.
func TestBareissExactDivision_NormalizedPathUnchanged(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), NewPolyConst(big.NewRat(1, 1)))
	one := NewRationalOne()
	rc := func(n int64) *RationalFunc { return NewRationalConst(big.NewRat(n, 1)) }

	// [x 1; 1 2] u = [x+1; 3]
	small := NewRFMatrix(2, 3)
	small.Set(0, 0, x)
	small.Set(0, 1, one)
	small.Set(0, 2, x.Add(one))
	small.Set(1, 0, one)
	small.Set(1, 1, rc(2))
	small.Set(1, 2, rc(3))

	// A 3x3 polynomial system with a row swap.
	swap := NewRFMatrix(3, 4)
	rows := [][]*RationalFunc{
		{rc(0), x, one, rc(1)},
		{one, rc(0), x.Add(one), x},
		{rc(2), x.Mul(x), rc(0), rc(3)},
	}
	for i, row := range rows {
		for j, v := range row {
			swap.Set(i, j, v)
		}
	}

	// A 3x3 system with rational-function entries (denominators x and x+1).
	xPlus1 := x.Add(one)
	rational := NewRFMatrix(3, 4)
	rrows := [][]*RationalFunc{
		{one.Div(x), one, rc(2), one},
		{rc(1), one.Div(xPlus1), x, rc(2)},
		{x, rc(3), one.Div(x.Mul(xPlus1)), rc(1)},
	}
	for i, row := range rrows {
		for j, v := range row {
			rational.Set(i, j, v)
		}
	}

	identity := func(r *RationalFunc) *RationalFunc { return r }
	for name, aug := range map[string]*RFMatrix{"2x2 polynomial": small, "3x3 polynomial with a swap": swap, "3x3 rational": rational} {
		plain, err := SolveLinearSystemAugmentedBareissNormalized(aug, nil)
		if err != nil {
			t.Fatalf("%s: without a normalizer: %v", name, err)
		}
		normalized, err := SolveLinearSystemAugmentedBareissNormalized(aug, identity)
		if err != nil {
			t.Fatalf("%s: with the identity normalizer: %v", name, err)
		}
		if len(plain) != len(normalized) {
			t.Fatalf("%s: %d against %d solution entries", name, len(plain), len(normalized))
		}
		for i := range plain {
			if !plain[i].Sub(normalized[i]).IsZero() {
				t.Errorf("%s: solution %d differs\n  nil normalizer:      %v\n  identity normalizer: %v",
					name, i, plain[i], normalized[i])
			}
		}
	}
}
