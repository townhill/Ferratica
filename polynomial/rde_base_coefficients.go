package polynomial

import (
	"math/big"
	"sort"
)

// Solving d*y' + a*y = b by undetermined coefficients in the constant base case.
//
// Source: Bronstein, Symbolic Integration I, Sect. 6.3-6.4 (Bronstein/Chapter 6). When D = d/dx
// and every coefficient of d, a, b is a constant (K = Q(params), D|K = 0), RdeBoundDegreeBase
// (p. 199) gives the exact bound n on deg(y), and Dy = y' is the formal derivative. The
// equation is then K-LINEAR in the n+1 coefficients of y: every solution of degree <= n is a
// solution of the (N+1) x (n+1) linear system obtained by comparing coefficients of x^j,
// N = max(deg d + n - 1, deg a + n, deg b), and conversely.
//
// WHY NOT SPDE HERE. Bronstein's SPDE (p. 203) takes (r, z) = ExtendedEuclidean(a, d, b) with
// deg r < deg d and recurses with bound n - deg(d). When n < deg(d) that recursion starts below
// zero, so SPDE amounts to one extended-Euclidean step followed by the check z - Dr = 0. That
// step inverts a modulo d: a deg(d) x deg(d) solve over K. For
// (a+b*(x-1)^2)^p*(c+d*(x-1)^2)^q/(x-1)^2 that means a dense quintic over six parameters, and it
// did not finish (Ferratica-g797). The coefficient system decides the same question
// with only n+1 unknowns, and solveBaseRDETopDown (rde_base_leading_terms.go) solves it by back
// substitution from the top degree.
//
// This extends the n = 0 case already handled in RischDERationalWithField (a*y = b with y
// constant) to 0 < n < deg(d).
//
// It returns (y, true, true) for a verified solution, (nil, false, true) when the system is
// inconsistent (no solution of degree <= n, hence none at all, since the bound is exact), and
// decided = false when it could not settle the question, in which case the caller keeps SPDE.
func solveConstantBaseRDEByCoefficients(d, a, b *PolyOverField, fieldVar string, n int) (*PolyOverField, bool, bool) {
	d = normalizePolyOverFieldInput(d)
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if n < 0 || d.IsZero() || fieldVar == "" {
		return nil, false, false
	}

	degB := -1
	if !b.IsZero() {
		degB = b.Degree()
	}
	degA := -1
	if !a.IsZero() {
		degA = a.Degree()
	}
	N := degB
	if v := d.Degree() + n - 1; v > N {
		N = v
	}
	if v := degA + n; v > N {
		N = v
	}
	if N < 0 {
		return nil, false, false
	}

	cols := baseRDEColumns(d, a, fieldVar, n)
	aug := NewRFMatrix(N+1, n+2)
	for j := 0; j <= N; j++ {
		for i := 0; i <= n; i++ {
			aug.Set(j, i, getCoeffAtDegree(cols[i], j).Simplify())
		}
		aug.Set(j, n+1, getCoeffAtDegree(b, j).Simplify())
	}

	if augmentedSystemInconsistentBySpecialization(aug, fieldVar) {
		return nil, false, true
	}

	sol, decision := solveBaseRDETopDown(cols, b, max(d.Degree()-1, degA))
	switch decision {
	case rdeSolved:
	case rdeDecidedNoSolution:
		return nil, false, true
	default:
		return nil, false, false
	}

	y := NewPolyOverFieldZero()
	for i, c := range sol {
		if c == nil || c.IsZero() {
			continue
		}
		y = y.Add(NewPolyOverFieldMonomial(fieldVar, c.Simplify(), i))
	}
	y = normalizePolyOverFieldInput(y)

	// Verify rather than trust the elimination: d*y' + a*y must equal b exactly.
	yPrime, err := y.Differentiate()
	if err != nil {
		return nil, false, false
	}
	lhs := d.Mul(normalizePolyOverFieldInput(yPrime))
	if !a.IsZero() {
		lhs = lhs.Add(a.Mul(y))
	}
	if !normalizePolyOverFieldInput(lhs.Sub(b)).IsZero() {
		return nil, false, false
	}
	return y, true, true
}

// baseRDEColumns returns the columns of the coefficient system: column i is d*(x^i)' + a*x^i, for i = 0..n.
func baseRDEColumns(d, a *PolyOverField, fieldVar string, n int) []*PolyOverField {
	cols := make([]*PolyOverField, n+1)
	for i := 0; i <= n; i++ {
		col := NewPolyOverFieldZero()
		if i > 0 {
			deriv := NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(i), i-1)
			col = col.Add(d.Mul(deriv))
		}
		if !a.IsZero() {
			col = col.Add(a.Mul(NewPolyOverFieldMonomial(fieldVar, rationalOne, i)))
		}
		cols[i] = normalizePolyOverFieldInput(col)
	}
	return cols
}

// maxInconsistencySpecializationPoints bounds the points columnsIndependentBySpecialization
// tries; only a point of full column rank is a certificate, so the bound never affects
// correctness.
const maxInconsistencySpecializationPoints = 3

// augmentedSystemInconsistentBySpecialization returns true only when it has PROVED that the
// linear system [M | b] (aug, entries in K = Q(params)) has no solution over K. false means
// "not decided here".
//
// Certificate. M has c = aug.Cols-1 columns, so rank_K(M) <= c. When the c+1 columns of [M | b] are
// independent over K (columnsIndependentBySpecialization), rank_K([M | b]) = c+1 > rank_K(M), and by
// Rouche-Capelli the system is inconsistent.
//
// Why (Ferratica-vibh). Once Brown's gcd let Hermite reduction finish on the descended
// genus-2 as7d integrand, the next stall was this RDE system over Q(a,b,c,d,e,f). It has no
// solution, and the exact rational-function elimination spent its time in PolyMVGCD.
func augmentedSystemInconsistentBySpecialization(aug *RFMatrix, fieldVar string) bool {
	return aug != nil && aug.Cols >= 2 && columnsIndependentBySpecialization(aug, fieldVar)
}

// inconsistentOverFreeParameters is augmentedSystemInconsistentBySpecialization for entries in the constants of field.
// It applies only when every symbol of every entry is a declared free parameter (ParameterRegistry): those are
// algebraically independent. Generators, algebraic constants and builder constants (sqrt(a), log(2), exp(log a+log 2))
// need not be, and a point that breaks a relation between them proves nothing. An inconsistent system over Q(params) stays
// inconsistent over every extension field.
func inconsistentOverFreeParameters(aug *RFMatrix, baseVar string, field *DifferentialField) bool {
	if aug == nil || field == nil {
		return false
	}
	for _, row := range aug.Data {
		for _, e := range row {
			if e == nil {
				continue
			}
			for _, v := range append(collectPolyVariables(e.Num), collectPolyVariables(e.Den)...) {
				if v == baseVar || !field.FreeParameters.IsDeclared(v) {
					return false
				}
			}
		}
	}
	return augmentedSystemInconsistentBySpecialization(aug, baseVar)
}

// columnsIndependentBySpecialization returns true only when it has PROVED that the columns of m
// (entries in K = Q(params)) are linearly independent over K. false means "not decided here".
//
// Certificate. Evaluate every parameter at a point phi where all entry denominators are nonzero. If
// phi(m) has rank m.Cols, some m.Cols x m.Cols minor is nonzero at phi. That minor is a rational
// function of the entries, and evaluation commutes with the determinant (the same argument as MCA
// 3rd ed. Lemma 6.25, p.158), so the minor is nonzero in K. A point of lower rank decides nothing:
// the columns may be dependent, or phi may be unlucky. With no parameters the one evaluation is the
// exact rank.
func columnsIndependentBySpecialization(m *RFMatrix, fieldVar string) bool {
	if m == nil || m.Cols <= 0 || m.Rows < m.Cols {
		return false
	}
	paramSet := map[string]bool{}
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < m.Cols; j++ {
			e := m.Get(i, j)
			if e == nil {
				continue
			}
			for _, v := range collectPolyVariables(e.Num) {
				paramSet[v] = true
			}
			for _, v := range collectPolyVariables(e.Den) {
				paramSet[v] = true
			}
		}
	}
	if paramSet[fieldVar] {
		return false // not a K-system
	}
	params := make([]string, 0, len(paramSet))
	for v := range paramSet {
		params = append(params, v)
	}
	sort.Strings(params)
	points := maxInconsistencySpecializationPoints
	if len(params) == 0 {
		points = 1
	}
	primes := rtSpecializationPrimes(maxInconsistencySpecializationPoints * len(params))
	for k := 0; k < points; k++ {
		rows, ok := evaluateRFMatrix(m, rtSpecializationSubs(params, primes, k))
		if ok && ratMatrixRank(rows, m.Cols) == m.Cols {
			return true
		}
	}
	return false
}

// evaluateRFMatrix evaluates every entry of m at the point subs. ok = false when a denominator
// vanishes there or an entry keeps a variable.
func evaluateRFMatrix(m *RFMatrix, subs map[string]*RationalFunc) (rows [][]*big.Rat, ok bool) {
	rows = make([][]*big.Rat, m.Rows)
	for i := range rows {
		rows[i] = make([]*big.Rat, m.Cols)
		for j := range rows[i] {
			e := m.Get(i, j)
			if e == nil || e.IsZero() {
				rows[i][j] = new(big.Rat)
				continue
			}
			v, err := substituteInRational(e, subs)
			if err != nil || v == nil {
				return nil, false // a denominator vanishes at this point
			}
			r, isRat := rationalFuncAsRat(v.Simplify())
			if !isRat {
				return nil, false
			}
			rows[i][j] = r
		}
	}
	return rows, true
}

// ratMatrixRank is the rank of a rational matrix by exact Gaussian elimination (rows are copied).
func ratMatrixRank(rows [][]*big.Rat, cols int) int {
	m := make([][]*big.Rat, len(rows))
	for i, r := range rows {
		m[i] = make([]*big.Rat, cols)
		for j := 0; j < cols; j++ {
			m[i][j] = new(big.Rat).Set(r[j])
		}
	}
	rank := 0
	for c := 0; c < cols && rank < len(m); c++ {
		piv := -1
		for i := rank; i < len(m); i++ {
			if m[i][c].Sign() != 0 {
				piv = i
				break
			}
		}
		if piv < 0 {
			continue
		}
		m[rank], m[piv] = m[piv], m[rank]
		inv := new(big.Rat).Inv(m[rank][c])
		for i := rank + 1; i < len(m); i++ {
			if m[i][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Mul(m[i][c], inv)
			for j := c; j < cols; j++ {
				m[i][j].Sub(m[i][j], new(big.Rat).Mul(f, m[rank][j]))
			}
		}
		rank++
	}
	return rank
}
