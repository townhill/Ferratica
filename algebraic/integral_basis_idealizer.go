package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math"
)

// This file replaces the per-kernel-vector heuristic previously used inside
// computeIntegralBasis (integral_basis.go) and computeIntegralBasisLocalAtZero
// (integral_basis_trager.go) with Trager's actual radical/idealizer algorithm.
//
// Source: B.M. Trager, "Integration of Algebraic Functions" (thesis), Ch. 2,
// printed pp. 247-252 (image files Trager/images/Chapter 2/page-249.png ..
// page-256.png; the printed page number is the file number minus 2 throughout
// this chapter). All formulas below were read directly off those pages.
//
// THE BUG THIS REPLACES: enlarging the order by taking a basis of the
// p-trace-radical kernel mod p and accepting u/p for each kernel BASIS VECTOR
// u that tests integral is not Trager's algorithm. The next order is the
// IDEALIZER of the radical, i.e. Id(J_q(V)) = {u in QF(V) : u*J_q(V) subset of
// J_q(V)}; an integral combination u1+u2 of two kernel vectors, neither of
// whose halves u_i/q is individually integral, is a real element of the
// idealizer that the old per-vector test misses, silently returning a
// non-maximal order. Steps 3-5 below compute the idealizer directly instead of
// testing individual kernel vectors.
//
// THE ALGORITHM (printed p.249, "algorithm for computing the integral closure
// of V = R[alpha] over R", R = K[x]):
//   1. d := disc(V) = det(SP_w).  k := d.                          [once]
//   2. q := product of the distinct primes p with p | k and p^2 | d.
//      If q is a unit, V is integrally closed: return V.
//   3. Find J_q(V), the radical of (q) in V.
//   4. Find V_hat, the idealizer of J_q(V), along with M the change of basis
//      matrix from V_hat to V.
//   5. k := det(M). If k is a unit, return V. Otherwise d := d/k^2,
//      V := V_hat, go to 2 (NOT back to step 1 -- d is carried forward, not
//      recomputed from a resultant; printed p.249's own optimization note
//      says step 2 need only look at the primes touched by the previous k).
//
// q (printed p.251, "2.1 Radical of the Discriminant" and eq. (5)-Jq(V)) is
// computed via squarefree decomposition rather than full factorization into
// irreducibles -- Trager never needs q broken into single primes, only
// squarefree, because the trace-radical construction (step 3) already handles
// a product of several primes via the CRT-equivalent M_q construction.
//
// STEP 3 (printed pp.250-251, "2.1.1 Computing the p-trace-radical" and the
// Jq(V) paragraph): since char K = 0 > n = deg(V/R) (Thm 2.10), the
// q-trace-radical equals the q-radical. With SP_w = (sp(w_i w_j)) the trace
// form (eq. 3) and M_q the 2n x n vertical concatenation of SP_w and q*I_n,
//   J_q(V) = { u in QF(V) : M_q . u in q*R^{2n} }.
// Hermitian-row-reduce M_q (an elementary-row-operations-only triangularization
// possible because R = K[x] is Euclidean, printed p.251); let M_hat be the
// square upper-triangular matrix of the first n rows of the reduction. The
// text says "the columns of this inverse matrix [M_hat^-1] provide a basis for
// the solutions to equation (5)" -- more precisely (worked out from the
// definition of M_q: since the reduction is unimodular, the last n rows
// collapse to zero, so M_q.u in q*R^{2n} iff M_hat.u in q*R^n iff u in
// q*M_hat^-1 * R^n): the radical basis is the COLUMNS of q * M_hat^-1. This
// scaling is what makes the columns come out as genuine POLYNOMIAL coordinate
// vectors (not just elements of QF(R)^n): the q*I_n block was added
// specifically to force every solution into R^n (page 251, top), so the
// solution module q*M_hat^-1*R^n is automatically a submodule of R^n, and in
// particular its generators (the columns) lie in R^n.
//
// STEP 4 (printed p.252, "2.2 Computing the Idealizer"): for each radical
// basis element m_i, N_i is the matrix of "multiplication by m_i" with INPUT
// coordinates w.r.t. the OLD basis w and OUTPUT coordinates w.r.t. the radical
// basis m. Stack N_1..N_n vertically (n^2 x n, entries in K(x)); clear
// denominators by their LCM L so L*N has polynomial entries and
// L*N.u in L*R^{n^2} is equivalent to N.u in R^{n^2}; Hermitian-row-reduce;
// take the first n rows N_hat (square); the new (idealizer) basis, expressed
// w.r.t. the OLD basis w, is the columns of L * N_hat^-1 (same q-scaling
// argument as step 3, with L playing the role of q).
//
// STEP 5, k = det(M): the printed text says "the transpose of M_hat^-1 [from
// step 4] is the change of basis matrix" -- but M_hat^-1 (equivalently
// L*N_hat^-1) is generically NOT a polynomial matrix (its own determinant is
// L^n/det(N_hat), of negative degree once there is real growth), so neither
// it nor its transpose can be "M", which the disc-scaling lemma on printed
// p.247 requires to be an n x n matrix of POLYNOMIALS. The matrix that
// actually satisfies that role is N_hat ITSELF (already polynomial, being a
// Hermitian-row-reduction output): old basis element w_i, expressed in the
// NEW (bigger) basis, is exactly row/column i of N_hat (this is the matrix
// inverse of the "new-in-terms-of-old" map L*N_hat^-1, up to the harmless
// transpose noted in the text -- transposition never changes a determinant).
// This is confirmed on the y^2 = x^3 cusp: the known maximal order is
// {1, y/x}, and this file's construction gives N_hat = diag(1, x), so
// k = det(N_hat) = x, and disc({1,y/x}) = disc({1,y})/k^2 = 4x^3/x^2 = 4x,
// which is exactly the known (squarefree) discriminant of the maximal order.
// Concretely: k := det(N_hat) / L^n (an exact division, asserted below).
//
// Every element this file returns is independently re-verified integral via
// elementIsIntegralByPowerTraces (defined in integral_basis.go, alongside its
// local-ring sibling elementIsIntegralAtPrimeByPowerTraces) before it is
// handed back to the caller (never return an unverified basis).

// hermitianRowReduceOverKx triangularizes an nrows x ncols matrix over
// R = K[x] (nrows >= ncols, rank ncols) using ONLY elementary row operations
// (row swap, and row_i -= q*row_j for a polynomial q) -- Trager Ch.2, printed
// pp.251-252, the 8-step "hermitian row reduction" algorithm:
//
//  1. loop for j = 1 thru ncols
//  2. choose k such that d(M_kj) is minimal for j <= k <= nrows
//  3. exchange rows j and k
//  4. loop for i = j+1 thru nrows
//  5. let q be the polynomial part of M_ij / M_jj
//  6. replace M_i with M_i - q*M_j
//  7. if there is some M_ij != 0 for j < i <= nrows then go to 2
//  8. return M
//
// d is the degree size function (d(0) = +infinity, printed p.251). Because
// R = K[x] is Euclidean, each pass through steps 2-6 strictly decreases the
// minimal degree remaining in column j whenever it does not immediately zero
// the column out (ordinary Euclidean-algorithm termination), so the loop
// always terminates; the result is upper triangular in its first ncols rows
// with all remaining rows identically zero (proved in the doc comment above:
// later columns j' > j only ever touch rows >= j' and columns >= j', so a
// once-cleared column stays cleared).
func hermitianRowReduceOverKx(M [][]*polynomial.PolyOverField) ([][]*polynomial.PolyOverField, error) {
	if len(M) == 0 {
		return nil, fmt.Errorf("hermitianRowReduceOverKx: empty matrix")
	}
	nrows := len(M)
	ncols := len(M[0])
	if ncols == 0 {
		return nil, fmt.Errorf("hermitianRowReduceOverKx: matrix has zero columns")
	}
	if nrows < ncols {
		return nil, fmt.Errorf("hermitianRowReduceOverKx: nrows (%d) < ncols (%d)", nrows, ncols)
	}

	R := make([][]*polynomial.PolyOverField, nrows)
	for i := range M {
		if len(M[i]) != ncols {
			return nil, fmt.Errorf("hermitianRowReduceOverKx: ragged matrix at row %d", i)
		}
		R[i] = make([]*polynomial.PolyOverField, ncols)
		copy(R[i], M[i])
		for j := 0; j < ncols; j++ {
			if R[i][j] == nil {
				R[i][j] = polynomial.NewPolyOverFieldZero()
			}
		}
	}

	degOf := func(p *polynomial.PolyOverField) int {
		if p == nil || p.IsZero() {
			return math.MaxInt
		}
		return p.Degree()
	}

	for j := 0; j < ncols; j++ {
		for {
			// Step 2: choose the row with the minimal-degree entry in column j.
			k := j
			best := degOf(R[j][j])
			for i := j + 1; i < nrows; i++ {
				if d := degOf(R[i][j]); d < best {
					best = d
					k = i
				}
			}
			if best == math.MaxInt {
				return nil, fmt.Errorf("hermitianRowReduceOverKx: column %d is entirely zero at/below row %d (rank deficient input)", j, j)
			}
			// Step 3.
			R[j], R[k] = R[k], R[j]

			// Steps 4-6.
			for i := j + 1; i < nrows; i++ {
				if R[i][j].IsZero() {
					continue
				}
				q, _, err := polynomial.PolyDivide(R[i][j], R[j][j])
				if err != nil {
					return nil, fmt.Errorf("hermitianRowReduceOverKx: division failed reducing row %d by pivot row %d: %w", i, j, err)
				}
				if q.IsZero() {
					continue
				}
				for c := j; c < ncols; c++ {
					R[i][c] = R[i][c].Sub(q.Mul(R[j][c]))
				}
			}

			// Step 7: repeat until column j is entirely zero below the diagonal.
			clear := true
			for i := j + 1; i < nrows; i++ {
				if !R[i][j].IsZero() {
					clear = false
					break
				}
			}
			if clear {
				break
			}
		}
	}

	return R, nil
}

// invertPolyMatrixToRational inverts the n x n polynomial matrix m over K(x),
// returning inv such that inv[row][col] = (m^-1)_{row,col}. Reuses the
// existing RationalFunc-based Matrix.Solve rather than a bespoke inversion
// routine.
func invertPolyMatrixToRational(m [][]*polynomial.PolyOverField, n int) ([][]*polynomial.RationalFunc, error) {
	mat := NewMatrix(n, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			mat.Set(i, j, zPolyToRationalFunc(m[i][j]))
		}
	}
	inv := make([][]*polynomial.RationalFunc, n)
	for i := range inv {
		inv[i] = make([]*polynomial.RationalFunc, n)
	}
	for col := 0; col < n; col++ {
		e := make([]*polynomial.RationalFunc, n)
		for i := range e {
			e[i] = polynomial.NewRationalZero()
		}
		e[col] = polynomial.NewRationalOne()
		x, err := mat.Solve(e)
		if err != nil {
			return nil, fmt.Errorf("invertPolyMatrixToRational: solve failed for column %d: %w", col, err)
		}
		for row := 0; row < n; row++ {
			inv[row][col] = x[row]
		}
	}
	return inv, nil
}

// traceFormPolyMatrix computes SP_w = (sp(w_i w_j)) as an n x n matrix of
// genuine K[x] polynomials. Since {w_i} is (by construction, at every
// iteration of computeIntegralClosureTrager) a basis of a ring V that is a
// finite extension of R = K[x], each product w_i*w_j lies in V, and the trace
// of an integral element over the integrally closed ring R lies in R -- so
// sp(w_i w_j) must reduce to a polynomial with NO denominator. This is
// asserted defensively rather than assumed: if the basis is not actually
// closed under multiplication (an upstream bug), clearDenominators's LCM
// comes back with positive degree and this returns an error instead of
// silently scaling the trace form by a non-unit (which would corrupt the
// q-membership condition M_q.u in q*R^{2n}).
func traceFormPolyMatrix(basis []*AlgebraicFunction, newtonSums []*polynomial.RationalFunc, n int, baseVar string) ([][]*polynomial.PolyOverField, error) {
	traceMat, err := buildTraceMatrix(basis, newtonSums, n)
	if err != nil {
		return nil, err
	}
	scaled, lcm, err := clearDenominators(traceMat, baseVar)
	if err != nil {
		return nil, err
	}
	if lcm.Degree() > 0 {
		return nil, fmt.Errorf("traceFormPolyMatrix: trace matrix has a non-unit denominator %s; the current order is not closed under multiplication", lcm.String())
	}
	invLcm := polynomial.NewRationalOne()
	if lcm.Const != nil && !lcm.Const.IsZero() {
		invLcm = lcm.Const.Inv()
	}
	out := make([][]*polynomial.PolyOverField, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*polynomial.PolyOverField, n)
		for j := 0; j < n; j++ {
			// A denominator free of x (a parameter a, or a number) is a unit of K[x].
			r := scaled.Get(i, j).Mul(invLcm)
			p, ok, err := rationalFuncToKxPolynomial(r, baseVar)
			if err != nil {
				return nil, err
			}
			if !ok {
				return nil, fmt.Errorf("traceFormPolyMatrix: sp(w_%d,w_%d) = %s did not reduce to a polynomial", i, j, r.String())
			}
			out[i][j] = p
		}
	}
	return out, nil
}

// polyMatrixDeterminant computes det(m) for a small n x n matrix of
// polynomials, reusing the existing RationalFunc-based Matrix.Determinant.
func polyMatrixDeterminant(m [][]*polynomial.PolyOverField, baseVar string) (*polynomial.PolyOverField, error) {
	n := len(m)
	mat := NewMatrix(n, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			mat.Set(i, j, zPolyToRationalFunc(m[i][j]))
		}
	}
	detRat := mat.Determinant()
	return rationalDiscToPoly(detRat, baseVar)
}

// rationalFuncToKxPolynomial converts r (an element of K(x), K = Q(params))
// into a genuine PolyOverField in baseVar, tolerating a denominator that
// reduces to a nonzero FIELD CONSTANT (no dependence on baseVar) -- such a
// denominator is a unit of K[x] = R and does not disqualify r from being a
// polynomial (e.g. r = 1/9 is the constant polynomial 1/9, not "not a
// polynomial"). It attempts a GCD-based cancellation first, mirroring
// rationalDiscToPoly, in case Num/Den were not already in lowest terms.
// ok=false means r's denominator genuinely depends on baseVar even after
// that cancellation, i.e. r is NOT an element of R.
func rationalFuncToKxPolynomial(r *polynomial.RationalFunc, baseVar string) (*polynomial.PolyOverField, bool, error) {
	if r == nil || r.IsZero() {
		return polynomial.NewPolyOverFieldZero(), true, nil
	}
	numP, err := polyMVToPolyOverField(r.Num, baseVar)
	if err != nil {
		return nil, false, err
	}
	denP, err := polyMVToPolyOverField(r.Den, baseVar)
	if err != nil {
		return nil, false, err
	}
	if denP.Degree() > 0 {
		if g, gerr := polynomial.PolyGCD(numP, denP); gerr == nil && g != nil && g.Degree() > 0 {
			if qn, remN, derr := polynomial.PolyDivide(numP, g); derr == nil && remN.IsZero() {
				if qd, remD, derr2 := polynomial.PolyDivide(denP, g); derr2 == nil && remD.IsZero() {
					numP, denP = qn, qd
				}
			}
		}
	}
	if denP.Degree() > 0 {
		return nil, false, nil
	}
	if denP.IsZero() {
		return nil, false, fmt.Errorf("rationalFuncToKxPolynomial: zero denominator")
	}
	invDenConst := polynomial.NewRationalOne()
	if denP.Const != nil && !denP.Const.IsZero() {
		invDenConst = denP.Const.Inv()
	}
	return scalePolyOverFieldCoefficients(numP, invDenConst), true, nil
}

// traceRadicalModulus computes q (printed p.249 step 2, and p.251's
// squarefree-decomposition restatement): the squarefree product of the
// factors of d that both divide k and appear in d with multiplicity >= 2.
// q comes back as a unit (degree <= 0) exactly when V is already integrally
// closed with respect to every prime touched by k.
func traceRadicalModulus(d, k *polynomial.PolyOverField) (*polynomial.PolyOverField, error) {
	sqfD, err := polynomial.Squarefree(d)
	if err != nil {
		return nil, fmt.Errorf("traceRadicalModulus: squarefree(d) failed: %w", err)
	}
	squareful := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for m := 2; m < len(sqfD); m++ {
		if sqfD[m] != nil && sqfD[m].Degree() > 0 {
			squareful = squareful.Mul(sqfD[m])
		}
	}
	if squareful.Degree() <= 0 {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), nil
	}
	g, err := polynomial.PolyGCD(k, squareful)
	if err != nil {
		return nil, fmt.Errorf("traceRadicalModulus: gcd(k, squareful part of d) failed: %w", err)
	}
	if g == nil || g.Degree() <= 0 {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), nil
	}
	gSqf, err := polynomial.Squarefree(g)
	if err != nil {
		return nil, fmt.Errorf("traceRadicalModulus: squarefree(gcd) failed: %w", err)
	}
	q := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for m := 1; m < len(gSqf); m++ {
		if gSqf[m] != nil && gSqf[m].Degree() > 0 {
			q = q.Mul(gSqf[m])
		}
	}
	return q, nil
}

// computeQTraceRadicalBasis computes J_q(V), Trager's q-trace-radical (Ch.2,
// printed pp.249-251; == the q-radical here since char K = 0 > n, Thm 2.10),
// as a slice of AlgebraicFunction elements expressed via currentBasis. See
// the file header for the derivation of "radical basis = columns of
// q * M_hat^-1".
func computeQTraceRadicalBasis(currentBasis []*AlgebraicFunction, spw [][]*polynomial.PolyOverField, q *polynomial.PolyOverField, n int) ([]*AlgebraicFunction, error) {
	ext := currentBasis[0].Extension
	zero := polynomial.NewPolyOverFieldZero()

	Mq := make([][]*polynomial.PolyOverField, 2*n)
	for i := 0; i < n; i++ {
		row := make([]*polynomial.PolyOverField, n)
		copy(row, spw[i])
		Mq[i] = row
	}
	for i := 0; i < n; i++ {
		row := make([]*polynomial.PolyOverField, n)
		for j := 0; j < n; j++ {
			if i == j {
				row[j] = q
			} else {
				row[j] = zero
			}
		}
		Mq[n+i] = row
	}

	reduced, err := hermitianRowReduceOverKx(Mq)
	if err != nil {
		return nil, fmt.Errorf("computeQTraceRadicalBasis: %w", err)
	}
	for i := n; i < 2*n; i++ {
		for j := 0; j < n; j++ {
			if !reduced[i][j].IsZero() {
				return nil, fmt.Errorf("computeQTraceRadicalBasis: reduction left a nonzero entry at row %d col %d (rank-deficient M_q)", i, j)
			}
		}
	}
	Mhat := reduced[:n]

	MhatInv, err := invertPolyMatrixToRational(Mhat, n)
	if err != nil {
		return nil, fmt.Errorf("computeQTraceRadicalBasis: inverting M_hat failed: %w", err)
	}

	qRat := zPolyToRationalFunc(q)
	radicalBasis := make([]*AlgebraicFunction, n)
	for col := 0; col < n; col++ {
		elem := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		for row := 0; row < n; row++ {
			coeff := MhatInv[row][col].Mul(qRat)
			if coeff.IsZero() {
				continue
			}
			if _, ok, err := rationalFuncToKxPolynomial(coeff, currentBasis[0].Extension.BaseVar); err != nil {
				return nil, fmt.Errorf("computeQTraceRadicalBasis: radical coordinate (row %d, col %d): %w", row, col, err)
			} else if !ok {
				return nil, fmt.Errorf("computeQTraceRadicalBasis: radical coordinate (row %d, col %d) = %s is not a polynomial", row, col, coeff.String())
			}
			elem = elem.Add(currentBasis[row].Scale(coeff))
		}
		radicalBasis[col] = elem
	}
	return radicalBasis, nil
}

// computeIdealizerBasis computes Id(J_q(V)), the idealizer of the radical
// ideal (Ch.2, printed p.252, "2.2 Computing the Idealizer"). It returns the
// new basis, expressed w.r.t. currentBasis, together with the index
// polynomial k such that disc(newBasis) = disc(currentBasis) / k^2 (see the
// file header for why k = det(N_hat)/L^n rather than the literally-printed
// "transpose of M_hat^-1").
func computeIdealizerBasis(currentBasis []*AlgebraicFunction, radicalBasis []*AlgebraicFunction, n int, baseVar string) ([]*AlgebraicFunction, *polynomial.PolyOverField, error) {
	ext := currentBasis[0].Extension
	mBasis := &IntegralBasis{Elements: radicalBasis, Extension: ext, Degree: n}

	// Nij[i][j][k] = coordinate_j (w.r.t. radicalBasis) of currentBasis[k] * radicalBasis[i].
	Nij := make([][][]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		Nij[i] = make([][]*polynomial.RationalFunc, n)
		for j := 0; j < n; j++ {
			Nij[i][j] = make([]*polynomial.RationalFunc, n)
		}
		for kIdx := 0; kIdx < n; kIdx++ {
			prod := currentBasis[kIdx].Mul(radicalBasis[i])
			coords, err := getCoordinates(prod, mBasis, nil)
			if err != nil {
				return nil, nil, fmt.Errorf("computeIdealizerBasis: coordinates of w_%d*m_%d failed: %w", kIdx, i, err)
			}
			if len(coords) != n {
				return nil, nil, fmt.Errorf("computeIdealizerBasis: expected %d coordinates, got %d", n, len(coords))
			}
			for j := 0; j < n; j++ {
				Nij[i][j][kIdx] = coords[j]
			}
		}
	}

	// Only a denominator that genuinely depends on baseVar needs clearing by
	// L: a plain field-constant denominator (e.g. 1/9) is already a unit of
	// R = K[x] and would only inflate L needlessly.
	var denoms []*polynomial.PolyOverField
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			for kIdx := 0; kIdx < n; kIdx++ {
				r := Nij[i][j][kIdx]
				if r == nil || r.IsZero() || r.Den.IsOne() {
					continue
				}
				dp, err := polyMVToPolyOverField(r.Den, baseVar)
				if err != nil {
					return nil, nil, err
				}
				if dp.Degree() > 0 {
					denoms = append(denoms, dp)
				}
			}
		}
	}
	L, err := polynomial.PolyLCMList(denoms)
	if err != nil {
		return nil, nil, fmt.Errorf("computeIdealizerBasis: lcm of denominators failed: %w", err)
	}
	if L == nil {
		L = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	LRat := zPolyToRationalFunc(L)

	N := make([][]*polynomial.PolyOverField, n*n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			row := make([]*polynomial.PolyOverField, n)
			for kIdx := 0; kIdx < n; kIdx++ {
				scaled := Nij[i][j][kIdx].Mul(LRat)
				p, ok, err := rationalFuncToKxPolynomial(scaled, baseVar)
				if err != nil {
					return nil, nil, fmt.Errorf("computeIdealizerBasis: L*N conversion failed at (i=%d,j=%d,k=%d): %w", i, j, kIdx, err)
				}
				if !ok {
					return nil, nil, fmt.Errorf("computeIdealizerBasis: L*N did not clear denominators at (i=%d,j=%d,k=%d): %s", i, j, kIdx, scaled.String())
				}
				row[kIdx] = p
			}
			N[i*n+j] = row
		}
	}

	reduced, err := hermitianRowReduceOverKx(N)
	if err != nil {
		return nil, nil, fmt.Errorf("computeIdealizerBasis: %w", err)
	}
	for i := n; i < n*n; i++ {
		for j := 0; j < n; j++ {
			if !reduced[i][j].IsZero() {
				return nil, nil, fmt.Errorf("computeIdealizerBasis: reduction left a nonzero entry at row %d col %d (rank-deficient N)", i, j)
			}
		}
	}
	Nhat := reduced[:n]

	NhatInv, err := invertPolyMatrixToRational(Nhat, n)
	if err != nil {
		return nil, nil, fmt.Errorf("computeIdealizerBasis: inverting N_hat failed: %w", err)
	}

	newBasis := make([]*AlgebraicFunction, n)
	for col := 0; col < n; col++ {
		elem := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		for row := 0; row < n; row++ {
			coeff := NhatInv[row][col].Mul(LRat)
			if coeff.IsZero() {
				continue
			}
			elem = elem.Add(currentBasis[row].Scale(coeff))
		}
		newBasis[col] = elem
	}

	detNhat := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for i := 0; i < n; i++ {
		detNhat = detNhat.Mul(Nhat[i][i])
	}
	Ln := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for i := 0; i < n; i++ {
		Ln = Ln.Mul(L)
	}
	kPoly, rem, err := polynomial.PolyDivide(detNhat, Ln)
	if err != nil {
		return nil, nil, fmt.Errorf("computeIdealizerBasis: det(N_hat)/L^n division failed: %w", err)
	}
	if !rem.IsZero() {
		return nil, nil, fmt.Errorf("computeIdealizerBasis: det(N_hat)=%s not exactly divisible by L^n=%s", detNhat.String(), Ln.String())
	}

	return newBasis, kPoly, nil
}

// computeIntegralClosureTrager enlarges the R-order with basis startBasis
// (R = K[x], or its localization at x=0 when localAtZero) into its integral
// closure, following Trager's radical/idealizer loop. It replaces the
// previous per-kernel-vector heuristic in computeIntegralBasis and
// computeIntegralBasisLocalAtZero (R = local ring at 0: q is always a power
// of x there, obtained automatically from localDiscriminantAtZero reducing d
// to a pure x-power before every squarefree/gcd computation -- printed p.254:
// "In the local ring at 0 any polynomial not divisible by z is a unit").
//
// It never returns a basis it has not itself re-verified: every returned
// element is checked via elementIsIntegralByPowerTraces before this function
// returns.
func computeIntegralClosureTrager(ext *AlgebraicExtension, startBasis []*AlgebraicFunction, localAtZero bool) ([]*AlgebraicFunction, *polynomial.PolyOverField, error) {
	n := len(startBasis)
	if n == 0 {
		return nil, nil, fmt.Errorf("computeIntegralClosureTrager: empty basis")
	}
	baseVar := ext.BaseVar

	newtonSums, err := NewtonSums(ext.MinimalPoly, 2*n)
	if err != nil {
		return nil, nil, err
	}

	currentBasis := make([]*AlgebraicFunction, n)
	copy(currentBasis, startBasis)

	spw, err := traceFormPolyMatrix(currentBasis, newtonSums, n, baseVar)
	if err != nil {
		return nil, nil, err
	}
	d, err := polyMatrixDeterminant(spw, baseVar)
	if err != nil {
		return nil, nil, err
	}
	if localAtZero {
		d = localDiscriminantAtZero(d, baseVar)
	}
	k := d

	const maxIterations = 64
	seen := map[string]bool{}
	for iter := 0; ; iter++ {
		if iter >= maxIterations {
			return nil, nil, fmt.Errorf("computeIntegralClosureTrager: exceeded %d iterations without convergence", maxIterations)
		}
		sig := integralBasisSignature(currentBasis)
		if seen[sig] && iter > 0 {
			return nil, nil, fmt.Errorf("computeIntegralClosureTrager: basis cycled without discriminant descent")
		}
		seen[sig] = true

		q, err := traceRadicalModulus(d, k)
		if err != nil {
			return nil, nil, err
		}
		if q.Degree() <= 0 {
			break // V is integrally closed (Corollary 2.8, printed p.248).
		}

		spw, err = traceFormPolyMatrix(currentBasis, newtonSums, n, baseVar)
		if err != nil {
			return nil, nil, err
		}

		radicalBasis, err := computeQTraceRadicalBasis(currentBasis, spw, q, n)
		if err != nil {
			return nil, nil, err
		}

		newBasis, kPoly, err := computeIdealizerBasis(currentBasis, radicalBasis, n, baseVar)
		if err != nil {
			return nil, nil, err
		}

		if kPoly.Degree() <= 0 {
			break // idealizer did not grow V: V is already integrally closed.
		}

		k2 := kPoly.Mul(kPoly)
		dq, dr, err := polynomial.PolyDivide(d, k2)
		if err != nil {
			return nil, nil, err
		}
		if !dr.IsZero() {
			return nil, nil, fmt.Errorf("computeIntegralClosureTrager: discriminant %s not divisible by k^2 (k=%s)", d.String(), kPoly.String())
		}
		d = dq
		if localAtZero {
			d = localDiscriminantAtZero(d, baseVar)
		}
		k = kPoly
		currentBasis = newBasis
	}

	finalNewtonSums, err := NewtonSums(ext.MinimalPoly, 2*n)
	if err != nil {
		return nil, nil, err
	}
	for i, g := range currentBasis {
		ok, err := elementIsIntegralByPowerTraces(g, finalNewtonSums, n, baseVar)
		if err != nil {
			return nil, nil, fmt.Errorf("computeIntegralClosureTrager: integrality check failed for basis element %d: %w", i, err)
		}
		if !ok {
			return nil, nil, fmt.Errorf("computeIntegralClosureTrager: computed basis element %d is not integral over K[x] (refusing to return an unverified basis)", i)
		}
	}

	return currentBasis, d, nil
}
