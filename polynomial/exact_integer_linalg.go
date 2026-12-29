package polynomial

import (
	"math/big"
)

// Linear algebra over Q by fraction-free elimination on integers (Bareiss 1968; Modern Computer Algebra, Sec. 5.5 and
// Ex. 5.26). Row i is multiplied by the common denominator of its entries. Every entry after k pivots is, up to sign, a
// minor of order k or k+1 of that integer matrix, so the division by the previous pivot is exact and Hadamard's
// inequality bounds the entries.

// ratConstants are the entries of A as numbers, or ok = false when one of them holds a symbol.
func ratConstants(A [][]*RationalFunc) (Q [][]*big.Rat, ok bool) {
	Q = make([][]*big.Rat, len(A))
	for i, row := range A {
		Q[i] = make([]*big.Rat, len(row))
		for j, a := range row {
			if Q[i][j], ok = ratConstant(a); !ok {
				return nil, false
			}
		}
	}
	return Q, true
}

func ratConstant(a *RationalFunc) (*big.Rat, bool) {
	if a == nil || a.IsZero() {
		return new(big.Rat), true
	}
	num, ok := polyMVRationalConstant(a.Num)
	if !ok {
		return nil, false
	}
	den, ok := polyMVRationalConstant(a.Den)
	if !ok || den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}

// intMatrix is Q with the rows multiplied by integers, and the product of those.
func intMatrix(Q [][]*big.Rat) (M [][]*big.Int, factor *big.Int) {
	factor = big.NewInt(1)
	M = make([][]*big.Int, len(Q))
	for i, row := range Q {
		den, gcd := big.NewInt(1), new(big.Int)
		for _, q := range row {
			gcd.GCD(nil, nil, den, q.Denom())
			den = new(big.Int).Mul(den, new(big.Int).Quo(q.Denom(), gcd))
		}
		M[i] = make([]*big.Int, len(row))
		for j, q := range row {
			M[i][j] = new(big.Int).Mul(q.Num(), new(big.Int).Quo(den, q.Denom()))
		}
		factor.Mul(factor, den)
	}
	return M, factor
}

// smallestPivot is the row from r on with the smallest entry that is not 0 in column c, or -1.
func smallestPivot(M [][]*big.Int, r, c int) int {
	best := -1
	for i := r; i < len(M); i++ {
		if M[i][c].Sign() != 0 && (best < 0 || M[i][c].CmpAbs(M[best][c]) < 0) {
			best = i
		}
	}
	return best
}

// eliminate replaces row[from:] by (pivot*row - f*top)/previous.
func eliminate(row, top []*big.Int, pivot, f, previous *big.Int, from int) {
	var a, b big.Int
	for j := from; j < len(row); j++ {
		if row[j].Sign() == 0 && (top[j].Sign() == 0 || f.Sign() == 0) {
			continue
		}
		a.Mul(pivot, row[j])
		b.Mul(f, top[j])
		a.Sub(&a, &b)
		row[j] = new(big.Int).Quo(&a, previous)
	}
}

// ratDet is the determinant of a square matrix of numbers.
func ratDet(Q [][]*big.Rat) *big.Rat {
	M, factor := intMatrix(Q)
	n, sign, previous := len(M), 1, big.NewInt(1)
	for k := 0; k < n; k++ {
		best := smallestPivot(M, k, k)
		if best < 0 {
			return new(big.Rat)
		}
		if best != k {
			M[k], M[best] = M[best], M[k]
			sign = -sign
		}
		for i := k + 1; i < n; i++ {
			eliminate(M[i], M[k], M[k][k], M[i][k], previous, k+1)
		}
		previous = M[k][k]
	}
	det := new(big.Rat).SetFrac(previous, factor)
	if sign < 0 {
		det.Neg(det)
	}
	return det
}

// ratRREF is the reduced row echelon form of Q and its pivot columns.
func ratRREF(Q [][]*big.Rat) (R [][]*big.Rat, pivots []int) {
	M, _ := intMatrix(Q)
	rows, cols, r, previous := len(M), len(Q[0]), 0, big.NewInt(1)
	for c := 0; c < cols && r < rows; c++ {
		best := smallestPivot(M, r, c)
		if best < 0 {
			continue
		}
		M[r], M[best] = M[best], M[r]
		pivot := M[r][c]
		for i := range M {
			if i != r {
				// The rows above keep their own pivot column at the common value: from the first column on.
				eliminate(M[i], M[r], pivot, M[i][c], previous, 0)
			}
		}
		previous = pivot
		pivots = append(pivots, c)
		r++
	}
	R = make([][]*big.Rat, rows)
	for i := range R {
		R[i] = make([]*big.Rat, cols)
		for j := range R[i] {
			if i < r {
				R[i][j] = new(big.Rat).SetFrac(M[i][j], previous)
			} else {
				R[i][j] = new(big.Rat)
			}
		}
	}
	return R, pivots
}

// ratIsReduction checks Q = C*R exactly, for the pivot columns C of Q and the rows of R that are not 0. So the rows of
// Q are combinations of those of R, and the two span the same space, since the pivot columns are independent.
func ratIsReduction(Q, R [][]*big.Rat, pivots []int) bool {
	if len(pivots) == 0 {
		for _, row := range Q {
			for _, q := range row {
				if q.Sign() != 0 {
					return false
				}
			}
		}
		return true
	}
	C := make([][]*big.Rat, len(Q))
	for i, row := range Q {
		for _, j := range pivots {
			C[i] = append(C[i], row[j])
		}
	}
	return ratProductIs(C, R[:len(pivots)], Q)
}

// ratInverse is the inverse of Q with its determinant; ok is false for a singular matrix.
func ratInverse(Q [][]*big.Rat) (inverse [][]*big.Rat, det *big.Rat, ok bool) {
	n := len(Q)
	augmented := make([][]*big.Rat, n)
	for i := range Q {
		augmented[i] = append(append([]*big.Rat(nil), Q[i]...), make([]*big.Rat, n)...)
		for j := range n {
			augmented[i][n+j] = new(big.Rat)
		}
		augmented[i][n+i].SetInt64(1)
	}
	R, pivots := ratRREF(augmented)
	if len(pivots) < n || pivots[n-1] != n-1 {
		return nil, new(big.Rat), false
	}
	inverse = make([][]*big.Rat, n)
	for i := range R {
		inverse[i] = R[i][n:]
	}
	return inverse, ratDet(Q), true
}

// ratProductIs checks A*B = C exactly, on integers: rows of A and columns of B are cleared of denominators.
func ratProductIs(A, B, C [][]*big.Rat) bool {
	left, _ := intMatrix(A)
	columns := make([][]*big.Rat, len(B[0]))
	for j := range columns {
		columns[j] = make([]*big.Rat, len(B))
		for i := range B {
			columns[j][i] = B[i][j]
		}
	}
	right, _ := intMatrix(columns)
	for i := range A {
		for j := range columns {
			sum, term := new(big.Int), new(big.Int)
			for k := range B {
				if left[i][k].Sign() != 0 && right[j][k].Sign() != 0 {
					sum.Add(sum, term.Mul(left[i][k], right[j][k]))
				}
			}
			// sum = scale(i)*scale(j)*C[i][j], with the scales read off entries of A and B.
			want := new(big.Rat).Mul(C[i][j], new(big.Rat).Mul(rowScale(left[i], A[i]), rowScale(right[j], columns[j])))
			if want.Cmp(new(big.Rat).SetInt(sum)) != 0 {
				return false
			}
		}
	}
	return true
}

// rowScale is the number the row was multiplied by; 1 for a row of zeros.
func rowScale(scaled []*big.Int, row []*big.Rat) *big.Rat {
	for k, q := range row {
		if q.Sign() != 0 {
			return new(big.Rat).Quo(new(big.Rat).SetInt(scaled[k]), q)
		}
	}
	return big.NewRat(1, 1)
}

// ratCharpoly are the coefficients of det(x*I - Q), lowest degree first, by the recursion of exFaddeev on integers:
// for D*Q integral the coefficient of x^k is that of det(x*I - D*Q) over D^(n-k).
func ratCharpoly(Q [][]*big.Rat) []*big.Rat {
	n := len(Q)
	den, gcd := big.NewInt(1), new(big.Int)
	for _, row := range Q {
		for _, q := range row {
			gcd.GCD(nil, nil, den, q.Denom())
			den = new(big.Int).Mul(den, new(big.Int).Quo(q.Denom(), gcd))
		}
	}
	A, M := make([][]*big.Int, n), make([][]*big.Int, n)
	for i := range A {
		A[i], M[i] = make([]*big.Int, n), make([]*big.Int, n)
		for j, q := range Q[i] {
			A[i][j] = new(big.Int).Mul(q.Num(), new(big.Int).Quo(den, q.Denom()))
			M[i][j] = new(big.Int)
		}
		M[i][i].SetInt64(1)
	}
	coefficients := make([]*big.Rat, n+1)
	coefficients[n] = big.NewRat(1, 1)
	power, term := big.NewInt(1), new(big.Int)
	for k := 1; k <= n; k++ {
		next, trace := make([][]*big.Int, n), new(big.Int)
		for i := range next {
			next[i] = make([]*big.Int, n)
			for j := range next[i] {
				sum := new(big.Int)
				for l := range n {
					if A[i][l].Sign() != 0 && M[l][j].Sign() != 0 {
						sum.Add(sum, term.Mul(A[i][l], M[l][j]))
					}
				}
				next[i][j] = sum
			}
			trace.Add(trace, next[i][i])
		}
		c := new(big.Int).Quo(trace.Neg(trace), big.NewInt(int64(k))) // exact
		power.Mul(power, den)
		coefficients[n-k] = new(big.Rat).SetFrac(c, power)
		for i := range next {
			next[i][i].Add(next[i][i], c)
		}
		M = next
	}
	return coefficients
}
