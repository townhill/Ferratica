package odesolve

import (
	"math"
	"math/cmplx"
)

// lu is the factorization of a matrix by elimination with partial pivoting.
type lu[T float64 | complex128] struct {
	n     int
	a     []T
	pivot []int
}

func newLU[T float64 | complex128](n int) *lu[T] {
	return &lu[T]{n: n, a: make([]T, n*n), pivot: make([]int, n)}
}

func modulus[T float64 | complex128](v T) float64 {
	switch v := any(v).(type) {
	case float64:
		return math.Abs(v)
	case complex128:
		return cmplx.Abs(v)
	}
	return 0
}

// factor reports false for a matrix that is singular or has an entry that is not finite.
func (m *lu[T]) factor(entry func(i, j int) T) bool {
	n, a := m.n, m.a
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			a[i*n+j] = entry(i, j)
		}
	}
	for c := 0; c < n; c++ {
		best, size := c, 0.0
		for r := c; r < n; r++ {
			if v := modulus(a[r*n+c]); v > size || math.IsNaN(v) {
				best, size = r, v
			}
		}
		if size == 0 || math.IsNaN(size) || math.IsInf(size, 0) {
			return false
		}
		m.pivot[c] = best
		if best != c {
			for j := 0; j < n; j++ {
				a[c*n+j], a[best*n+j] = a[best*n+j], a[c*n+j]
			}
		}
		top := a[c*n+c+1 : (c+1)*n]
		for r := c + 1; r < n; r++ {
			q := a[r*n+c]
			if q == 0 {
				continue
			}
			q /= a[c*n+c]
			a[r*n+c] = q
			row := a[r*n+c+1 : (r+1)*n]
			for j, v := range top {
				row[j] -= q * v
			}
		}
	}
	return true
}

// solve replaces b by the solution x of M x = b.
func (m *lu[T]) solve(b []T) {
	n, a := m.n, m.a
	for c := 0; c < n; c++ {
		b[c], b[m.pivot[c]] = b[m.pivot[c]], b[c]
	}
	for i := 1; i < n; i++ {
		for j := 0; j < i; j++ {
			b[i] -= a[i*n+j] * b[j]
		}
	}
	for i := n - 1; i >= 0; i-- {
		for j := i + 1; j < n; j++ {
			b[i] -= a[i*n+j] * b[j]
		}
		b[i] /= a[i*n+i]
	}
}

// solveTransposed replaces b by the solution x of x M = b.
func (m *lu[T]) solveTransposed(b []T) {
	n, a := m.n, m.a
	for i := 0; i < n; i++ {
		for j := 0; j < i; j++ {
			b[i] -= a[j*n+i] * b[j]
		}
		b[i] /= a[i*n+i]
	}
	for i := n - 1; i >= 0; i-- {
		for j := i + 1; j < n; j++ {
			b[i] -= a[j*n+i] * b[j]
		}
	}
	for c := n - 1; c >= 0; c-- {
		b[c], b[m.pivot[c]] = b[m.pivot[c]], b[c]
	}
}

// inverseNorm estimates the norm of the inverse, the largest sum of the absolute values in a column, from
// below: Hager's method, which looks for the column by at most five steps uphill.
func inverseNorm(m *lu[float64]) float64 {
	n := m.n
	x := make([]float64, n)
	for i := range x {
		x[i] = 1 / float64(n)
	}
	best := 0.0
	for try := 0; try < 5; try++ {
		m.solve(x)
		sum := 0.0
		for i, v := range x {
			sum += math.Abs(v)
			x[i] = math.Copysign(1, v)
		}
		if math.IsNaN(sum) {
			return math.Inf(1)
		}
		if sum <= best {
			break
		}
		best = sum
		m.solveTransposed(x)
		at := 0
		for i, v := range x {
			if math.Abs(v) > math.Abs(x[at]) {
				at = i
			}
		}
		clear(x)
		x[at] = 1
	}
	return best
}
