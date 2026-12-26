package globalopt

import "math"

// matrix is a square matrix, row by row.
type matrix struct {
	n int
	a []float64
}

func newMatrix(n int) matrix { return matrix{n, make([]float64, n*n)} }

func (m matrix) at(i, j int) float64     { return m.a[i*m.n+j] }
func (m matrix) set(i, j int, x float64) { m.a[i*m.n+j] = x }
func (m matrix) add(i, j int, x float64) { m.a[i*m.n+j] += x }

func (m matrix) largest() float64 {
	most := 0.0
	for _, x := range m.a {
		most = math.Max(most, math.Abs(x))
	}
	return most
}

// cholesky is the lower triangular L with L*L' = m + shift, false when that is not positive definite in floating point.
func (m matrix) cholesky(shift float64) (matrix, bool) {
	n := m.n
	l := newMatrix(n)
	for i := range n {
		for j := range i + 1 {
			sum := m.at(i, j)
			if i == j {
				sum += shift
			}
			for k := range j {
				sum -= l.at(i, k) * l.at(j, k)
			}
			if i == j {
				if !(sum > 0) || math.IsInf(sum, 1) {
					return l, false
				}
				l.set(i, i, math.Sqrt(sum))
				continue
			}
			l.set(i, j, sum/l.at(j, j))
		}
	}
	return l, true
}

// solveCholesky solves L*L'*x = b.
func (l matrix) solveCholesky(b []float64) []float64 {
	n := l.n
	x := append([]float64(nil), b...)
	for i := range n {
		for k := range i {
			x[i] -= l.at(i, k) * x[k]
		}
		x[i] /= l.at(i, i)
	}
	for i := n - 1; i >= 0; i-- {
		for k := i + 1; k < n; k++ {
			x[i] -= l.at(k, i) * x[k]
		}
		x[i] /= l.at(i, i)
	}
	return x
}

// solve solves m*x = b by elimination with pivots. m and b are changed.
func (m matrix) solve(b []float64) ([]float64, bool) {
	n := m.n
	for c := range n {
		best := c
		for r := c + 1; r < n; r++ {
			if math.Abs(m.at(r, c)) > math.Abs(m.at(best, c)) {
				best = r
			}
		}
		pivot := m.at(best, c)
		if pivot == 0 || pivot-pivot != 0 {
			return nil, false
		}
		if best != c {
			for k := range n {
				x, y := m.at(c, k), m.at(best, k)
				m.set(c, k, y)
				m.set(best, k, x)
			}
			b[c], b[best] = b[best], b[c]
		}
		for r := c + 1; r < n; r++ {
			f := m.at(r, c) / pivot
			if f == 0 {
				continue
			}
			for k := c; k < n; k++ {
				m.add(r, k, -f*m.at(c, k))
			}
			b[r] -= f * b[c]
		}
	}
	x := make([]float64, n)
	for i := n - 1; i >= 0; i-- {
		sum := b[i]
		for k := i + 1; k < n; k++ {
			sum -= m.at(i, k) * x[k]
		}
		x[i] = sum / m.at(i, i)
		if x[i]-x[i] != 0 {
			return nil, false
		}
	}
	return x, true
}

// smallestEigenvalue is about the smallest eigenvalue of a symmetric matrix, by the rotations of Jacobi.
func (m matrix) smallestEigenvalue() float64 {
	n := m.n
	a := matrix{n, append([]float64(nil), m.a...)}
	for range 40 {
		off := 0.0
		for i := range n {
			for j := range i {
				off = math.Max(off, math.Abs(a.at(i, j)))
			}
		}
		if off <= 1e-15*a.largest() {
			break
		}
		for p := range n {
			for q := p + 1; q < n; q++ {
				if a.at(p, q) == 0 {
					continue
				}
				theta := (a.at(q, q) - a.at(p, p)) / (2 * a.at(p, q))
				t := 1 / (math.Abs(theta) + math.Hypot(theta, 1))
				if theta < 0 {
					t = -t
				}
				c := 1 / math.Hypot(t, 1)
				s := t * c
				for k := range n {
					x, y := a.at(k, p), a.at(k, q)
					a.set(k, p, c*x-s*y)
					a.set(k, q, s*x+c*y)
				}
				for k := range n {
					x, y := a.at(p, k), a.at(q, k)
					a.set(p, k, c*x-s*y)
					a.set(q, k, s*x+c*y)
				}
			}
		}
	}
	least := math.Inf(1)
	for i := range n {
		least = math.Min(least, a.at(i, i))
	}
	return least
}

// certifiedBelow is a number that is proved to be no more than any eigenvalue of m, -Inf when none is found.
//
// THE PROOF. When the Cholesky decomposition of a symmetric A in floating point runs to its end, L*L' = A + E with
// |E(i,j)| <= g*sqrt(A(i,i)*A(j,j)), g = (n+1)*u/(1-2*(n+1)*u) for the unit roundoff u, because row i of L has the square sum
// A(i,i) up to that factor. So A + E is positive definite and the least eigenvalue of A is above -n*g*max A(i,i). The
// margin here is more than ten times that, which also pays for the rounding in A = m - bound.
func (m matrix) certifiedBelow() float64 {
	size := m.largest()
	if size-size != 0 {
		return math.Inf(-1)
	}
	if size == 0 {
		return 0
	}
	n := float64(m.n)
	margin := 40 * (n + 1) * (n + 1) * 0x1p-53 * size
	guess := m.smallestEigenvalue() - margin
	for range 6 {
		if _, ok := m.cholesky(-guess); ok {
			return guess - margin
		}
		guess -= 10 * margin
	}
	return math.Inf(-1)
}
