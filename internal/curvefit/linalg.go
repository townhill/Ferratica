package curvefit

import "math"

// Dense linear algebra for a tall matrix with few columns, one per parameter. A matrix is stored by columns.

const roundoff = 0x1p-53

// dot is the inner product with the rounding errors of its products and sums added back (the compensated
// product of Ogita, Rump and Oishi, "Accurate Sum and Dot Product", 2005): as good as one computed with
// twice the digits and rounded. The gradient at a minimum is a sum of large terms that cancel.
func dot(a, b []float64) float64 {
	sum, lost := 0.0, 0.0
	for i, x := range a {
		p := x * b[i]
		lost += math.FMA(x, b[i], -p)
		s := sum + p
		t := s - sum
		lost += (sum - (s - t)) + (p - t)
		sum = s
	}
	return sum + lost
}

// norm is the length of a. Squares beyond the float64 numbers, or below the normal ones, are avoided.
func norm(a []float64) float64 {
	s := 0.0
	for _, x := range a {
		s += x * x
	}
	if s > 0x1p-900 && s < 0x1p1000 {
		return math.Sqrt(s)
	}
	most := 0.0
	for _, x := range a {
		most = math.Max(most, math.Abs(x))
	}
	if most == 0 || math.IsInf(most, 0) || math.IsNaN(most) {
		return most
	}
	s = 0
	for _, x := range a {
		s += x / most * (x / most)
	}
	return most * math.Sqrt(s)
}

func newColumns(rows, cols int) [][]float64 {
	all := make([]float64, rows*cols)
	out := make([][]float64, cols)
	for j := range out {
		out[j] = all[j*rows : (j+1)*rows : (j+1)*rows]
	}
	return out
}

func cloneColumns(a [][]float64) [][]float64 {
	if len(a) == 0 {
		return nil
	}
	out := newColumns(len(a[0]), len(a))
	for j := range a {
		copy(out[j], a[j])
	}
	return out
}

// factors is a = q r diag(scale), where scale holds the lengths of the columns of a (1 for a column of
// zeros), the columns of q are orthonormal, or zero where a column depends on those before it, and r is
// upper triangular, r[i][j] in row i and column j.
type factors struct {
	q     [][]float64
	r     [][]float64
	scale []float64
}

// orthogonalize factors a by the Gram-Schmidt process, each column orthogonalized twice, which leaves the
// columns of q orthogonal to working precision however nearly dependent those of a are (Björck, "Numerical
// Methods for Least Squares Problems", 1996, section 2.4.5). It never forms the products of the normal
// equations, whose condition is the square of that of a. a is not changed.
func orthogonalize(a [][]float64) *factors {
	p := len(a)
	f := &factors{q: cloneColumns(a), r: newColumns(p, p), scale: make([]float64, p)}
	for j, v := range f.q {
		f.scale[j] = norm(v)
		if f.scale[j] == 0 {
			f.scale[j] = 1
			continue
		}
		for i := range v {
			v[i] /= f.scale[j]
		}
		for range 2 {
			for k := range j {
				c := 0.0
				for i, x := range f.q[k] {
					c += x * v[i]
				}
				f.r[k][j] += c
				for i, x := range f.q[k] {
					v[i] -= c * x
				}
			}
		}
		rest := norm(v)
		f.r[j][j] = rest
		for i := range v {
			if rest <= float64(p)*4*roundoff {
				v[i] = 0 // what is left is rounding error
			} else {
				v[i] /= rest
			}
		}
	}
	return f
}

// backSubstitute solves r x = b for an upper triangular r. ok is false for a zero on the diagonal.
func backSubstitute(r [][]float64, b []float64) (x []float64, ok bool) {
	x = append([]float64(nil), b...)
	for i := len(x) - 1; i >= 0; i-- {
		for j := i + 1; j < len(x); j++ {
			x[i] -= r[i][j] * x[j]
		}
		if r[i][i] == 0 {
			return nil, false
		}
		x[i] /= r[i][i]
	}
	return x, true
}

// inverseTriangular is the inverse of an upper triangular r with no zero on the diagonal.
func inverseTriangular(r [][]float64) [][]float64 {
	p := len(r)
	inv := newColumns(p, p) // by rows, as r
	unit := make([]float64, p)
	for j := range p {
		clear(unit)
		unit[j] = 1
		col, _ := backSubstitute(r, unit)
		for i := range p {
			inv[i][j] = col[i]
		}
	}
	return inv
}

// singularValues are those of the square matrix r (by rows), in no order, with the right singular vectors as
// the columns v[k], by the one-sided Jacobi method, which finds small singular values to high relative
// accuracy (Golub and Van Loan, "Matrix Computations", section on Jacobi SVD procedures).
func singularValues(r [][]float64) (sigma []float64, v [][]float64) {
	p := len(r)
	a := newColumns(p, p)
	v = newColumns(p, p)
	for i := range p {
		v[i][i] = 1
		for j := range p {
			a[j][i] = r[i][j]
		}
	}
	for range 60 {
		turned := false
		for j := range p {
			for k := j + 1; k < p; k++ {
				ajj, akk, ajk := dot(a[j], a[j]), dot(a[k], a[k]), dot(a[j], a[k])
				if ajk == 0 || math.Abs(ajk) <= 4*roundoff*math.Sqrt(ajj*akk) {
					continue
				}
				turned = true
				c, s := jacobiRotation(ajj, akk, ajk)
				rotate(a[j], a[k], c, s)
				rotate(v[j], v[k], c, s)
			}
		}
		if !turned {
			break
		}
	}
	sigma = make([]float64, p)
	for j := range p {
		sigma[j] = norm(a[j])
	}
	return sigma, v
}

// jacobiRotation is the rotation that makes the symmetric matrix [[ajj, ajk], [ajk, akk]] diagonal.
func jacobiRotation(ajj, akk, ajk float64) (c, s float64) {
	zeta := (akk - ajj) / (2 * ajk)
	t := 1 / (math.Abs(zeta) + math.Hypot(1, zeta))
	if zeta < 0 {
		t = -t
	}
	c = 1 / math.Hypot(1, t)
	return c, c * t
}

func rotate(x, y []float64, c, s float64) {
	for i := range x {
		x[i], y[i] = c*x[i]-s*y[i], s*x[i]+c*y[i]
	}
}

// symmetricEigen gives the eigenvalues of a symmetric matrix and its eigenvectors v[k], by Jacobi's method.
func symmetricEigen(m [][]float64) (lambda []float64, v [][]float64) {
	p := len(m)
	a, v := cloneColumns(m), newColumns(p, p)
	for i := range p {
		v[i][i] = 1
	}
	for range 60 {
		off, all := 0.0, 0.0
		for j := range p {
			for k := range p {
				all += a[j][k] * a[j][k]
				if j != k {
					off += a[j][k] * a[j][k]
				}
			}
		}
		if off <= roundoff*roundoff*all {
			break
		}
		for j := range p {
			for k := j + 1; k < p; k++ {
				if a[j][k] == 0 {
					continue
				}
				c, s := jacobiRotation(a[j][j], a[k][k], a[j][k])
				rotate(a[j], a[k], c, s)
				for _, col := range a {
					col[j], col[k] = c*col[j]-s*col[k], s*col[j]+c*col[k]
				}
				rotate(v[j], v[k], c, s)
			}
		}
	}
	lambda = make([]float64, p)
	for i := range p {
		lambda[i] = a[i][i]
	}
	return lambda, v
}
