package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/cmplx"
	"slices"
	"strings"
)

// The eigenvalues of a general square matrix in double precision: reduction to Hessenberg form by Householder
// reflections, then the QR iteration with Wilkinson's shift in complex arithmetic, by Givens rotations.

// eigenMaxSweeps bounds the QR steps for one eigenvalue.
const eigenMaxSweeps = 300

// complexEigenvalues are the eigenvalues, largest real part first, and the number of QR steps.
func complexEigenvalues(A [][]complex128) ([]complex128, int, error) {
	n := len(A)
	H := make([][]complex128, n)
	isReal := true
	for i := range A {
		H[i] = slices.Clone(A[i])
		for _, z := range A[i] {
			isReal = isReal && imag(z) == 0
		}
	}
	balanceMatrix(H)
	reduceToHessenberg(H)
	norm := frobenius(H)
	values := make([]complex128, n)
	steps := 0
	for high, tries := n-1, 0; high >= 0; {
		low := high
		for low > 0 {
			size := cmplx.Abs(H[low-1][low-1]) + cmplx.Abs(H[low][low])
			if size == 0 {
				size = norm
			}
			if cmplx.Abs(H[low][low-1]) <= 0x1p-53*size {
				H[low][low-1] = 0
				break
			}
			low--
		}
		if low == high {
			values[high] = H[high][high]
			high, tries = high-1, 0
			continue
		}
		if tries++; tries > eigenMaxSweeps {
			return nil, steps, errors.New("the QR iteration did not converge")
		}
		steps++
		shift := wilkinsonShift(H[high-1][high-1], H[high-1][high], H[high][high-1], H[high][high])
		if tries%10 == 0 { // an exceptional shift gets out of a cycle
			shift = H[high][high] + complex(cmplx.Abs(H[high][high-1]), 0)
		}
		qrStep(H, low, high, shift)
	}
	if isReal {
		pairConjugates(values, norm)
	}
	slices.SortStableFunc(values, func(a, b complex128) int {
		if math.Abs(real(a)-real(b)) > 1e-12*norm {
			if real(a) > real(b) {
				return -1
			}
			return 1
		}
		switch {
		case imag(a) > imag(b):
			return -1
		case imag(a) < imag(b):
			return 1
		}
		return 0
	})
	return values, steps, nil
}

// balanceMatrix scales rows and columns by powers of 2, a similarity without rounding, so that their sizes agree.
func balanceMatrix(H [][]complex128) {
	for changed, round := true, 0; changed && round < 100; round++ {
		changed = false
		for i := range H {
			row, column := 0.0, 0.0
			for j := range H {
				if j != i {
					row += cmplx.Abs(H[i][j])
					column += cmplx.Abs(H[j][i])
				}
			}
			if row == 0 || column == 0 {
				continue
			}
			_, exponent := math.Frexp(math.Sqrt(row / column))
			f := math.Ldexp(1, exponent-1)
			if f == 1 || column*f+row/f >= 0.95*(row+column) {
				continue
			}
			changed = true
			for j := range H {
				H[i][j] *= complex(1/f, 0)
			}
			for j := range H {
				H[j][i] *= complex(f, 0)
			}
		}
	}
}

func reduceToHessenberg(H [][]complex128) {
	n := len(H)
	for k := 0; k < n-2; k++ {
		size := 0.0
		for i := k + 1; i < n; i++ {
			size = math.Hypot(size, cmplx.Abs(H[i][k]))
		}
		if size == 0 {
			continue
		}
		v := make([]complex128, n)
		for i := k + 1; i < n; i++ {
			v[i] = H[i][k]
		}
		phase := complex(1, 0)
		if v[k+1] != 0 {
			phase = v[k+1] / complex(cmplx.Abs(v[k+1]), 0)
		}
		v[k+1] += phase * complex(size, 0)
		length := 0.0
		for i := k + 1; i < n; i++ {
			length = math.Hypot(length, cmplx.Abs(v[i]))
		}
		for i := k + 1; i < n; i++ {
			v[i] /= complex(length, 0)
		}
		for j := range n { // H = (1 - 2vv*)H
			var s complex128
			for i := k + 1; i < n; i++ {
				s += cmplx.Conj(v[i]) * H[i][j]
			}
			for i := k + 1; i < n; i++ {
				H[i][j] -= 2 * v[i] * s
			}
		}
		for i := range n { // H = H(1 - 2vv*)
			var s complex128
			for j := k + 1; j < n; j++ {
				s += H[i][j] * v[j]
			}
			for j := k + 1; j < n; j++ {
				H[i][j] -= 2 * s * cmplx.Conj(v[j])
			}
		}
		for i := k + 2; i < n; i++ {
			H[i][k] = 0
		}
	}
}

// wilkinsonShift is the eigenvalue of [[a,b],[c,d]] that is nearer to d.
func wilkinsonShift(a, b, c, d complex128) complex128 {
	half := (a - d) / 2
	root := cmplx.Sqrt(half*half + b*c)
	if real(cmplx.Conj(half)*root) < 0 {
		root = -root
	}
	if half+root == 0 {
		return d
	}
	return d - b*c/(half+root)
}

// qrStep replaces the block from low to high of H by RQ + shift, for its factorization H - shift = QR.
func qrStep(H [][]complex128, low, high int, shift complex128) {
	n := len(H)
	for i := low; i <= high; i++ {
		H[i][i] -= shift
	}
	cs, sn := make([]float64, high-low), make([]complex128, high-low)
	for k := low; k < high; k++ {
		a, b := H[k][k], H[k+1][k]
		r := math.Hypot(cmplx.Abs(a), cmplx.Abs(b))
		c, s := 1.0, complex128(0)
		if r != 0 {
			phase := complex(1, 0)
			if a != 0 {
				phase = a / complex(cmplx.Abs(a), 0)
			}
			c, s = cmplx.Abs(a)/r, phase*cmplx.Conj(b)/complex(r, 0)
		}
		cs[k-low], sn[k-low] = c, s
		for j := k; j < n; j++ {
			x, y := H[k][j], H[k+1][j]
			H[k][j] = complex(c, 0)*x + s*y
			H[k+1][j] = -cmplx.Conj(s)*x + complex(c, 0)*y
		}
	}
	for k := low; k < high; k++ {
		c, s := cs[k-low], sn[k-low]
		for i := 0; i <= min(k+1, high); i++ {
			x, y := H[i][k], H[i][k+1]
			H[i][k] = complex(c, 0)*x + cmplx.Conj(s)*y
			H[i][k+1] = -s*x + complex(c, 0)*y
		}
	}
	for i := low; i <= high; i++ {
		H[i][i] += shift
	}
}

// pairConjugates makes the values of a real matrix real or conjugate in pairs, within rounding.
func pairConjugates(values []complex128, norm float64) {
	used := make([]bool, len(values))
	for i, z := range values {
		if used[i] {
			continue
		}
		best, distance := i, 2*math.Abs(imag(z))
		for j := i + 1; j < len(values); j++ {
			if d := cmplx.Abs(values[j] - cmplx.Conj(z)); !used[j] && d < distance {
				best, distance = j, d
			}
		}
		used[i], used[best] = true, true
		if best == i {
			if math.Abs(imag(z)) <= 1e-7*norm {
				values[i] = complex(real(z), 0)
			}
			continue
		}
		middle := (z + cmplx.Conj(values[best])) / 2
		values[i], values[best] = middle, cmplx.Conj(middle)
	}
}

func frobenius(A [][]complex128) float64 {
	size := 0.0
	for _, row := range A {
		for _, z := range row {
			size = math.Hypot(size, cmplx.Abs(z))
		}
	}
	return size
}

// eigenResidual is |A*v - z*v|/|A| for a unit vector v found by inverse iteration.
func eigenResidual(A [][]complex128, z complex128) float64 {
	n, norm := len(A), frobenius(A)
	if norm == 0 {
		return cmplx.Abs(z)
	}
	M := make([][]complex128, n)
	order := make([]int, n)
	for i := range M {
		M[i], order[i] = slices.Clone(A[i]), i
		M[i][i] -= z
	}
	for k := range n { // LU with pivoting; a pivot of 0 becomes one of the size of the rounding
		best := k
		for i := k + 1; i < n; i++ {
			if cmplx.Abs(M[i][k]) > cmplx.Abs(M[best][k]) {
				best = i
			}
		}
		M[k], M[best], order[k], order[best] = M[best], M[k], order[best], order[k]
		if cmplx.Abs(M[k][k]) < 0x1p-53*norm {
			M[k][k] = complex(0x1p-53*norm, 0)
		}
		for i := k + 1; i < n; i++ {
			M[i][k] /= M[k][k]
			for j := k + 1; j < n; j++ {
				M[i][j] -= M[i][k] * M[k][j]
			}
		}
	}
	v := make([]complex128, n)
	for i := range v {
		v[i] = complex(1/math.Sqrt(float64(n)), 0.1*float64(i%3))
	}
	residual := math.Inf(1)
	for range 4 {
		w := make([]complex128, n)
		for i := range w {
			w[i] = v[order[i]]
			for j := range i {
				w[i] -= M[i][j] * w[j]
			}
		}
		for i := n - 1; i >= 0; i-- {
			for j := i + 1; j < n; j++ {
				w[i] -= M[i][j] * w[j]
			}
			w[i] /= M[i][i]
		}
		size := 0.0
		for _, x := range w {
			size = math.Hypot(size, cmplx.Abs(x))
		}
		if size == 0 || math.IsInf(size, 0) || math.IsNaN(size) {
			break
		}
		for i := range w {
			w[i] /= complex(size, 0)
		}
		v = w
		r := 0.0
		for i := range A {
			sum := -z * v[i]
			for j := range A {
				sum += A[i][j] * v[j]
			}
			r = math.Hypot(r, cmplx.Abs(sum))
		}
		residual = math.Min(residual, r/norm)
	}
	return residual
}

// generalEigenvaluesText is the text of qr_eigenvalues for a matrix that is not symmetric.
func generalEigenvaluesText(A [][]float64, decimalPlaces int) (string, error) {
	M := make([][]complex128, len(A))
	for i, row := range A {
		for _, x := range row {
			M[i] = append(M[i], complex(x, 0))
		}
	}
	values, steps, err := complexEigenvalues(M)
	if err != nil {
		return "", err
	}
	parts := make([]string, len(values))
	for i, z := range values {
		parts[i] = formatEigenFloat(real(z), decimalPlaces)
		if imag(z) != 0 {
			sign := "+"
			if imag(z) < 0 {
				sign = "-"
			}
			parts[i] += fmt.Sprintf(" %s %s*i", sign, formatEigenFloat(math.Abs(imag(z)), decimalPlaces))
		}
	}
	return fmt.Sprintf("{eigenvalues = [%s], iterations = %d}", strings.Join(parts, ", "), steps), nil
}
