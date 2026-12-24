package odesolve

import (
	"math"
	"math/cmplx"
	"testing"
)

// tree is a rooted tree, for the order conditions of Runge-Kutta methods (Hairer, Nørsett, Wanner, section II.2).
type tree []tree

func (t tree) order() int {
	n := 1
	for _, c := range t {
		n += c.order()
	}
	return n
}

func (t tree) density() float64 {
	d := float64(t.order())
	for _, c := range t {
		d *= c.density()
	}
	return d
}

// weights is the elementary weight of each stage: the product over the branches of the sums of a_ij times theirs.
func (t tree) weights(a [][]float64) []float64 {
	out := make([]float64, len(a))
	for i := range out {
		out[i] = 1
	}
	for _, c := range t {
		inner := c.weights(a)
		for i := range out {
			sum := 0.0
			for j, v := range a[i] {
				sum += v * inner[j]
			}
			out[i] *= sum
		}
	}
	return out
}

// treesUpTo lists the rooted trees of every order up to n, by order.
func treesUpTo(n int) [][]tree {
	byOrder := make([][]tree, n+1)
	var all []tree // of smaller order, in a fixed sequence
	for order := 1; order <= n; order++ {
		var build func(rest, from int, branches tree)
		build = func(rest, from int, branches tree) {
			if rest == 0 {
				byOrder[order] = append(byOrder[order], append(tree(nil), branches...))
				return
			}
			for k := from; k < len(all); k++ {
				if o := all[k].order(); o <= rest {
					build(rest-o, k, append(branches[:len(branches):len(branches)], all[k]))
				}
			}
		}
		build(order-1, 0, nil)
		all = append(all, byOrder[order]...)
	}
	return byOrder
}

// checkOrder checks that the weights b, for the fraction theta of a step, have the order given and not a higher one.
func checkOrder(t *testing.T, name string, a [][]float64, b []float64, theta float64, order int) {
	t.Helper()
	trees := treesUpTo(order + 1)
	for o := 1; o <= order+1; o++ {
		largest := 0.0
		for _, one := range trees[o] {
			sum := 0.0
			for i, w := range one.weights(a) {
				sum += b[i] * w
			}
			largest = math.Max(largest, math.Abs(sum-math.Pow(theta, float64(o))/one.density()))
		}
		if o <= order && largest > 1e-14 {
			t.Errorf("%s at %g: a condition of order %d fails by %g", name, theta, o, largest)
		}
		if o > order && largest < 1e-6 {
			t.Errorf("%s at %g has order %d, want %d", name, theta, o, order)
		}
	}
}

func TestTreesCounted(t *testing.T) {
	for o, want := range []int{0, 1, 1, 2, 4, 9, 20} {
		if got := len(treesUpTo(6)[o]); got != want {
			t.Errorf("%d trees of order %d, want %d", got, o, want)
		}
	}
}

func TestDopriOrder(t *testing.T) {
	a := make([][]float64, 7)
	for i := range a {
		a[i] = append(append([]float64(nil), dopriA[i][:]...), 0)
		sum := 0.0
		for _, v := range a[i] {
			sum += v
		}
		if math.Abs(sum-dopriC[i]) > 1e-15 {
			t.Errorf("row %d of the tableau adds to %g, not %g", i, sum, dopriC[i])
		}
	}
	embedded := make([]float64, 7)
	for i := range embedded {
		embedded[i] = a[6][i] - dopriE[i]
	}
	checkOrder(t, "the method", a, a[6], 1, 5)
	checkOrder(t, "the embedded method", a, embedded, 1, 4)
	for _, theta := range []float64{0.1, 0.35, 0.5, 0.8} {
		weights := make([]float64, 7)
		for j := range weights {
			var k [7][]float64
			for i := range k {
				k[i] = []float64{0}
			}
			k[j][0] = 1
			y := []float64{0}
			dopriInterpolate(dopriRecord(nil, []float64{0}, []float64{a[6][j]}, &k, 1), theta, y)
			weights[j] = y[0]
		}
		checkOrder(t, "the interpolant", a, weights, theta, 4)
	}
}

func TestRadauOrder(t *testing.T) {
	a := make([][]float64, 3)
	for i := range a {
		a[i] = radauA[i][:]
	}
	checkOrder(t, "the method", a, a[2], 1, 5)
	// The interpolant takes on the stages, and is of degree 3: exact for y' = 1, t and t^2.
	for _, theta := range []float64{0.1, 0.5, 0.9} {
		for degree := 1; degree <= 3; degree++ {
			record := []float64{0}
			for _, c := range radauC {
				record = append(record, math.Pow(c, float64(degree)))
			}
			y := []float64{0}
			if radauInterpolate(record, theta, y); math.Abs(y[0]-math.Pow(theta, float64(degree))) > 1e-14 {
				t.Errorf("t^%d at %g is %g", degree, theta, y[0])
			}
		}
	}
	// The error estimate is a multiple of h f(y) + sum E_i Z_i with Z = h A F. It vanishes for a solution of
	// degree 3.
	for degree, want := range []float64{-1, 0, 0} {
		sum := 0.0
		for j := range radauC {
			for i := range radauC {
				sum += radauE[i] * radauA[i][j] * math.Pow(radauC[j], float64(degree))
			}
		}
		if math.Abs(sum-want) > 1e-14 {
			t.Errorf("the error estimate for t^%d: %g, want %g", degree, sum, want)
		}
	}
}

func TestRadauTransformation(t *testing.T) {
	inverse := invert3(radauA)
	var product [3][3]float64
	for i := range product {
		for j := range product {
			for k := range product {
				for l := range product {
					product[i][j] += radauTI[i][k] * inverse[k][l] * radauT[l][j]
				}
			}
		}
	}
	re, im := real(radauComplex), imag(radauComplex)
	want := [3][3]float64{{radauReal, 0, 0}, {0, re, im}, {0, -im, re}}
	for i := range want {
		for j := range want {
			if math.Abs(product[i][j]-want[i][j]) > 1e-13 {
				t.Errorf("T^-1 A^-1 T [%d][%d] = %g, want %g", i, j, product[i][j], want[i][j])
			}
		}
	}
}

func TestLinearSystems(t *testing.T) {
	rows := [][]complex128{{0, 2, 1i}, {1, 1, 1}, {3, 2 - 1i, 0}}
	m := newLU[complex128](3)
	if !m.factor(func(i, j int) complex128 { return rows[i][j] }) {
		t.Fatal("singular")
	}
	x := []complex128{1, 2i, -3}
	b, c := make([]complex128, 3), make([]complex128, 3)
	for i := range rows {
		for j := range rows {
			b[i] += rows[i][j] * x[j]
			c[j] += rows[i][j] * x[i]
		}
	}
	m.solve(b)
	m.solveTransposed(c)
	for i := range x {
		if cmplx.Abs(b[i]-x[i]) > 1e-14 || cmplx.Abs(c[i]-x[i]) > 1e-14 {
			t.Errorf("entry %d: %v and %v, want %v", i, b[i], c[i], x[i])
		}
	}
	hilbert := newLU[float64](5)
	hilbert.factor(func(i, j int) float64 { return 1 / float64(i+j+1) })
	if got := inverseNorm(hilbert); math.Abs(got-413280) > 1 {
		t.Errorf("the norm of the inverse of the Hilbert matrix: %g, want 413280", got)
	}
}
