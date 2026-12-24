package odesolve

import (
	"math"
	"math/cmplx"
)

// The implicit method Radau IIA of order 5 with three stages (Hairer, Wanner, section IV.8).
//
// A step solves Z = h (A x I) F(Z) for the three vectors Z_i = Y_i - y by a simplified Newton iteration. In the
// variables W = (T^-1 x I) Z, where T^-1 A^-1 T has the real eigenvalue of A^-1 and the block of the
// complex pair on its diagonal, one iteration is a real and a complex linear system of the size of y.

var radauC = [3]float64{(4 - math.Sqrt(6)) / 10, (4 + math.Sqrt(6)) / 10, 1}

// radauA is the tableau. Its last row holds the weights.
var radauA = func() [3][3]float64 {
	r := math.Sqrt(6)
	return [3][3]float64{
		{(88 - 7*r) / 360, (296 - 169*r) / 1800, (-2 + 3*r) / 225},
		{(296 + 169*r) / 1800, (88 + 7*r) / 360, (-2 - 3*r) / 225},
		{(16 - r) / 36, (16 + r) / 36, 1. / 9},
	}
}()

// radauReal and radauComplex are the eigenvalues of A^-1, the second that of positive imaginary part.
var (
	radauReal    = 3 + math.Cbrt(9) - math.Cbrt(3)
	radauComplex = complex(3+(math.Cbrt(3)-math.Cbrt(9))/2, (math.Pow(3, 5./6)+math.Pow(3, 7./6))/2)
)

// radauE are the weights of Z / h in the error estimate.
var radauE = [3]float64{(-13 - 7*math.Sqrt(6)) / 3, (-13 + 7*math.Sqrt(6)) / 3, -1. / 3}

// radauT has the real eigenvector of A^-1 and the real and the imaginary part of the complex one as its
// columns, and radauTI is its inverse.
var radauT, radauTI = func() (t, inverse [3][3]float64) {
	inverseA := invert3(radauA)
	eigenvector := func(value complex128) [3]complex128 {
		// The cross product of two rows of A^-1 - value is orthogonal to both.
		var m [3][3]complex128
		for i := range m {
			for j := range m {
				m[i][j] = complex(inverseA[i][j], 0)
			}
			m[i][i] -= value
		}
		a, b := m[0], m[1]
		v := [3]complex128{a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0]}
		for i := range v[:2] {
			v[i] /= v[2]
		}
		v[2] = 1
		return v
	}
	first, second := eigenvector(complex(radauReal, 0)), eigenvector(radauComplex)
	for i := range t {
		t[i] = [3]float64{real(first[i]), real(second[i]), imag(second[i])}
	}
	return t, invert3(t)
}()

func invert3(m [3][3]float64) (out [3][3]float64) {
	minor := func(i, j int) float64 {
		a, b, c, d := (i+1)%3, (i+2)%3, (j+1)%3, (j+2)%3
		return m[a][c]*m[b][d] - m[a][d]*m[b][c]
	}
	det := m[0][0]*minor(0, 0) + m[0][1]*minor(0, 1) + m[0][2]*minor(0, 2)
	for i := range out {
		for j := range out {
			out[i][j] = minor(j, i) / det
		}
	}
	return out
}

// radauStride is the number of vectors kept of a step: y at its start, and the Z_i.
const radauStride = 4

// radauInterpolate is the polynomial of degree 3 through the start and the three stages of a step.
func radauInterpolate(r []float64, theta float64, y []float64) {
	n := len(y)
	var weight [3]float64
	for i, ci := range radauC {
		weight[i] = theta / ci
		for j, cj := range radauC {
			if j != i {
				weight[i] *= (theta - cj) / (ci - cj)
			}
		}
	}
	for i := range y {
		y[i] = r[i] + weight[0]*r[n+i] + weight[1]*r[2*n+i] + weight[2]*r[3*n+i]
	}
}

const radauIterations = 6 // of Newton's method in a step

func (g *integration) radau(p *Path) {
	n := g.N
	vector := func() []float64 { return make([]float64, n) }
	y, y1, f, e, e1, dReal := vector(), vector(), vector(), vector(), vector(), vector()
	copy(y, p.y0)
	var z, w, fz, dw [3][]float64
	for i := range z {
		z[i], w[i], fz[i], dw[i] = vector(), vector(), vector(), vector()
	}
	dComplex := make([]complex128, n)
	jacobian := make([]float64, n*n)
	realMatrix, complexMatrix := newLU[float64](n), newLU[complex128](n)
	stop := math.Max(10*epsilon/g.tolerance, math.Min(0.03, math.Sqrt(g.tolerance)))

	for _, seg := range g.segments {
		t := seg.from
		g.F(seg.inside(t), y, f)
		if !allFinite(f) {
			p.Stop = &Stop{Kind: NotReal}
			return
		}
		h := g.firstStep(seg, y, f, 4)
		fresh, factored := false, 0.0 // the Jacobian is that of this point; the step that the matrices are for
		first, rejected, noValue := true, false, false
		oldStep, oldError := 0.0, 0.0
		for t != seg.to {
			rest := math.Abs(seg.to - t)
			last := h*1.01 >= rest
			if last {
				h = rest
			}
			if !(h >= g.shortest(t)) && !(last && !rejected) {
				p.Stop = &Stop{Kind: Unknown}
				if noValue {
					p.Stop.Kind = NotReal
				}
				return
			}
			if g.enough(p) {
				p.Stop = &Stop{Kind: TooManySteps}
				return
			}
			dh := g.direction * h
			end := t + dh
			if last {
				end = seg.to
			}
			if first {
				g.partialDerivatives(seg.inside(t), seg, y, f, jacobian)
				fresh = true
			}
			if factored != dh {
				if !realMatrix.factor(func(i, j int) float64 { return diagonal(i, j, radauReal/dh) - jacobian[i*n+j] }) ||
					!complexMatrix.factor(func(i, j int) complex128 {
						return diagonal(i, j, cmplx.Conj(radauComplex)/complex(dh, 0)) - complex(jacobian[i*n+j], 0)
					}) {
					h, rejected, factored = h/2, true, 0
					continue
				}
				factored = dh
			}
			// The iteration starts from the polynomial of the last step, continued.
			for s := range z {
				if first || len(p.ends) == 0 {
					clear(z[s])
					continue
				}
				from := p.from
				if k := len(p.ends); k > 1 {
					from = p.ends[k-2]
				}
				radauInterpolate(p.data[len(p.data)-p.stride():], (t+radauC[s]*dh-from)/(t-from), z[s])
				for i := range y {
					z[s][i] -= y[i]
				}
			}
			for s := range w {
				for i := range y {
					w[s][i] = radauTI[s][0]*z[0][i] + radauTI[s][1]*z[1][i] + radauTI[s][2]*z[2][i]
				}
			}
			converged, finite, iterations, rate, oldNorm := false, true, 0, 0.0, 0.0
			for iterations < radauIterations && !converged {
				for s := range z {
					for i := range y {
						e1[i] = y[i] + z[s][i]
					}
					at := t + radauC[s]*dh
					if s == 2 {
						at = end
					}
					g.F(seg.inside(at), e1, fz[s])
					finite = finite && allFinite(fz[s])
				}
				if !finite {
					break
				}
				lambda := cmplx.Conj(radauComplex) / complex(dh, 0)
				for i := range y {
					a := radauTI[0][0]*fz[0][i] + radauTI[0][1]*fz[1][i] + radauTI[0][2]*fz[2][i]
					b := radauTI[1][0]*fz[0][i] + radauTI[1][1]*fz[1][i] + radauTI[1][2]*fz[2][i]
					c := radauTI[2][0]*fz[0][i] + radauTI[2][1]*fz[1][i] + radauTI[2][2]*fz[2][i]
					dReal[i] = a - radauReal/dh*w[0][i]
					dComplex[i] = complex(b, c) - lambda*complex(w[1][i], w[2][i])
				}
				realMatrix.solve(dReal)
				complexMatrix.solve(dComplex)
				norm := 0.0
				for i := range y {
					dw[0][i], dw[1][i], dw[2][i] = dReal[i], real(dComplex[i]), imag(dComplex[i])
				}
				for s := range dw {
					norm = math.Max(norm, g.norm(dw[s], y, y))
				}
				iterations++
				if iterations > 1 {
					rate = norm / oldNorm
					if !(rate < 1) || math.Pow(rate, float64(radauIterations-iterations))/(1-rate)*norm > stop {
						break
					}
				}
				oldNorm = norm
				for i := range y {
					for s := range w {
						w[s][i] += dw[s][i]
					}
					for s := range z {
						z[s][i] = radauT[s][0]*w[0][i] + radauT[s][1]*w[1][i] + radauT[s][2]*w[2][i]
					}
				}
				converged = norm == 0 || iterations > 1 && rate/(1-rate)*norm < stop
			}
			if !converged {
				if finite && !fresh {
					g.partialDerivatives(seg.inside(t), seg, y, f, jacobian)
					fresh, factored = true, 0
					continue
				}
				h, rejected, noValue = h/2, true, !finite
				continue
			}
			for i := range y {
				y1[i] = y[i] + z[2][i]
				dReal[i] = (radauE[0]*z[0][i] + radauE[1]*z[1][i] + radauE[2]*z[2][i]) / dh
				e[i] = f[i] + dReal[i]
			}
			realMatrix.solve(e)
			err := g.norm(e, y, y1)
			if err > 1 && (first || rejected) {
				for i := range y {
					e1[i] = y[i] + e[i]
				}
				g.F(seg.inside(t), e1, e)
				for i := range y {
					e[i] += dReal[i]
				}
				realMatrix.solve(e)
				err = g.norm(e, y, y1)
			}
			if math.IsNaN(err) || math.IsInf(err, 0) || !allFinite(y1) {
				h, rejected, noValue = h/4, true, true
				continue
			}
			factor := math.Pow(math.Max(err, 1e-10), -0.25)
			if oldError > 0 {
				factor = math.Min(factor, factor*h/oldStep*math.Pow(oldError/math.Max(err, 1e-10), 0.25))
			}
			factor *= 0.9 * (2*radauIterations + 1) / float64(2*radauIterations+iterations)
			if err > 1 {
				h, rejected, noValue = h*math.Max(0.2, factor), true, false
				continue
			}
			g.F(seg.inside(end), y1, e1)
			if !allFinite(e1) {
				h, rejected, noValue = h/4, true, true
				continue
			}
			p.data = append(p.step(end, y1), y...)
			for s := range z {
				p.data = append(p.data, z[s]...)
			}
			t = end
			y, y1 = y1, y
			f, e1 = e1, f
			oldStep, oldError = h, math.Max(err, 1e-10)
			fresh = false
			if iterations > 2 && rate > 1e-3 {
				g.partialDerivatives(seg.inside(t), seg, y, f, jacobian)
				fresh, factored = true, 0
			}
			if factor = math.Min(10, factor); rejected {
				factor = math.Min(1, factor)
			}
			if fresh || factor < 1 || factor > 1.2 {
				h = math.Min(h*factor, g.longest)
			}
			first, rejected, noValue = false, false, false
		}
	}
}

func diagonal[T float64 | complex128](i, j int, v T) T {
	if i == j {
		return v
	}
	return 0
}

// partialDerivatives writes the Jacobian at (t, y), where f is f(t, y). An entry that the system does not have
// is a difference, and 0 where f has no value on either side: the Newton iteration, which only needs an
// approximation, then converges more slowly or not at all.
func (g *integration) partialDerivatives(t float64, seg segment, y, f, J []float64) {
	n := g.N
	missing := true
	if g.Jacobian != nil {
		g.Jacobian(t, y, J)
		missing = !allFinite(J[:n*n])
	}
	if !missing {
		return
	}
	moved, value := append([]float64(nil), y...), make([]float64, n)
	for j := range y {
		size := math.Sqrt(epsilon * math.Max(1e-5, math.Abs(y[j])))
		for _, step := range []float64{size, -size} {
			moved[j] = y[j] + step
			g.F(t, moved, value)
			if allFinite(value) {
				break
			}
		}
		for i := range value {
			if v := J[i*n+j]; g.Jacobian != nil && !math.IsNaN(v) && !math.IsInf(v, 0) {
				continue
			}
			J[i*n+j] = 0
			if d := (value[i] - f[i]) / (moved[j] - y[j]); !math.IsNaN(d) && !math.IsInf(d, 0) {
				J[i*n+j] = d
			}
		}
		moved[j] = y[j]
	}
}
