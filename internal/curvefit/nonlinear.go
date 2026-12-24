package curvefit

import (
	"math"
	"slices"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"
)

// minimum is a point that was checked to be a minimum of the sum of squares.
type minimum struct {
	start, theta []float64
	r            []float64 // the scaled residuals
	sum          float64   // of their squares
	f            *factors
	curvature    [][]float64 // the inverse of B, see curvatureAt
	last         []float64   // the size of the last step
	iterations   int
}

const (
	settleLimit = 500 // iterations of a search that is to end in a minimum
	newtonLimit = 30
	// equalSums is the relative difference up to which two sums of squares are called equal.
	equalSums = 1e-6
)

// fitNonlinear solves a model that is not linear in its parameters. With a starting value for every
// parameter the result is the minimum that they lead to, and the search of start.go only supplies the
// alternatives; otherwise the result is the best minimum of the search.
func (m *model) fitNonlinear() (*Result, error) {
	if len(m.y) < len(m.Parameters) {
		return nil, m.undeterminedError(m.Parameters)
	}
	var best *minimum
	var others []*minimum
	second := m.secondDerivatives()
	if len(m.Start) == len(m.Parameters) {
		start := make([]float64, len(m.Parameters))
		for j, name := range m.Parameters {
			start[j] = m.Start[name]
		}
		own, failure := m.settle(start, second)
		found, _ := m.search(nil, second)
		if failure != nil {
			if len(found) > 0 {
				failure.Reason += ". Another start leads to " + m.describeParameters(found[0].theta) + ", with the sum of squares " + shortNumber(found[0].sum*m.unit)
			}
			return nil, failure
		}
		best, others = own, found
	} else {
		found, failure := m.search(m.Start, second)
		if failure != nil {
			return nil, failure
		}
		best, others = found[0], found[1:]
		if len(m.Start) > 0 {
			free, _ := m.search(nil, second)
			others = append(others, free...)
		}
	}

	res := &Result{Method: "levenberg-marquardt", Iterations: best.iterations, Start: best.start}
	if err := m.finish(res, best.theta, best.r, best.f, best.curvature, best.last); err != nil {
		return nil, err
	}
	res.Alternatives = m.alternatives(best, others)
	return res, nil
}

// alternatives are those of the others that are clearly different from best and at least as good, the best
// first.
func (m *model) alternatives(best *minimum, others []*minimum) []Alternative {
	const most = 4
	var out []Alternative
	kept := []*minimum{best}
	slices.SortStableFunc(others, func(a, b *minimum) int {
		if m.better(a.sum, b.sum) {
			return -1
		}
		if m.better(b.sum, a.sum) {
			return 1
		}
		return 0
	})
	for _, o := range others {
		if len(out) == most || m.better(best.sum, o.sum) {
			break
		}
		if slices.ContainsFunc(kept, func(k *minimum) bool { return samePlace(k.theta, o.theta) }) {
			continue
		}
		kept = append(kept, o)
		out = append(out, Alternative{Values: o.theta, SumOfSquares: o.sum * m.unit, Better: m.better(o.sum, best.sum)})
	}
	return out
}

// better says that the sum of squares a is smaller than b by more than equalSums, and by more than what the
// rounding of a perfect fit leaves.
func (m *model) better(a, b float64) bool {
	return b-a > equalSums*b && b-a > 1e-24*m.size2()
}

// size2 is the sum of the squares of the scaled values.
func (m *model) size2() float64 {
	sum := 0.0
	for i, y := range m.y {
		sum += m.row[i] * y * m.row[i] * y
	}
	return sum
}

// samePlace says that no parameter differs by more than a thousandth.
func samePlace(a, b []float64) bool {
	for j := range a {
		if math.Abs(a[j]-b[j]) > 1e-3*(math.Abs(a[j])+math.Abs(b[j])) {
			return false
		}
	}
	return true
}

// levenberg runs the Levenberg-Marquardt method from theta, which it changes, for at most limit iterations
// (Levenberg 1944; Marquardt, "An Algorithm for Least-Squares Estimation of Nonlinear Parameters", 1963). A
// step solves min |J d - r|^2 + mu |D d|^2, by orthogonalization and with D the largest lengths that
// the columns of J have had, so that the units of the parameters play no role (Moré, "The Levenberg-Marquardt
// Algorithm: Implementation and Theory", 1978). mu follows the ratio of the reduction found to the one
// predicted. bad is the point without a value at the start, or -1.
//
// It stops where the residuals are orthogonal to the columns of J to about 8 digits, or where no step
// makes the sum smaller. Neither is taken for a proof of a minimum: settle checks that.
func (m *model) levenberg(theta []float64, limit int) (sum float64, iterations, bad int) {
	n, p := len(m.y), len(theta)
	r, next := make([]float64, n), make([]float64, n)
	if bad = m.residuals(theta, r); bad >= 0 {
		return math.Inf(1), 0, bad
	}
	sum = dot(r, r)
	noise := 1e-31 * m.size2() * float64(n)
	jac := newColumns(n, p)
	largest := make([]float64, p)
	trial := make([]float64, p)
	small := newColumns(2*p, p)
	rhs := make([]float64, 2*p)
	mu, growth := 1e-3, 2.0
	for iterations < limit && sum > noise {
		if at := m.jacobian(theta, jac); at >= 0 {
			if iterations == 0 {
				bad = at
			}
			return sum, iterations, bad
		}
		iterations++
		f := orthogonalize(jac)
		for j := range p {
			if f.r[j][j] != 0 || f.scale[j] != 1 {
				largest[j] = math.Max(largest[j], f.scale[j])
			}
			rhs[j] = dot(f.q[j], r)
		}
		if g := norm(rhs[:p]); g*g <= 1e-16*sum {
			return sum, iterations, -1
		}
		for {
			for j := range p {
				clear(small[j])
				for i := range j + 1 {
					small[j][i] = f.r[i][j] * f.scale[j]
				}
				d := largest[j]
				if d == 0 {
					d = 1
				}
				small[j][p+j] = math.Sqrt(mu) * d
			}
			step := orthogonalize(small).solve(rhs)
			predicted := 0.0
			for i := range p {
				v := 0.0
				for j := i; j < p; j++ {
					v += small[j][i] * step[j]
				}
				predicted += v * (2*rhs[i] - v)
			}
			moved := false
			for j := range p {
				trial[j] = theta[j] + step[j]
				moved = moved || trial[j] != theta[j]
			}
			if !moved || math.IsNaN(predicted) {
				return sum, iterations, -1
			}
			if m.residuals(trial, next) < 0 {
				if s := dot(next, next); s < sum {
					ratio := 2*(sum-s)/predicted - 1
					mu *= math.Max(1.0/3, 1-ratio*ratio*ratio)
					mu, growth = math.Max(mu, 1e-20), 2
					copy(theta, trial)
					r, next, sum = next, r, s
					break
				}
			}
			mu *= growth
			growth *= 2
			if mu > 1e20 {
				return sum, iterations, -1
			}
		}
	}
	return sum, iterations, -1
}

// secondDerivatives gives the programs of the second derivatives of the model by the parameters, each
// built when it is first asked for. nil stands for 0, and ok is false where there is none.
func (m *model) secondDerivatives() func(j, k int) (prog *f64eval.Program, ok bool) {
	type entry struct {
		prog *f64eval.Program
		ok   bool
	}
	known := map[[2]int]entry{}
	names := append(append([]string(nil), m.Vars...), m.Parameters...)
	return func(j, k int) (*f64eval.Program, bool) {
		if m.df[j] != nil && !m.contains[j][k] || m.df[k] != nil && !m.contains[k][j] {
			return nil, true
		}
		at := [2]int{min(j, k), max(j, k)}
		e, seen := known[at]
		if !seen {
			if m.df[at[0]] != nil {
				if d, err := polynomial.DiffPartialString(m.dfText[at[0]], []string{m.Parameters[at[1]]}); err == nil {
					e.prog, err = f64eval.CompileStringWith(d.Text, names, m.Elsewhere)
					e.ok = err == nil
				}
			}
			known[at] = e
		}
		return e.prog, e.ok
	}
}

// secondsOf is the type of secondDerivatives.
type secondsOf = func(j, k int) (*f64eval.Program, bool)

// curvatureAt gives the matrix B for which the matrix of second derivatives of half the sum of squares,
// J^T J - sum r_i d2f_i, is (R D)^T B (R D) with J = Q R D. In the coordinates R D theta a step of length 1
// changes the values of the model by 1 to first order, so that the eigenvalues of B have no unit: they are 1
// for a linear model, and the point is a minimum exactly when all are positive (Bates and Watts, "Relative
// Curvature Measures of Nonlinearity", 1980, use the same coordinates). ok is false where a second derivative
// has no value.
func (m *model) curvatureAt(theta, r []float64, f *factors, second secondsOf) (b [][]float64, ok bool) {
	p := len(theta)
	s := newColumns(p, p)
	for j := range p {
		for k := range j + 1 {
			prog, known := second(j, k)
			if prog == nil && known {
				continue
			}
			for i := range m.y {
				v := math.NaN()
				if prog != nil {
					v = prog.Eval(m.at(i, theta))
				}
				if math.IsNaN(v) || math.IsInf(v, 0) {
					v = m.secondDifference(i, j, k, theta)
				}
				s[j][k] += v * m.row[i] * r[i]
			}
			s[j][k] /= f.scale[j] * f.scale[k]
			if math.IsNaN(s[j][k]) || math.IsInf(s[j][k], 0) {
				return nil, false
			}
			s[k][j] = s[j][k]
		}
	}
	inv := inverseTriangular(f.r)
	b = newColumns(p, p)
	for j := range p {
		for k := range p {
			sum := 0.0
			for a := range j + 1 {
				for c := range k + 1 {
					sum += inv[a][j] * s[a][c] * inv[c][k]
				}
			}
			b[j][k] = -sum
			if j == k {
				b[j][k]++
			}
		}
	}
	for j := range p {
		for k := range j {
			b[j][k] = (b[j][k] + b[k][j]) / 2
			b[k][j] = b[j][k]
		}
	}
	return b, true
}

// secondDifference is a second derivative of the model at point i by differences.
func (m *model) secondDifference(i, j, k int, theta []float64) float64 {
	step := func(v float64) float64 {
		if v == 0 {
			return 0x1p-12
		}
		return 0x1p-12 * math.Abs(v)
	}
	shifted := append([]float64(nil), theta...)
	if prog := m.df[j]; prog != nil {
		h := step(theta[k])
		shifted[k] = theta[k] + h
		up := prog.Eval(m.at(i, shifted))
		shifted[k] = theta[k] - h
		if v := (up - prog.Eval(m.at(i, shifted))) / (2 * h); !math.IsNaN(v) && !math.IsInf(v, 0) {
			return v
		}
	}
	hj, hk := step(theta[j]), step(theta[k])
	f := func(a, b float64) float64 {
		copy(shifted, theta)
		shifted[j] += a * hj
		shifted[k] += b * hk
		return m.f.Eval(m.at(i, shifted))
	}
	return (f(1, 1) - f(1, -1) - f(-1, 1) + f(-1, -1)) / (4 * hj * hk)
}

// settle goes from start to a minimum and checks it: first the Levenberg-Marquardt method, and then Newton's
// with the second derivatives, whose steps end at the rounding errors. The point is returned only when
//   - the points determine the parameters there (undetermined),
//   - the last Newton step is negligible, which says that the gradient is 0 to within its rounding error,
//   - every eigenvalue of B is clearly above 0.
//
// Where an eigenvalue is negative the point is a saddle, and the search goes on along its eigenvector.
func (m *model) settle(start []float64, second secondsOf) (*minimum, *Declined) {
	n, p := len(m.y), len(start)
	low := &minimum{start: slices.Clone(start), theta: slices.Clone(start), r: make([]float64, n), last: make([]float64, p)}
	fail := func(why string) *Declined {
		m.residuals(low.theta, low.r)
		d := declined("%s: the search went from %s to %s, where the sum of squares is %s, in %s", why, m.describeParameters(low.start),
			m.describeParameters(low.theta), shortNumber(dot(low.r, low.r)*m.unit), count(low.iterations, "iteration"))
		d.Start, d.End, d.Iterations = low.start, low.theta, low.iterations
		return d
	}
	size := math.Sqrt(m.size2())
	jac := newColumns(n, p)
	for range 4 { // each after leaving a saddle
		_, iterations, bad := m.levenberg(low.theta, settleLimit)
		low.iterations += iterations
		if bad >= 0 {
			d := declined("the model, or its derivative by a parameter, has no finite real value at the point %s for %s", m.describe(bad), m.describeParameters(low.theta))
			d.Start = low.start
			return nil, d
		}
		saddle := false
		previous := math.Inf(1)
		for step := 0; ; step++ {
			if m.residuals(low.theta, low.r) >= 0 || m.jacobian(low.theta, jac) >= 0 {
				return nil, fail("the model has no derivative where the search ended")
			}
			low.sum = dot(low.r, low.r)
			low.f = orthogonalize(jac)
			if names := m.undetermined(low.f, low.theta); names != nil {
				d := m.undeterminedError(names)
				d.Start, d.End, d.Iterations = low.start, low.theta, low.iterations
				d.Reason += " (at " + m.describeParameters(low.theta) + ", where the search ended)"
				return nil, d
			}
			b, ok := m.curvatureAt(low.theta, low.r, low.f, second)
			if !ok {
				return nil, fail("the second derivatives of the model have no value where the search ended")
			}
			lambda, v := symmetricEigen(b)
			sigma, _ := singularValues(low.f.r)
			least := slices.Min(sigma)
			tolerance := 1e-7 + 1e-12*math.Sqrt(low.sum)/size/(least*least)
			lowest := 0
			for k := range lambda {
				if lambda[k] < lambda[lowest] {
					lowest = k
				}
			}
			if lambda[lowest] < -tolerance {
				saddle = m.leaveSaddle(low, v[lowest])
				if !saddle {
					return nil, fail("the search did not settle")
				}
				break
			}
			if lambda[lowest] <= tolerance {
				return nil, fail("the search did not settle: the sum of squares is flat in some direction where it ended")
			}
			low.curvature = inverseFromEigen(lambda, v)

			// The Newton step, D^-1 R^-1 B^-1 Q^T r.
			g := make([]float64, p)
			for j := range p {
				g[j] = dot(low.f.q[j], low.r)
			}
			natural := make([]float64, p)
			for j := range p {
				natural[j] = dot(low.curvature[j], g)
			}
			length := norm(natural)
			change, _ := backSubstitute(low.f.r, natural)
			small := length <= 1e-8*size
			for j := range p {
				change[j] /= low.f.scale[j]
				low.last[j] = math.Abs(change[j])
				small = small && low.last[j] <= 1e-6*math.Max(math.Abs(low.theta[j]), size/low.f.scale[j])
			}
			if small && (length == 0 || length >= previous/2) {
				return low, nil
			}
			if step == newtonLimit || length >= previous && step > 3 {
				break
			}
			previous = length
			next, nextR := slices.Clone(low.theta), make([]float64, n)
			for j := range p {
				next[j] += change[j]
			}
			if m.residuals(next, nextR) >= 0 || dot(nextR, nextR) > low.sum*(1+1e-3)+1e-24*size*size {
				break
			}
			low.theta = next
			low.iterations++
		}
		if !saddle {
			break
		}
	}
	return nil, fail("the search did not settle")
}

// leaveSaddle moves along a direction in which the sum of squares has a maximum, to where it is smaller.
func (m *model) leaveSaddle(low *minimum, direction []float64) bool {
	along, ok := backSubstitute(low.f.r, direction)
	if !ok {
		return false
	}
	r := make([]float64, len(m.y))
	for length := math.Sqrt(low.sum); length > 1e-6*math.Sqrt(low.sum); length /= 4 {
		for _, sign := range []float64{1, -1} {
			next := slices.Clone(low.theta)
			for j := range next {
				next[j] += sign * length * along[j] / low.f.scale[j]
			}
			if m.residuals(next, r) < 0 && dot(r, r) < low.sum {
				low.theta = next
				return true
			}
		}
	}
	return false
}

func inverseFromEigen(lambda []float64, v [][]float64) [][]float64 {
	p := len(lambda)
	inv := newColumns(p, p)
	for j := range p {
		for k := range p {
			for l := range p {
				inv[j][k] += v[l][j] * v[l][k] / lambda[l]
			}
		}
	}
	return inv
}
