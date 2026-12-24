package curvefit

import (
	"fmt"
	"math"
	"slices"
)

// fitLinear solves a model that is linear in its parameters: f = f0(x) + sum theta_j phi_j(x). With the
// matrix A of the phi_j at the points, factored as A = Q R D, the solution is D^-1 R^-1 Q^T (y - f0). The
// same step is then repeated from the solution, with the residuals of the model itself, until it changes
// nothing: this is iterative refinement, and it also takes f0 into account without having to know it.
func (m *model) fitLinear() (*Result, error) {
	theta := make([]float64, len(m.Parameters))
	r := make([]float64, len(m.y))
	bad := m.residuals(theta, r)
	if bad >= 0 { // the model may be written with a parameter in a denominator that cancels
		for j := range theta {
			theta[j] = 1
		}
		bad = m.residuals(theta, r)
	}
	jac := newColumns(len(m.y), len(theta))
	if bad < 0 {
		bad = m.jacobian(theta, jac)
	}
	if bad >= 0 {
		return nil, declined("the model has no finite real value at the point %s", m.describe(bad))
	}
	f := orthogonalize(jac)
	if names := m.undetermined(f, theta); names != nil {
		// Rounding errors can hide what the points determine: x^6 for x from 1970 to 1990.
		if res, err := m.fitExact(); err == nil {
			return res, nil
		}
		return nil, m.undeterminedError(names)
	}
	previous := math.Inf(1)
	for range 10 {
		step := f.solve(r)
		size := 0.0
		for j, d := range step {
			theta[j] += d
			size += math.Abs(d * f.scale[j])
		}
		if bad := m.residuals(theta, r); bad >= 0 {
			return nil, declined("the values of the model are beyond the float64 numbers at the point %s", m.describe(bad))
		}
		if size == 0 || size > previous/2 {
			break
		}
		previous = size
	}
	res := &Result{Linear: true, Method: "qr"}
	identity := newColumns(len(theta), len(theta))
	for j := range theta {
		identity[j][j] = 1
	}
	return res, m.finish(res, theta, r, f, identity, make([]float64, len(theta)))
}

// solve is the least-squares solution of a x = b.
func (f *factors) solve(b []float64) []float64 {
	c := make([]float64, len(f.q))
	for j, q := range f.q {
		c[j] = dot(q, b)
	}
	x, _ := backSubstitute(f.r, c)
	for j := range x {
		x[j] /= f.scale[j]
	}
	return x
}

// determinacyMargin is how far the smallest singular value has to be above the error of the matrix.
const determinacyMargin = 8

// undetermined names the parameters that the points do not determine, or nil. They are those in the null
// space of the matrix of derivatives: they can be changed together without a change of the model at any
// point. The columns are scaled to length 1, and a singular value counts as 0 when it is within the rounding
// errors of the matrix, which cannot then be told from one with that singular value 0.
func (m *model) undetermined(f *factors, theta []float64) []string {
	sigma, v := singularValues(f.r)
	tolerance := determinacyMargin * math.Max(m.jacobianError(f, theta), float64(len(theta))*roundoff)
	involved := make([]float64, len(theta))
	for k, s := range sigma {
		if s <= tolerance {
			for j := range theta {
				involved[j] = math.Max(involved[j], math.Abs(v[k][j]))
			}
		}
	}
	var names []string
	for j, weight := range involved {
		if weight > 1e-3 {
			names = append(names, m.Parameters[j])
		}
	}
	return names
}

func (m *model) undeterminedError(names []string) *Declined {
	switch {
	case len(m.y) < len(m.Parameters):
		return declined("the points do not determine %s: %s cannot determine %s", nameList(names), count(len(m.y), "point"), count(len(m.Parameters), "parameter"))
	case len(names) == 1:
		return declined("the points do not determine %s: the derivative of the model by %s is 0 at every point", names[0], names[0])
	}
	return declined("the points do not determine %s: they can be changed together without a change of the model at any point", nameList(names))
}

func count(n int, what string) string {
	if n == 1 {
		return "1 " + what
	}
	return fmt.Sprintf("%d %ss", n, what)
}

// jacobianError bounds the Frobenius norm of the rounding errors of the scaled matrix of derivatives.
func (m *model) jacobianError(f *factors, theta []float64) float64 {
	sum := 0.0
	for j := range theta {
		for i := range m.y {
			e := m.derivativeError(i, j, theta) * m.row[i] / f.scale[j]
			sum += e * e
		}
	}
	return math.Sqrt(sum)
}

// argumentErrors are those of the arguments at a point: a number of a point is a decimal rounded to float64,
// and the parameters are what they are.
func (m *model) argumentErrors(i int) []float64 {
	errs := make([]float64, len(m.args))
	for k, x := range m.x[i] {
		if x != math.Trunc(x) || math.Abs(x) > 1<<53 {
			errs[k] = roundoff * math.Abs(x)
		}
	}
	return errs
}

func (m *model) derivativeError(i, j int, theta []float64) float64 {
	if m.df[j] != nil {
		if v, e := m.df[j].EvalWithError(m.at(i, theta), m.argumentErrors(i)); !math.IsNaN(v) && !math.IsInf(v, 0) {
			return e
		}
	}
	_, e := m.difference(i, j, theta)
	return e
}

// finish fills the parts of the result that follow from the solution theta with the scaled residuals r and
// the factors f of the matrix of derivatives A. curvature is the inverse of B where the matrix of second
// derivatives of S/2 is A^T A - (what the second derivatives of the model add) = D R^T B R D; it is the
// identity for a linear model. last is what the solution may still change by itself.
func (m *model) finish(res *Result, theta, r []float64, f *factors, curvature [][]float64, last []float64) error {
	res.Values = theta
	n, p := len(m.y), len(theta)
	sum := dot(r, r)
	res.SumOfSquares = sum * m.unit
	if math.IsInf(res.SumOfSquares, 0) {
		return declined("the sum of squares is beyond the float64 numbers")
	}
	if total := m.squaresAroundMean(); total > 0 {
		v := 1 - sum/total
		res.RSquared = &v
	}

	inv := inverseTriangular(f.r) // by rows
	res.DegreesOfFreedom = n - p
	if n > p {
		variance := sum / float64(n-p)
		res.Covariance = newColumns(p, p)
		res.StandardErrors = make([]float64, p)
		for j := range p {
			for k := range j + 1 {
				res.Covariance[j][k] = dot(inv[j], inv[k])*variance/f.scale[j]/f.scale[k] + 0 // no -0
				res.Covariance[k][j] = res.Covariance[j][k]
			}
			res.StandardErrors[j] = math.Sqrt(res.Covariance[j][j])
		}
	}
	for _, list := range append([][]float64{theta, res.StandardErrors}, res.Covariance...) {
		if slices.ContainsFunc(list, func(v float64) bool { return math.IsNaN(v) || math.IsInf(v, 0) }) {
			return declined("the parameters or their covariances are beyond the float64 numbers")
		}
	}

	// The solution is where A^T r = 0. An error dr of the residuals and dA of the matrix move it by
	// D^-1 R^-1 B^-1 (Q^T dr + R^-T D^-1 dA^T r).
	first := newColumns(p, p) // R^-1 B^-1, by rows
	for j := range p {
		for k := range p {
			first[j][k] = dot(inv[j], curvature[k])
		}
	}
	errR := make([]float64, n)
	errG := make([]float64, p) // of D^-1 A^T r
	for i := range n {
		_, e := m.f.EvalWithError(m.at(i, theta), m.argumentErrors(i))
		errR[i] = m.row[i]*(e+roundoff*math.Abs(m.y[i])) + 2*roundoff*math.Abs(r[i])
		for k := range p {
			errG[k] += m.derivativeError(i, k, theta) * m.row[i] * math.Abs(r[i]) / f.scale[k]
		}
	}
	length := math.Sqrt(sum)
	texts := make([]string, p)
	for j := range p {
		bound := 0.0
		for i := range n {
			c := 0.0
			for k := range p {
				c += first[j][k] * f.q[k][i]
			}
			bound += math.Abs(c) * errR[i]
		}
		for k := range p {
			bound += math.Abs(dot(first[j], inv[k])) * errG[k]
			bound += math.Abs(first[j][k]) * 4 * float64(p) * roundoff * length // the columns of Q
		}
		bound = bound/f.scale[j] + math.Abs(last[j]) + roundoff*math.Abs(theta[j])
		texts[j] = certainDigits(theta[j], bound)
	}
	res.Text = substituteText(m.Model, m.Parameters, texts)
	return nil
}

// squaresAroundMean is the weighted sum of the squares of the values less their mean, scaled as the residuals
// are, and 0 when all values are equal.
func (m *model) squaresAroundMean() float64 {
	if slices.Min(m.y) == slices.Max(m.y) {
		return 0
	}
	weights, mean := 0.0, 0.0
	for i, w := range m.w {
		weights += w
		mean += (m.y[i] - mean) * w / weights
	}
	sum := 0.0
	for i, y := range m.y {
		d := m.row[i] * (y - mean)
		sum += d * d
	}
	return sum
}
