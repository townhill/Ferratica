package curvefit

import (
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"ferratica/polynomial"
)

// fitExact solves a linear model in rational numbers. In them the normal equations A^T W A theta = A^T W y lose
// nothing. The numbers of the points are taken as the decimals they were given as.
func (m *model) fitExact() (*Result, error) {
	n, p := len(m.y), len(m.Parameters)
	atZero := map[string]string{}
	for _, name := range m.Parameters {
		atZero[name] = "0"
	}
	// The rows of [A | y - f0].
	rows := make([][]*big.Rat, n)
	weights := make([]*big.Rat, n)
	for i := range n {
		at := map[string]string{}
		numbers := m.decimals(i)
		for k, name := range m.Vars {
			v, err := decimalFraction(numbers[k])
			if err != nil {
				return nil, err
			}
			at[name] = v.RatString()
		}
		y, err := decimalFraction(numbers[len(m.Vars)])
		if err != nil {
			return nil, err
		}
		rows[i] = make([]*big.Rat, p+1)
		for j, text := range m.dfText {
			if rows[i][j], err = m.fraction(text, at, "what multiplies "+m.Parameters[j], i); err != nil {
				return nil, err
			}
		}
		for name, zero := range atZero {
			at[name] = zero
		}
		offset, err := m.fraction(m.Model, at, "the model without its parameters", i)
		if err != nil {
			return nil, err
		}
		rows[i][p] = y.Sub(y, offset)
		weights[i] = big.NewRat(1, 1)
		if m.Weights != nil {
			text := strconv.FormatFloat(m.w[i], 'g', -1, 64)
			if m.WeightDecimals != nil {
				text = m.WeightDecimals[m.kept[i]]
			}
			if weights[i], err = decimalFraction(text); err != nil {
				return nil, err
			}
		}
	}

	// The normal equations with the identity beside them, for the inverse of the matrix.
	system := make([][]*big.Rat, p)
	term := new(big.Rat)
	for j := range system {
		system[j] = make([]*big.Rat, 2*p+1)
		for k := range system[j] {
			system[j][k] = new(big.Rat)
			if k == p+1+j {
				system[j][k].SetInt64(1)
			}
		}
		for k := range p + 1 {
			for i := range n {
				term.Mul(rows[i][j], rows[i][k])
				system[j][k].Add(system[j][k], term.Mul(term, weights[i]))
			}
		}
	}
	if free := reduceRows(system, p); len(free) > 0 {
		return nil, m.undeterminedError(m.nullSpaceNames(system, free))
	}

	res := &Result{Linear: true, Method: "exact", DegreesOfFreedom: n - p, Values: make([]float64, p), ExactValues: make([]string, p)}
	sum := new(big.Rat)
	for i := range n {
		r := new(big.Rat).Set(rows[i][p])
		for j := range p {
			r.Sub(r, term.Mul(rows[i][j], system[j][p]))
		}
		sum.Add(sum, r.Mul(r, term.Mul(r, weights[i])))
	}
	digits := make([]string, p)
	for j := range p {
		res.ExactValues[j] = system[j][p].RatString()
		res.Values[j], _ = system[j][p].Float64()
		digits[j] = certainDigits(res.Values[j], roundoff*math.Abs(res.Values[j]))
	}
	res.ExactSum = sum.RatString()
	res.SumOfSquares, _ = sum.Float64()
	if math.IsInf(res.SumOfSquares, 0) || slices.ContainsFunc(res.Values, func(v float64) bool { return math.IsInf(v, 0) }) {
		return nil, declined("the solution is beyond the float64 numbers")
	}
	if total := m.squaresAroundMean(); total > 0 {
		v := 1 - res.SumOfSquares/(total*m.unit)
		res.RSquared = &v
	}
	if n > p {
		variance := new(big.Rat).Quo(sum, big.NewRat(int64(n-p), 1))
		res.Covariance, res.StandardErrors = newColumns(p, p), make([]float64, p)
		for j := range p {
			for k := range p {
				res.Covariance[j][k], _ = term.Mul(system[j][p+1+k], variance).Float64()
			}
			res.StandardErrors[j] = math.Sqrt(res.Covariance[j][j])
		}
	}
	if m.Exact {
		res.Text = polynomial.TidyDisplayString(substituteText(m.Model, m.Parameters, res.ExactValues))
	} else {
		res.Text = substituteText(m.Model, m.Parameters, digits)
	}
	return res, nil
}

// decimals are the numbers of a point as they were given.
func (m *model) decimals(i int) []string {
	if m.Decimals != nil {
		return m.Decimals[m.kept[i]]
	}
	numbers := m.Points[m.kept[i]]
	out := make([]string, len(numbers))
	for k, v := range numbers {
		out[k] = strconv.FormatFloat(v, 'g', -1, 64)
	}
	return out
}

// decimalFraction reads a decimal number exactly. A power of ten beyond the float64 numbers is declined: its
// fraction could be of any length.
func decimalFraction(text string) (*big.Rat, error) {
	if _, power, ok := strings.Cut(strings.ToLower(text), "e"); ok {
		if k, err := strconv.Atoi(power); err != nil || k < -400 || k > 400 {
			return nil, declined("the number %s is too small or too large for a calculation in rational numbers", text)
		}
	}
	v, ok := new(big.Rat).SetString(text)
	if !ok {
		return nil, inputError("%q is not a number", text)
	}
	return v, nil
}

// fraction is the value of an expression at point i, which has to be rational.
func (m *model) fraction(text string, at map[string]string, what string, i int) (*big.Rat, error) {
	value, err := polynomial.SubsArithmeticString(text, at)
	for range 2 {
		if err != nil {
			break
		}
		if v, ok := new(big.Rat).SetString(strings.ReplaceAll(value, " ", "")); ok {
			return v, nil
		}
		value, err = polynomial.SimplifyExactString(value) // sin(0), log(1)
	}
	return nil, declined("%s has no rational value at the point %s, so there is no solution in rational numbers", what, m.describe(i))
}

// reduceRows brings the first p columns to reduced row echelon form. It returns the columns without a pivot;
// the pivot rows come first, in the order of their columns.
func reduceRows(a [][]*big.Rat, p int) (free []int) {
	row, term := 0, new(big.Rat)
	for col := range p {
		pivot := -1
		for i := row; i < len(a); i++ {
			if a[i][col].Sign() != 0 {
				pivot = i
				break
			}
		}
		if pivot < 0 {
			free = append(free, col)
			continue
		}
		a[row], a[pivot] = a[pivot], a[row]
		inverse := new(big.Rat).Inv(a[row][col])
		for k := range a[row] {
			a[row][k].Mul(a[row][k], inverse)
		}
		for i := range a {
			if i == row || a[i][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(a[i][col])
			for k := range a[i] {
				a[i][k].Sub(a[i][k], term.Mul(factor, a[row][k]))
			}
		}
		row++
	}
	return free
}

// nullSpaceNames are the parameters that some vector of the null space changes: those without a pivot, and
// those whose pivot row has an entry in such a column.
func (m *model) nullSpaceNames(reduced [][]*big.Rat, free []int) []string {
	var names []string
	row := 0
	for col, name := range m.Parameters {
		if slices.Contains(free, col) {
			names = append(names, name)
			continue
		}
		if slices.ContainsFunc(free, func(k int) bool { return reduced[row][k].Sign() != 0 }) {
			names = append(names, name)
		}
		row++
	}
	return names
}
