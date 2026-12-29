package polynomial

import (
	"errors"
	"fmt"
	"math/big"

	"ferratica/ast"
)

// The second half of the check of a general solution. dsolveCheckSolution puts it into the equation, which
// C1*f + C2*f passes as well as C1*f + C2*g. A solution y(x; C1, ..., Cn) of an equation of order n is general
// only when its constants are independent, that is when the initial data (y, y', ..., y^(n-1)) at a point can be
// varied in every direction: the matrix
//
//	J_kj = d/dCj y^(k)(x), k = 0..n-1,
//
// has rank n. For a linear equation y = y_0 + sum C_j*y_j it is the Wronskian matrix of y_1, ..., y_n
// (E. A. Coddington, N. Levinson, Theory of Ordinary Differential Equations (1955), Ch. 3 sec. 6, p. 83).
//
// The rank is found from values with independenceDigits digits. A rank of n at one point is enough, since the
// determinant is analytic: it is not the zero function then. A smaller rank at every point where the matrix
// has a value refuses the solution.

const (
	independenceDigits = 50
	independencePrec   = 256
	// independenceZero is the size, against the largest entry, under which a pivot counts as 0.
	independenceZero = 1e-32
)

// errDependentConstants is wrapped by the error for a solution that is not general.
var errDependentConstants = errors.New("the constants are not independent")

// bigComplex is a number of the elimination.
type bigComplex struct{ re, im *big.Float }

func newBigFloat() *big.Float { return new(big.Float).SetPrec(independencePrec) }

func (a bigComplex) norm() *big.Float {
	return newBigFloat().Add(newBigFloat().Mul(a.re, a.re), newBigFloat().Mul(a.im, a.im))
}

func (a bigComplex) mul(b bigComplex) bigComplex {
	return bigComplex{
		newBigFloat().Sub(newBigFloat().Mul(a.re, b.re), newBigFloat().Mul(a.im, b.im)),
		newBigFloat().Add(newBigFloat().Mul(a.re, b.im), newBigFloat().Mul(a.im, b.re)),
	}
}

func (a bigComplex) sub(b bigComplex) bigComplex {
	return bigComplex{newBigFloat().Sub(a.re, b.re), newBigFloat().Sub(a.im, b.im)}
}

func (a bigComplex) quo(b bigComplex) bigComplex {
	n := b.norm()
	c := a.mul(bigComplex{b.re, newBigFloat().Neg(b.im)})
	return bigComplex{newBigFloat().Quo(c.re, n), newBigFloat().Quo(c.im, n)}
}

// digitsComplexValue is the value of text at the point when that many digits of it are certain.
func digitsComplexValue(text, variable string, point map[string]complex128, digits int) (bigComplex, bool) {
	ev, err := NewDigitsEvaluator(text, variable)
	if err != nil {
		return bigComplex{}, false
	}
	at := make(map[string]Coordinate, len(point))
	for name, z := range point {
		c, err := FloatCoordinate(z)
		if err != nil {
			return bigComplex{}, false
		}
		at[name] = c
	}
	v := ev.Eval(at, digits)
	if v.Kind != ValueFound || v.Digits < digits {
		return bigComplex{}, false
	}
	re, _, err1 := big.ParseFloat(v.Re, 10, independencePrec, big.ToNearestEven)
	im, _, err2 := big.ParseFloat(v.Im, 10, independencePrec, big.ToNearestEven)
	return bigComplex{re, im}, err1 == nil && err2 == nil
}

// dsolveDigitsValue is the value of text at the point: with independenceDigits digits from the digits
// evaluator, which knows every function dsolve writes, or from the 256-bit evaluator where that one gives none.
func dsolveDigitsValue(text, variable string, point map[string]complex128) (bigComplex, bool) {
	if v, ok := digitsComplexValue(text, variable, point, independenceDigits); ok {
		return v, true
	}
	ev, err := NewAnswerEvaluator(text, variable)
	if err != nil {
		return bigComplex{}, false
	}
	v := ev.Eval(point)
	if v.Err != "" || v.Re == nil || v.Im == nil || v.Re.IsInf() || v.Im.IsInf() {
		return bigComplex{}, false
	}
	return bigComplex{newBigFloat().Set(v.Re), newBigFloat().Set(v.Im)}, true
}

// bigMatrixRank is the rank of m, by elimination with complete pivoting. m is overwritten. Each column is
// first scaled to a largest entry of 1.
func bigMatrixRank(m [][]bigComplex) int {
	rows := len(m)
	if rows == 0 {
		return 0
	}
	cols := len(m[0])
	for j := 0; j < cols; j++ {
		top := bigComplex{newBigFloat(), newBigFloat()}
		for i := range m {
			if m[i][j].norm().Cmp(top.norm()) > 0 {
				top = m[i][j]
			}
		}
		if top.norm().Sign() == 0 {
			continue
		}
		for i := range m {
			m[i][j] = m[i][j].quo(top)
		}
	}
	zero := newBigFloat().SetFloat64(independenceZero * independenceZero)
	rank := 0
	for rank < rows && rank < cols {
		pi, pj := rank, rank
		for i := rank; i < rows; i++ {
			for j := rank; j < cols; j++ {
				if m[i][j].norm().Cmp(m[pi][pj].norm()) > 0 {
					pi, pj = i, j
				}
			}
		}
		if m[pi][pj].norm().Cmp(zero) <= 0 {
			return rank
		}
		m[rank], m[pi] = m[pi], m[rank]
		for i := range m {
			m[i][rank], m[i][pj] = m[i][pj], m[i][rank]
		}
		for i := rank + 1; i < rows; i++ {
			f := m[i][rank].quo(m[rank][rank])
			for j := rank; j < cols; j++ {
				m[i][j] = m[i][j].sub(f.mul(m[rank][j]))
			}
		}
		rank++
	}
	return rank
}

// dsolveCheckIndependent refuses a solution whose constants are not independent, for an equation of the given
// order (0 when it is not known). A solution that has no value where it is tried is not refused:
// dsolveCheckSolution, which comes first, has settled that it can be evaluated.
func dsolveCheckIndependent(solution, variable string, order int) error {
	constants := dsolveConstantsOf(solution)
	n := len(constants)
	if order > 0 && n < order {
		return fmt.Errorf("the candidate %s is not a general solution: it has %d constant(s) and the equation has order %d: %w", solution, n, order, errDependentConstants)
	}
	if n == 0 {
		return nil
	}
	entries := make([][]string, n) // by derivative, then by constant
	for k := range entries {
		entries[k] = make([]string, n)
	}
	for j, c := range constants {
		text, err := DiffExprString(solution, c)
		if err != nil {
			return nil
		}
		for k := 0; k < n; k++ {
			if k > 0 {
				d, err := parseStandaloneExpr(text)
				if err != nil {
					return nil
				}
				next, err := standaloneRealDiff{generalPower: true}.diff(d, variable)
				if err != nil {
					return nil
				}
				if k >= 3 {
					next = dsolveCollectTerms(next, variable)
				}
				text = ast.Format(rewriteNeutralElements(next))
			}
			entries[k][j] = text
		}
	}
	all := []string{solution}
	for _, row := range entries {
		all = append(all, row...)
	}
	point := dsolveGenericBindings(variable, all...)
	deficient := false
points:
	for _, x := range dsolveSamplePoints {
		point[variable] = x
		m := make([][]bigComplex, n)
		for k := range m {
			m[k] = make([]bigComplex, n)
			for j := range m[k] {
				v, ok := dsolveDigitsValue(entries[k][j], variable, point)
				if !ok {
					continue points
				}
				m[k][j] = v
			}
		}
		if bigMatrixRank(m) == n {
			return nil
		}
		deficient = true
	}
	if deficient {
		return fmt.Errorf("the candidate %s is not a general solution: %w", solution, errDependentConstants)
	}
	return nil
}
