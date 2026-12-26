package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// Gram-Schmidt orthogonalization and the QR decomposition, exactly, over the tower of the entries
// (exact_functions.go). The symbols are real, as for norm. The orthogonal vectors
//
//	w_k = v_k - sum_{j<k} <v_k, w_j>/<w_j, w_j> * w_j,   <u, v> = sum_i u_i*conjugate(v_i)
//
// need no roots; the root of <w_k, w_k> enters only when a vector is printed with length 1. A vector
// v_k for which w_k is zero depends on the ones before it.

// ExactOrthogonal is the result of Gram-Schmidt on the rows of a matrix, valid wherever Conditions hold.
type ExactOrthogonal struct {
	Basis      [][]string // the orthonormal vectors
	Orthogonal [][]string // a positive multiple of each, without its root
	Dependent  []int      // the rows left out, counted from 0
	Conditions []string
}

// ExactQR is A = Q*R, valid wherever Conditions hold.
type ExactQR struct {
	Q, R       [][]string
	Conditions []string
}

// realEntries declines entries that are not known to be real apart from a part with i.
func (f *exFunctions) realEntries() error {
	for _, k := range f.kernels {
		if k.text == "i" {
			continue
		}
		e, err := parseStandaloneExpr(k.text)
		if err != nil || !isProvablyRealValuedExpr(e) {
			return fmt.Errorf("%s is not known to be real for all real values of the symbols, so its conjugate is not known", k.text)
		}
	}
	return nil
}

// conjugate is the automorphism i -> -i of the tower; the other kernels are real (realEntries).
func (f *exFunctions) conjugate(u exElem) exElem {
	level := slices.IndexFunc(f.levels, func(k int) bool { return f.kernels[k].text == "i" })
	u = f.t.pad(u)
	if level < 0 {
		return u
	}
	out, below := slices.Clone(u), f.t.dimAt(level)
	for idx := range out {
		if idx/below%2 == 1 {
			out[idx] = out[idx].Neg()
		}
	}
	return out
}

func (f *exFunctions) inner(u, v []exElem) exElem {
	sum := f.t.zero()
	for i := range u {
		sum = f.t.add(sum, f.t.mul(u[i], f.conjugate(v[i])), 1)
	}
	return sum
}

// exOrthogonal are the vectors w_k that are not zero, with the coefficients that express every input
// vector in them: v_k = sum_j coef[k][j]*w_j.
type exOrthogonal struct {
	vectors   [][]exElem
	squares   []exElem // <w, w>
	coef      [][]exElem
	dependent []int
}

func (f *exFunctions) gramSchmidt(rows [][]exElem) (*exOrthogonal, error) {
	out := &exOrthogonal{}
	var inverses []exElem
	for k, v := range rows {
		w := slices.Clone(v)
		coef := make([]exElem, len(out.vectors), len(out.vectors)+1)
		for j, u := range out.vectors {
			coef[j] = f.t.mul(f.inner(v, u), inverses[j])
			for i := range w {
				w[i] = f.t.add(w[i], f.t.mul(coef[j], u[i]), -1)
			}
		}
		if !slices.ContainsFunc(w, func(u exElem) bool { return !exIsZero(u) }) {
			out.dependent = append(out.dependent, k)
			out.coef = append(out.coef, coef)
			continue
		}
		square := f.inner(w, w)
		inverse, err := f.t.inv(square)
		if err != nil {
			return nil, err
		}
		for j, u := range out.vectors {
			if !exIsZero(f.inner(w, u)) {
				return nil, fmt.Errorf("the vectors %d and %d failed the check that they are orthogonal", j, k)
			}
		}
		out.vectors, out.squares = append(out.vectors, w), append(out.squares, square)
		inverses = append(inverses, inverse)
		out.coef = append(out.coef, append(coef, f.one()))
	}
	return out, nil
}

// length is the positive root of a square <w, w> > 0 as outside*root, in the symbols. root is 1, or a
// kernel whose square is the integer rootOf when that is not 0. The square of a factor p comes out of
// the root as abs(p).
func (f *exFunctions) length(square exElem) (outside, root *RationalFunc, rootOf int64, err error) {
	one := NewPolyConst(big.NewRat(1, 1))
	value := f.symbolic(square)
	content := big.NewRat(1, 1)
	outside, rest := exOne, exOne
	for _, part := range []struct {
		p    *PolyMV
		sign int
	}{{value.Num, 1}, {value.Den, -1}} {
		p, err := spFromPolyMV(part.p, f.c.g)
		if err != nil {
			return nil, nil, 0, err
		}
		scale := spPrimitiveScale(p, f.c.g)
		if scale.Sign() < 0 {
			scale.Neg(scale) // the sign stays with the polynomial
		}
		p.scaleBy(new(big.Rat).Inv(scale))
		if part.sign < 0 {
			scale.Inv(scale)
		}
		content.Mul(content, scale)
		factors, err := exFactorize(p, f.c.g, exConditionFactorBudget)
		if err != nil {
			factors = []spPolyFactor{{poly: p, mult: 1}}
		}
		product := exOne
		for _, factor := range factors {
			k := f.c.toK(factor.poly)
			for range factor.mult {
				product = product.Mul(k)
			}
			if vars, _ := spVarDegrees(factor.poly); len(vars) == 0 {
				continue
			}
			half := factor.mult / 2
			size := k
			positive := spSumOfEvenPowers(factor.poly)
			if half%2 == 1 && !positive {
				text := "abs(" + f.fraction(k) + ")"
				kernel, _ := f.kernel(text, exKernel{text: text, kind: kernelNorm})
				size = f.symbol(kernel)
			}
			power := exOne
			for range half {
				power = power.Mul(size)
			}
			if factor.mult%2 == 1 {
				switch {
				case part.sign > 0:
					rest = rest.Mul(k)
				case positive: // sqrt(u/k) = sqrt(u*k)/k for k > 0
					rest = rest.Mul(k)
					outside = outside.Mul(k.Inv())
				default:
					rest = rest.Mul(k.Inv())
				}
			}
			if part.sign < 0 {
				power = power.Inv()
			}
			outside = outside.Mul(power)
		}
		// The factors may multiply to -p.
		if sign := NewRationalFunc(part.p, one).Mul(product.Inv()); sign.IsConstant() && exConstant(sign).Sign() < 0 {
			rest = rest.Neg()
		}
	}
	// content = a/b = (a*b)/b^2 and a*b = whole^2*left.
	whole, left := squarePart(new(big.Int).Mul(content.Num(), content.Denom()))
	outside = outside.Mul(NewRationalConst(new(big.Rat).SetFrac(whole, content.Denom())))
	rest = rest.Mul(NewRationalConst(new(big.Rat).SetInt(left)))
	if rest.IsOne() {
		return outside, exOne, 1, nil
	}
	text := "sqrt(" + f.fraction(rest) + ")"
	kernel, _ := f.kernel("root "+text, exKernel{text: text, kind: kernelNorm})
	if rest.IsConstant() && left.IsInt64() && exConstant(rest).Sign() > 0 {
		rootOf = left.Int64()
	}
	return outside, f.symbol(kernel), rootOf, nil
}

// spSumOfEvenPowers reports whether p is a sum of even powers with positive coefficients, such as
// a^2 + b^2: p is then not negative for real symbols.
func spSumOfEvenPowers(p *spPoly) bool {
	for key, c := range p.terms {
		_, exponents := spKeyPairs(key)
		if c.Sign() < 0 || slices.ContainsFunc(exponents, func(e int) bool { return e%2 != 0 }) {
			return false
		}
	}
	return true
}

// squarePart writes n as whole^2*left. Squares of primes above 10000 stay in left.
func squarePart(n *big.Int) (whole, left *big.Int) {
	whole, left = big.NewInt(1), new(big.Int).Set(n)
	if root := new(big.Int).Sqrt(new(big.Int).Abs(n)); n.Sign() > 0 && new(big.Int).Mul(root, root).Cmp(n) == 0 {
		return root, big.NewInt(1)
	}
	for p := int64(2); p < 10000 && left.CmpAbs(big.NewInt(p*p)) >= 0; {
		quo, rem := new(big.Int).QuoRem(left, big.NewInt(p*p), new(big.Int))
		if rem.Sign() != 0 {
			p++
			continue
		}
		left = quo
		whole.Mul(whole, big.NewInt(p))
	}
	return whole, left
}

// over is u divided by the length outside*root; a root of an integer is moved to the numerator.
func (f *exFunctions) over(u exElem, outside, root *RationalFunc, rootOf int64) string {
	value := f.symbolic(u).Mul(outside.Inv())
	if rootOf > 0 {
		value = value.Mul(root).Mul(NewRationalConst(big.NewRat(1, rootOf)))
	} else {
		value = value.Mul(root.Inv())
	}
	return f.fraction(value)
}

// primitive is the positive multiple of a vector of rational numbers with coprime integer entries, and
// any other vector itself.
func (f *exFunctions) primitive(vectors ...[]exElem) [][]exElem {
	scale := new(big.Rat)
	for _, v := range vectors {
		for _, u := range v {
			u = f.t.pad(u)
			if !exIsZero(u[1:]) || !u[0].IsConstant() {
				return vectors
			}
			if c := exConstant(u[0]); c.Sign() != 0 {
				// The gcd of the fractions a/b and c/d is gcd(a*d, c*b)/(b*d).
				if scale.Sign() == 0 {
					scale.Abs(c)
					continue
				}
				a := new(big.Int).Mul(scale.Num(), c.Denom())
				b := new(big.Int).Mul(new(big.Int).Abs(c.Num()), scale.Denom())
				scale.SetFrac(new(big.Int).GCD(nil, nil, a, b), new(big.Int).Mul(scale.Denom(), c.Denom()))
			}
		}
	}
	if scale.Sign() == 0 {
		return vectors
	}
	by := f.constant(new(big.Rat).Inv(scale))
	out := make([][]exElem, len(vectors))
	for i, v := range vectors {
		out[i] = make([]exElem, len(v))
		for j, u := range v {
			out[i][j] = f.t.mul(u, by)
		}
	}
	return out
}

// MatrixOrthogonalizeExact applies Gram-Schmidt to the rows of a matrix. Each vector is checked to be
// orthogonal to the ones before it.
func MatrixOrthogonalizeExact(matrixRaw string) (*ExactOrthogonal, error) {
	f, A, _, err := readFunctions(matrixRaw, "")
	if err != nil {
		return nil, err
	}
	if err := f.realEntries(); err != nil {
		return nil, err
	}
	o, err := f.gramSchmidt(f.padded(A))
	if err != nil {
		return nil, err
	}
	res := &ExactOrthogonal{Basis: [][]string{}, Orthogonal: [][]string{}, Dependent: o.dependent}
	for _, w := range o.vectors {
		w = f.primitive(w)[0]
		outside, root, rootOf, err := f.length(f.inner(w, w))
		if err != nil {
			return nil, err
		}
		unit := make([]string, len(w))
		for i, u := range w {
			unit[i] = f.over(u, outside, root, rootOf)
		}
		res.Basis = append(res.Basis, unit)
		res.Orthogonal = append(res.Orthogonal, f.texts([][]exElem{w})[0])
	}
	res.Conditions, err = f.conditions()
	return res, err
}

// MatrixQRExact is the QR decomposition of a matrix with independent columns: the columns of Q are the
// orthonormal vectors of Gram-Schmidt on the columns of A, and R is upper triangular with a positive
// diagonal, which makes the two unique. Q has the size of A and R is square. That the orthogonal vectors
// times the coefficients give A is checked exactly.
func MatrixQRExact(matrixRaw string) (*ExactQR, error) {
	f, A, _, err := readFunctions(matrixRaw, "")
	if err != nil {
		return nil, err
	}
	if err := f.realEntries(); err != nil {
		return nil, err
	}
	A = f.padded(A)
	rows, columns := len(A), len(A[0])
	transposed := make([][]exElem, columns)
	for j := range transposed {
		transposed[j] = make([]exElem, rows)
		for i := range A {
			transposed[j][i] = A[i][j]
		}
	}
	o, err := f.gramSchmidt(transposed)
	if err != nil {
		return nil, err
	}
	if len(o.dependent) > 0 {
		return nil, fmt.Errorf("column %d depends on the columns before it, and r then has no positive diagonal (columns are counted from 0)", o.dependent[0])
	}
	for j, v := range transposed {
		for i := range v {
			sum := f.t.zero()
			for k, c := range o.coef[j] {
				sum = f.t.add(sum, f.t.mul(c, o.vectors[k][i]), 1)
			}
			if !exIsZero(f.t.add(sum, v[i], -1)) {
				return nil, fmt.Errorf("the decomposition failed the check q*r = A at entry (%d,%d)", i, j)
			}
		}
	}
	res := &ExactQR{Q: make([][]string, rows), R: make([][]string, columns)}
	for i := range res.Q {
		res.Q[i] = make([]string, columns)
	}
	for k, w := range o.vectors {
		outside, root, rootOf, err := f.length(o.squares[k])
		if err != nil {
			return nil, err
		}
		for i, u := range w {
			res.Q[i][k] = f.over(u, outside, root, rootOf)
		}
		res.R[k] = make([]string, columns)
		for j := range res.R[k] {
			res.R[k][j] = "0"
			if j >= k && !exIsZero(o.coef[j][k]) {
				res.R[k][j] = f.fraction(f.symbolic(o.coef[j][k]).Mul(outside).Mul(root))
			}
		}
	}
	res.Conditions, err = f.conditions()
	return res, err
}

// HasDecimals reports whether a text writes a number with a decimal point.
func HasDecimals(text string) bool {
	for i, r := range text {
		if r == '.' && (i > 0 && text[i-1] >= '0' && text[i-1] <= '9' || i+1 < len(text) && text[i+1] >= '0' && text[i+1] <= '9') {
			return true
		}
	}
	return false
}

// DecimalEntries evaluates every entry to a float64, correctly rounded up to the last digit. ok is false
// when an entry has no value as a real number, such as one with a symbol.
func DecimalEntries(rows [][]string) (out [][]string, ok bool) {
	out = make([][]string, len(rows))
	for i, row := range rows {
		out[i] = make([]string, len(row))
		for j, text := range row {
			ev, err := NewDigitsEvaluator(text, "")
			if err != nil {
				return nil, false
			}
			v := ev.Eval(nil, 20)
			im, imErr := strconv.ParseFloat(strings.TrimSpace(v.Im), 64)
			re, reErr := strconv.ParseFloat(strings.TrimSpace(v.Re), 64)
			if v.Kind != ValueFound || reErr != nil || imErr != nil || im != 0 {
				return nil, false
			}
			out[i][j] = strconv.FormatFloat(re, 'g', -1, 64)
		}
	}
	return out, true
}
