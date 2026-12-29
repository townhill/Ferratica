package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// The operations of exact_linalg.go and exact_eigen.go on matrices with functions as entries
// (exact_functions.go). They are the same algorithms over the tower of the entries.

// exNotRational reports whether an operation on K declined its input for an entry outside K, or for
// having both e and pi, whose independence the check of exFunctions.conditions does not need.
func exNotRational(err error) bool {
	var in *ExactInputError
	return err != nil && !errors.As(err, &in)
}

func exNeedSquareTower(A [][]exElem, name string) error {
	if len(A) != len(A[0]) {
		return exInputErr("%s needs a square matrix, and this one is %d by %d", name, len(A), len(A[0]))
	}
	return nil
}

func (t *exTower) matMul(A, B [][]exElem) [][]exElem {
	out := make([][]exElem, len(A))
	for i := range A {
		out[i] = make([]exElem, len(B[0]))
		for j := range out[i] {
			sum := t.zero()
			for k := range B {
				if !exIsZero(A[i][k]) && !exIsZero(B[k][j]) {
					sum = t.add(sum, t.mul(A[i][k], B[k][j]), 1)
				}
			}
			out[i][j] = sum
		}
	}
	return out
}

func (t *exTower) identity(n int) [][]exElem {
	out := make([][]exElem, n)
	for i := range out {
		out[i] = make([]exElem, n)
		for j := range out[i] {
			out[i][j] = t.zero()
		}
		out[i][i] = t.fromK(exOne)
	}
	return out
}

// faddeev is exFaddeev over the tower.
func (t *exTower) faddeev(A [][]exElem) (coef []exElem, last [][]exElem) {
	n := len(A)
	coef = make([]exElem, n+1)
	coef[n] = t.fromK(exOne)
	M := t.identity(n)
	for k := 1; k <= n; k++ {
		AM := t.matMul(A, M)
		trace := t.zero()
		for i := range AM {
			trace = t.add(trace, AM[i][i], 1)
		}
		coef[n-k] = t.mul(trace, t.fromK(NewRationalConst(big.NewRat(-1, int64(k)))))
		if k < n {
			for i := range AM {
				AM[i][i] = t.add(AM[i][i], coef[n-k], 1)
			}
			M = AM
		}
	}
	return coef, M
}

func (f *exFunctions) inverse(A [][]exElem) (*ExactInverse, error) {
	if err := exNeedSquareTower(A, "inverse"); err != nil {
		return nil, err
	}
	n := len(A)
	coef, M := f.t.faddeev(A)
	det := coef[0]
	if n%2 == 1 {
		det = f.t.neg(det)
	}
	if exIsZero(det) {
		return nil, ErrExactSingular
	}
	inv, err := f.t.inv(f.t.neg(coef[0]))
	if err != nil {
		return nil, err
	}
	for i := range M {
		for j := range M[i] {
			M[i][j] = f.t.mul(M[i][j], inv)
		}
	}
	identity := f.t.identity(n)
	for i, row := range f.t.matMul(A, M) {
		for j, e := range row {
			if !exIsZero(f.t.add(e, identity[i][j], -1)) {
				return nil, fmt.Errorf("the inverse failed the check A*inverse = I at entry (%d,%d)", i, j)
			}
		}
	}
	res := &ExactInverse{Matrix: f.texts(M), Determinant: f.text(det)}
	res.Conditions, err = f.conditions()
	return res, err
}

func (f *exFunctions) rref(A [][]exElem) (*ExactRREF, error) {
	M := f.padded(A)
	pivots, err := f.t.rref(M)
	if err != nil {
		return nil, err
	}
	if pivots == nil {
		pivots = []int{}
	}
	res := &ExactRREF{Matrix: f.texts(M), Rank: len(pivots), Pivots: pivots}
	res.Conditions, err = f.conditions()
	return res, err
}

// padded copies A with every entry at the length of the tower.
func (f *exFunctions) padded(A [][]exElem) [][]exElem {
	out := make([][]exElem, len(A))
	for i, row := range A {
		out[i] = make([]exElem, len(row))
		for j, u := range row {
			out[i][j] = f.t.pad(u)
		}
	}
	return out
}

func (f *exFunctions) nullspace(A [][]exElem) (*ExactNullspace, error) {
	basis, rank, err := f.t.nullspace(f.padded(A))
	if err != nil {
		return nil, err
	}
	res := &ExactNullspace{Basis: f.texts(basis), Rank: rank}
	res.Conditions, err = f.conditions()
	return res, err
}

func (f *exFunctions) charpoly(A [][]exElem, variable string) (*ExactCharpoly, error) {
	if err := exNeedSquareTower(A, "charpoly"); err != nil {
		return nil, err
	}
	if f.names[variable] {
		return nil, exInputErr("the matrix already contains the symbol %s: choose another name with --var", variable)
	}
	coef, _ := f.t.faddeev(f.padded(A))
	res := &ExactCharpoly{Variable: variable, Coefficients: make([]string, len(coef))}
	for k, ck := range coef {
		res.Coefficients[k] = f.text(ck)
	}
	res.Polynomial = exPolynomialText(res.Coefficients, variable)
	var err error
	res.Conditions, err = f.conditions()
	return res, err
}

// exIsSum reports whether text has a + or - outside parentheses, other than a sign at its start.
func exIsSum(text string) bool {
	depth := 0
	for i, r := range text {
		switch r {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		case '+', '-':
			if depth == 0 && i > 0 {
				return true
			}
		}
	}
	return false
}

// exPolynomialText writes sum coef[k]*x^k, highest power first.
func exPolynomialText(coef []string, x string) string {
	var b strings.Builder
	for k := len(coef) - 1; k >= 0; k-- {
		if coef[k] == "0" {
			continue
		}
		negative, c := exSplitSign(coef[k])
		power := x
		switch {
		case k == 0:
			power = ""
		case k > 1:
			power = fmt.Sprintf("%s^%d", x, k)
		}
		if power != "" {
			if c == "1" {
				c = power
			} else {
				if exIsSum(c) {
					c = "(" + c + ")"
				}
				c += "*" + power
			}
		} else if exIsSum(c) && b.Len() > 0 && strings.HasPrefix(c, "-") {
			negative, c = true, strings.TrimSpace(c[1:]) // ... - a + b
		}
		switch {
		case b.Len() == 0 && negative:
			b.WriteString("-")
		case b.Len() > 0 && negative:
			b.WriteString(" - ")
		case b.Len() > 0:
			b.WriteString(" + ")
		}
		b.WriteString(c)
	}
	return b.String()
}

func (f *exFunctions) linsolve(A [][]exElem, b []exElem, matrixRaw, rhsRaw string) (*ExactLinearSolution, error) {
	if len(b) != len(A) {
		return nil, exInputErr("the matrix has %d rows and --rhs has %d entries", len(A), len(b))
	}
	A, rhs := f.padded(A), f.padded([][]exElem{b})[0]
	if len(A) == len(A[0]) {
		// A square matrix with an inverse needs the one condition that its determinant is not zero.
		if coef, M := f.t.faddeev(A); !exIsZero(coef[0]) {
			return f.solveByInverse(A, rhs, coef[0], M)
		}
	}
	sol, err := f.t.linsolve(A, rhs)
	if err != nil {
		return nil, err
	}
	res := &ExactLinearSolution{Consistent: sol.consistent, Rank: sol.rank, Basis: [][]string{}}
	if sol.consistent {
		res.Particular = f.texts([][]exElem{sol.particular})[0]
		res.Basis = f.texts(sol.basis)
		res.Constants = unusedConstantNames(len(res.Basis), matrixRaw, rhsRaw)
	}
	res.Conditions, err = f.conditions()
	return res, err
}

// solveByInverse solves A*x = b with the determinant coef0 (up to sign) and the matrix M of faddeev.
func (f *exFunctions) solveByInverse(A [][]exElem, b []exElem, coef0 exElem, M [][]exElem) (*ExactLinearSolution, error) {
	inv, err := f.t.inv(f.t.neg(coef0))
	if err != nil {
		return nil, err
	}
	x := f.t.matVec(M, b)
	for i := range x {
		x[i] = f.t.mul(x[i], inv)
	}
	for i, e := range f.t.matVec(A, x) {
		if !exIsZero(f.t.add(e, b[i], -1)) {
			return nil, fmt.Errorf("the solution failed the check A*x = b in row %d", i)
		}
	}
	res := &ExactLinearSolution{Consistent: true, Rank: len(A), Basis: [][]string{}, Particular: f.texts([][]exElem{x})[0]}
	res.Conditions, err = f.conditions()
	return res, err
}

// --- eigenvalues ---

// exFactor is a monic irreducible factor of the characteristic polynomial over the tower of the entries.
type exFactor struct {
	lower []exElem // below the leading 1, lowest degree first
	mult  int
}

// factorMonic factors the monic polynomial coef over the tower into irreducible factors, the roots
// among candidates first.
//
// With a level in the tower this is Trager's algorithm: the norm of w(x - k*theta) to K[x], for a k at
// which it is squarefree, is factored over K, and the gcd of w(x - k*theta) with each factor is an
// irreducible factor over the tower. The norm is the determinant of the multiplication by
// w(x - k*theta) on a K(x)-basis, which exTower.tryInv gives. That the product of the factors is the
// polynomial is checked at the end; the divisions on the way are therefore not recorded.
func (f *exFunctions) factorMonic(coef []exElem, candidates []exElem) ([]exFactor, error) {
	t := f.t
	if !t.hasRadicals() {
		in := func(us []exElem) []*RationalFunc {
			out := make([]*RationalFunc, len(us))
			for i, u := range us {
				out[i] = t.pad(u)[0]
			}
			return out
		}
		found, err := f.c.factorOverK(in(coef), f.c.freshName("eigenvalueUnknown"), in(candidates)...)
		if err != nil {
			return nil, err
		}
		var out []exFactor
		for _, m := range found {
			factor := exFactor{mult: m.mult}
			for _, r := range m.lower {
				factor.lower = append(factor.lower, t.fromK(r))
			}
			out = append(out, factor)
		}
		return out, nil
	}
	f.c.silent++
	defer func() { f.c.silent-- }()
	var out []exFactor
	rest := coef
	divideOut := func(lower []exElem) error {
		mult := 0
		factor := append(slices.Clone(lower), t.fromK(exOne))
		for len(rest) > len(lower) {
			q, r, err := t.polyDivMod(rest, factor)
			if err != nil {
				return err
			}
			if len(r) > 0 {
				break
			}
			rest, mult = q, mult+1
		}
		if mult > 0 {
			out = append(out, exFactor{lower: lower, mult: mult})
		}
		return nil
	}
	for _, r := range candidates {
		if err := divideOut([]exElem{t.neg(r)}); err != nil {
			return nil, err
		}
	}
	if len(rest) > 1 {
		derivative := make([]exElem, len(rest)-1)
		for k := range derivative {
			derivative[k] = t.mul(rest[k+1], t.fromK(NewRationalConst(big.NewRat(int64(k+1), 1))))
		}
		common, err := t.polyGCD(rest, derivative)
		if err != nil {
			return nil, err
		}
		squarefree, _, err := t.polyDivMod(rest, common)
		if err != nil {
			return nil, err
		}
		irreducible, err := f.factorSquarefree(squarefree)
		if err != nil {
			return nil, err
		}
		for _, p := range irreducible {
			if err := divideOut(p[:len(p)-1]); err != nil {
				return nil, err
			}
		}
	}
	if len(rest) != 1 {
		return nil, fmt.Errorf("the characteristic polynomial could not be factored over the field of the entries")
	}
	slices.SortStableFunc(out, func(a, b exFactor) int { return len(a.lower) - len(b.lower) })
	return out, nil
}

func (t *exTower) polyTrim(p []exElem) []exElem {
	for len(p) > 0 && exIsZero(p[len(p)-1]) {
		p = p[:len(p)-1]
	}
	return p
}

// polyDivMod divides polynomials over the tower, lowest degree first; b must not be zero.
func (t *exTower) polyDivMod(a, b []exElem) (q, r []exElem, err error) {
	r = slices.Clone(t.polyTrim(a))
	b = t.polyTrim(b)
	lead, err := t.inv(b[len(b)-1])
	if err != nil {
		return nil, nil, err
	}
	if len(r) >= len(b) {
		q = make([]exElem, len(r)-len(b)+1)
	}
	for k := len(q) - 1; k >= 0; k-- {
		q[k] = t.mul(r[k+len(b)-1], lead)
		for j, bj := range b {
			r[k+j] = t.add(r[k+j], t.mul(q[k], bj), -1)
		}
	}
	return q, t.polyTrim(r), nil
}

// polyGCD is the monic gcd, by Euclid's algorithm.
func (t *exTower) polyGCD(a, b []exElem) ([]exElem, error) {
	a, b = t.polyTrim(a), t.polyTrim(b)
	for len(b) > 0 {
		_, r, err := t.polyDivMod(a, b)
		if err != nil {
			return nil, err
		}
		a, b = b, r
	}
	lead, err := t.inv(a[len(a)-1])
	if err != nil {
		return nil, err
	}
	out := make([]exElem, len(a))
	for i := range a {
		out[i] = t.mul(a[i], lead)
	}
	return out, nil
}

// shifted is p(x + by).
func (t *exTower) shifted(p []exElem, by exElem) []exElem {
	out := []exElem{}
	for k := len(p) - 1; k >= 0; k-- { // Horner: out = out*(x + by) + p[k]
		next := make([]exElem, len(out)+1)
		for i := range next {
			next[i] = t.zero()
		}
		for i, u := range out {
			next[i+1] = t.add(next[i+1], u, 1)
			next[i] = t.add(next[i], t.mul(u, by), 1)
		}
		next[0] = t.add(next[0], p[k], 1)
		out = next
	}
	return t.polyTrim(out)
}

// exMaxShift is the number of shifts tried for a squarefree norm. Only finitely many fail (Trager).
const exMaxShift = 20

func (f *exFunctions) factorSquarefree(w []exElem) ([][]exElem, error) {
	if len(w) == 2 {
		return [][]exElem{w}, nil
	}
	t := f.t
	unknown := f.c.freshName("eigenvalueUnknown")
	x, err := f.c.parse(unknown)
	if err != nil {
		return nil, err
	}
	gi := f.c.g.index[unknown]
	// A combination of the levels with different weights is a primitive element for almost all weights.
	theta := t.zero()
	for l := range t.deg {
		theta = t.add(theta, t.mul(t.gen(l), t.fromK(NewRationalConst(big.NewRat(int64(l+1), 1)))), 1)
	}
	for k := int64(1); k <= exMaxShift; k++ {
		by := t.mul(theta, t.fromK(NewRationalConst(big.NewRat(k, 1))))
		h := t.shifted(w, t.neg(by))
		value, power := t.zero(), exOne
		for _, u := range h {
			value = t.add(value, t.mul(u, t.fromK(power)), 1)
			power = power.Mul(x)
		}
		_, norm, err := t.tryInv(value)
		if err != nil {
			return nil, err
		}
		num, err := spFromPolyMV(norm, f.c.g)
		if err != nil {
			return nil, err
		}
		factors, err := exFactorize(num, f.c.g, exRootFactorBudget)
		if err != nil {
			return nil, fmt.Errorf("a polynomial of degree %d could not be factored over the field of the entries (%v)", len(w)-1, err)
		}
		var out [][]exElem
		total, squarefree := 0, true
		for _, factor := range factors {
			cs := exCoefficientsIn(factor.poly, gi)
			if len(cs) < 2 {
				continue
			}
			if factor.mult > 1 {
				squarefree = false
				break
			}
			over := make([]exElem, len(cs))
			for i, c := range cs {
				over[i] = t.fromK(f.c.toK(c))
			}
			g, err := t.polyGCD(h, over)
			if err != nil {
				return nil, err
			}
			out = append(out, t.shifted(g, by))
			total += len(g) - 1
		}
		if squarefree && total == len(w)-1 {
			return out, nil
		}
	}
	return nil, fmt.Errorf("a polynomial of degree %d could not be factored over the field of the entries", len(w)-1)
}

// exSpace is a factor of the characteristic polynomial with the tower in which its root is a level.
type exSpace struct {
	factor exFactor
	t      *exTower
	root   exElem          // the root, in t
	shift  [][]exElem      // A - root*I
	roots  []string        // the text of each root of the factor
	values []*RationalFunc // the roots in the symbols, for a factor of degree 1 or 2
}

// spaces factors the characteristic polynomial and adjoins a root of each factor. The conditions keep
// the eigenvalues distinct, as in MatrixEigenvectorsExact.
func (f *exFunctions) spaces(A [][]exElem) ([]exSpace, error) {
	n := len(A)
	A = f.padded(A)
	coef, _ := f.t.faddeev(A)
	diagonal := make([]exElem, n)
	for i := range A {
		diagonal[i] = A[i][i]
	}
	factors, err := f.factorMonic(coef, diagonal)
	if err != nil {
		return nil, err
	}
	total := 0
	for _, factor := range factors {
		total += len(factor.lower) * factor.mult
	}
	if total != n {
		return nil, fmt.Errorf("the factors of the characteristic polynomial have total degree %d, not %d", total, n)
	}
	var out []exSpace
	for i, factor := range factors {
		d := len(factor.lower)
		if f.t.dim()*d > exMaxDimension {
			return nil, fmt.Errorf("the eigenvalues need an algebraic extension of degree above %d", exMaxDimension)
		}
		t := f.t.extend(factor.lower)
		s := exSpace{factor: factor, t: t, root: t.pad(t.gen(len(f.t.deg)))}
		s.shift = make([][]exElem, n)
		for r := range A {
			s.shift[r] = make([]exElem, n)
			for c := range A[r] {
				s.shift[r][c] = t.pad(A[r][c])
			}
			s.shift[r][r] = t.add(s.shift[r][r], s.root, -1)
		}
		at := func(p []exElem) exElem { // p[0] + p[1]*root + ...
			value := t.zero()
			for k := len(p) - 1; k >= 0; k-- {
				value = t.add(t.mul(value, s.root), p[k], 1)
			}
			return value
		}
		if f.c.hasParameters() || f.t.hasRadicals() {
			if d > 1 {
				derivative := make([]exElem, d)
				for k := 1; k <= d; k++ {
					ck := f.t.fromK(exOne)
					if k < d {
						ck = factor.lower[k]
					}
					derivative[k-1] = f.t.mul(ck, f.t.fromK(NewRationalConst(big.NewRat(int64(k), 1))))
				}
				if _, err := t.inv(at(derivative)); err != nil {
					return nil, err
				}
			}
			for _, other := range factors[i+1:] {
				if _, err := t.inv(at(append(slices.Clone(other.lower), f.t.fromK(exOne)))); err != nil {
					return nil, err
				}
			}
		}
		if d <= 2 {
			if s.values, err = f.rootsOf(factor.lower); err != nil {
				return nil, err
			}
			for _, v := range s.values {
				s.roots = append(s.roots, f.fraction(v))
			}
		} else {
			texts := make([]string, d+1)
			for k, u := range factor.lower {
				texts[k] = f.text(u)
			}
			texts[d] = "1"
			unknown := f.c.freshName("eigenvalueUnknown")
			polynomial := exPolynomialText(texts, unknown)
			shown := strings.ReplaceAll(polynomial, unknown, "x")
			roots, err := solveEquationRoots(polynomial, unknown)
			if err != nil {
				return nil, fmt.Errorf("the eigenvalues that are roots of %s have no exact expression here (%v)", shown, err)
			}
			if len(roots.Solutions) != d || len(roots.Parameters) > 0 {
				return nil, fmt.Errorf("the solver listed %d of the %d eigenvalues that are roots of %s", len(roots.Solutions), d, shown)
			}
			s.roots = roots.Solutions
		}
		out = append(out, s)
	}
	return out, nil
}

// rootsOf writes the roots of a monic polynomial of degree 1 or 2 in the symbols. A square may be taken
// out of the root of the discriminant whatever its sign is, since both signs of the root are listed.
func (f *exFunctions) rootsOf(lower []exElem) ([]*RationalFunc, error) {
	if len(lower) == 1 {
		return []*RationalFunc{f.symbolic(f.t.neg(lower[0]))}, nil
	}
	one := NewPolyConst(big.NewRat(1, 1))
	middle := f.t.mul(lower[1], f.constant(big.NewRat(-1, 2)))
	square := f.symbolic(f.t.add(f.t.mul(middle, middle), lower[0], -1))
	// sqrt(n/d) = sqrt(n*d)/d
	num, err := spFromPolyMV(NewRationalFunc(square.Num, one).Mul(NewRationalFunc(square.Den, one)).Num, f.c.g)
	if err != nil {
		return nil, err
	}
	content := spPrimitiveScale(num, f.c.g)
	num.scaleBy(new(big.Rat).Inv(content))
	root, rest := NewRationalFunc(one, square.Den), exOne
	factors, err := exFactorize(num, f.c.g, exConditionFactorBudget)
	if err != nil {
		factors = []spPolyFactor{{poly: num, mult: 1}}
	}
	for _, p := range factors {
		if vars, _ := spVarDegrees(p.poly); len(vars) == 0 {
			continue
		}
		for m := p.mult; m >= 2; m -= 2 {
			root = root.Mul(f.c.toK(p.poly))
		}
		if p.mult%2 == 1 {
			rest = rest.Mul(f.c.toK(p.poly))
		}
	}
	// content = a/b = (a*b)/b^2, and a*b = whole^2*part.
	whole, part := squarePart(new(big.Int).Mul(content.Num(), content.Denom()))
	root = root.Mul(NewRationalConst(new(big.Rat).SetFrac(whole, content.Denom())))
	if rest.IsConstant() && part.Sign() < 0 {
		root = root.Mul(f.symbol(f.kernelOf("i", "i")))
		part.Neg(part)
	}
	if rest = rest.Mul(NewRationalConst(new(big.Rat).SetInt(part))); !rest.IsOne() {
		text := "sqrt(" + f.fraction(rest) + ")"
		root = root.Mul(f.symbol(f.kernelOf("root "+text, text)))
	}
	m := f.symbolic(middle)
	return []*RationalFunc{m.Sub(root), m.Add(root)}, nil
}

func (f *exFunctions) kernelOf(identity, text string) int {
	k, _ := f.kernel(identity, exKernel{text: text, kind: kernelRoot})
	return k
}

// vectorTexts prints vectors over the tower of s with one of the roots for its last level.
func (f *exFunctions) vectorTexts(s *exSpace, which int, vectors [][]exElem) [][]string {
	if len(s.factor.lower) == 1 {
		return f.texts(vectors)
	}
	base, root := f.t.dim(), s.roots[which]
	out := make([][]string, len(vectors))
	for i, v := range vectors {
		out[i] = make([]string, len(v))
		for j, u := range v {
			u = s.t.pad(u)
			if len(s.factor.lower) == 2 {
				out[i][j] = f.fraction(f.symbolic(u[:base]).Add(f.symbolic(u[base:]).Mul(s.values[which])))
				continue
			}
			coef := make([]string, len(s.factor.lower))
			constant := true
			for k := range coef {
				coef[k] = f.text(u[k*base : (k+1)*base])
				constant = constant && (k == 0 || coef[k] == "0")
			}
			if constant {
				out[i][j] = coef[0]
				continue
			}
			text := exPolynomialText(coef, "("+root+")")
			if simple, err := SimplifyAutoString(text); err == nil && exCleanText(simple) && len(simple) < len(text) {
				text = simple
			}
			out[i][j] = text
		}
	}
	return out
}

// checkVectors evaluates A*v = root*v + previous for the printed vectors; previous is the vector before
// v in a chain, or nil. Exact arithmetic has proved it: what is checked is the text of the roots.
func (f *exFunctions) checkVector(A [][]exElem, root string, v, previous []string) error {
	entries := f.texts(f.padded(A))
	for i, row := range entries {
		text := "-(" + root + ")*(" + v[i] + ")"
		if previous != nil {
			text += " - (" + previous[i] + ")"
		}
		for j, a := range row {
			text += " + (" + a + ")*(" + v[j] + ")"
		}
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return fmt.Errorf("an eigenvector for the eigenvalue %s could not be read back: %v", root, err)
		}
		names := map[string]bool{}
		collectSymbolNames(e, names)
		if isPlainConstant(e) && vanishesToManyBits(e) {
			continue
		}
		if nonzero, ok := exNonzeroAt(text, exSamplePoint(names, 0)); ok && nonzero {
			return fmt.Errorf("an eigenvector for the eigenvalue %s failed the numeric check of its printed form", root)
		}
	}
	return nil
}

// vanishesToManyBits reports a constant whose ball holds 0 and is smaller than 2^-128. For checkVector, which looks for a value that is
// certainly not 0, that settles it: exNonzeroAt would go on to prove the 0, which the arithmetic in the field has done.
func vanishesToManyBits(e ast.Expr) bool {
	small := false
	limit := new(big.Float).SetMantExp(big.NewFloat(1), -128)
	err := ball.Catch(func() {
		z := constantValueBall(ball.NewCtx(320, digitsWork), e)
		small = z.HasZero() && z.Re.Radius().Cmp(limit) < 0 && z.Im.Radius().Cmp(limit) < 0
	})
	return err == nil && small
}

func (f *exFunctions) eigenvectors(A [][]exElem) (*ExactEigen, error) {
	if err := exNeedSquareTower(A, "eigenvectors"); err != nil {
		return nil, err
	}
	spaces, err := f.spaces(A)
	if err != nil {
		return nil, err
	}
	res := &ExactEigen{}
	for i := range spaces {
		s := &spaces[i]
		basis, _, err := s.t.nullspace(s.shift)
		if err != nil {
			return nil, err
		}
		if len(basis) == 0 || len(basis) > s.factor.mult {
			return nil, fmt.Errorf("an eigenspace of dimension %d for an eigenvalue of multiplicity %d", len(basis), s.factor.mult)
		}
		for which, root := range s.roots {
			vectors := f.vectorTexts(s, which, basis)
			for _, v := range vectors {
				if err := f.checkVector(A, root, v, nil); err != nil {
					return nil, err
				}
			}
			res.Spaces = append(res.Spaces, ExactEigenspace{Eigenvalue: root, Multiplicity: s.factor.mult, Basis: vectors})
		}
	}
	res.Conditions, err = f.conditions()
	return res, err
}
