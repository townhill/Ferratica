package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Polynomial inequalities in two or three real unknowns, by cylindrical algebraic decomposition.
//
// Sources (page numbers are those of the journals):
//   - G. E. Collins, LNCS 33 (1975) 134-183: projection, lifting, and samples (pp. 141-153);
//   - S. McCallum, A. Parusinski, L. Paunescu, J. Symbolic Computation 92 (2019) 52-69: Lazard's projection
//     (Definition 2.1), his evaluation of a polynomial at a point where it vanishes identically (Definition 2.6), the
//     algorithm (Algorithm 1, p. 56) and its proof without conditions on the input (Corollary 5.9).
//
// The conditions compare quotients N/D of polynomials over Q with 0. The irreducible factors of all N, D and
// written denominators are projected: their leading and trailing coefficients, discriminants and resultants of pairs are
// factored in turn, down to one unknown. Over every cell of the lower unknowns the real zeros of the polynomials are then
// continuous functions in a fixed order (Corollary 5.9), and the regions between them and on them are the cells of
// the next unknown. Every polynomial has one sign on each cell, so that one exact sample point decides the conditions.
// Cells of every dimension are kept, unlike in open_cad.go.
//
// The answer joins neighbouring cells with one description. A cell between two others is joined only after its own
// truth values were compared with that description at its sample point (solve_cad_text.go). A bound that is
// not written with radicals ends the calculation, and so do the limits below (CLAUDE.md §7): they bound the
// work, and what they stop is declined, never answered in part.
const (
	cadMaxTerms       = 400  // of a polynomial
	cadMaxDegree      = 40   // the size of a resultant's matrix
	cadMaxNormDegree  = 64   // the degree of the field that a sample point generates
	cadMaxBits        = 8192 // of a coefficient
	cadMaxPolynomials = 60   // in one unknown and those before it
	cadMaxCells       = 6000
	cadMaxRefinements = 1500
)

// cadComparison is num/den compared with 0; domain are the divisors as they were written.
type cadComparison struct {
	head     string
	num, den cadPoly
	domain   []cadPoly
}

type cadSolver struct {
	names       []string // the unknowns; the last is projected first
	conditions  []ast.Expr
	comparisons map[*ast.CallExpr]*cadComparison
	levels      [][]cadPoly // levels[i]: irreducible polynomials whose last unknown is number i
	cells       int
}

// SolveInequalitiesInSeveralUnknowns solves conditions on two or three real unknowns, all of which have to hold.
// Each entry of the result is a conjunction such as "0 < x < 1 and 1 - x < y < sqrt(1 - x^2)": the first unknown lies between
// numbers and each other one between functions of those before it. The list is empty when there is no solution.
func SolveInequalitiesInSeveralUnknowns(conditions, unknowns []string) (solutions []string, err error) {
	if len(unknowns) < 2 || len(unknowns) >= cadMaxSymbols {
		return nil, declineCommand("polynomial inequalities are solved for up to %d unknowns, not for %d", cadMaxSymbols-1, len(unknowns))
	}
	for i, name := range unknowns {
		for _, other := range unknowns[:i] {
			if name == other {
				return nil, declineCommand("the unknown %s is given twice", name)
			}
		}
	}
	s := &cadSolver{names: unknowns, comparisons: map[*ast.CallExpr]*cadComparison{}, levels: make([][]cadPoly, len(unknowns))}
	for _, text := range conditions {
		condition, err := readInequality(text)
		if err != nil {
			return nil, err
		}
		s.conditions = append(s.conditions, condition)
	}
	err = cadTry(func() {
		for i, condition := range s.conditions {
			s.collect(condition, conditions[i])
		}
		s.project()
		root := &cadNode{point: true}
		s.lift(root)
		solutions = s.write(root)
	})
	return solutions, err
}

func (s *cadSolver) collect(condition ast.Expr, text string) {
	call, ok := condition.(*ast.CallExpr)
	if !ok || call.Callee == nil {
		cadFail("%q is not a condition such as x^2 > y", text)
	}
	if call.Callee.Name == ast.AndHead || call.Callee.Name == ast.OrHead {
		for _, part := range call.Args {
			s.collect(part, text)
		}
		return
	}
	if len(call.Args) != 2 {
		cadFail("%q is not a condition such as x^2 > y", text)
	}
	read := cadReader{names: s.names, source: text}
	c := &cadComparison{head: call.Callee.Name}
	c.num, c.den = read.fraction(ast.NewSub(call.Args[0], call.Args[1]))
	c.domain = read.divisors
	s.comparisons[call] = c
	for _, p := range append([]cadPoly{c.num, c.den}, c.domain...) {
		s.add(p)
	}
}

// add puts the irreducible factors of p on their levels.
func (s *cadSolver) add(p cadPoly) {
	for _, f := range p.irreducible() {
		level, key, known := f.level()-1, f.key(), false
		for _, g := range s.levels[level] {
			known = known || g.key() == key
		}
		if known {
			continue
		}
		if s.levels[level] = append(s.levels[level], f); len(s.levels[level]) > cadMaxPolynomials {
			cadFail("the inequalities lead to more than %d polynomials", cadMaxPolynomials)
		}
	}
}

// project adds Lazard's projection of each level to the levels below.
func (s *cadSolver) project() {
	for i := len(s.levels) - 1; i > 0; i-- {
		list := s.levels[i]
		sort.Slice(list, func(a, b int) bool { return list[a].key() < list[b].key() })
		for a, f := range list {
			coeffs := f.coefficients(i)
			s.add(coeffs[len(coeffs)-1])
			if len(coeffs[0]) > 0 {
				s.add(coeffs[0])
			}
			if len(coeffs) > 2 {
				s.addNonzero(cadResultant(f, f.derivative(i), i)) // the discriminant times the leading coefficient
			}
			for _, g := range list[:a] {
				s.addNonzero(cadResultant(f, g, i))
			}
		}
	}
}

// addNonzero adds a resultant. It is 0 only when a factorization missed a common factor, and then the decomposition
// would be wrong.
func (s *cadSolver) addNonzero(p cadPoly) {
	if len(p) == 0 {
		cadFail("two factors of the inequalities are not coprime")
	}
	s.add(p)
}

// cadNode is a cell of the unknowns before number len(sample), with the cells of the next unknown over it: children[2k+1] is
// the zero roots[k], and children[2k] the interval before it.
type cadNode struct {
	sample   []*cadNumber
	point    bool // the cell is one point
	roots    []*cadStackRoot
	children []*cadNode
	set      *cadSet
}

// cadStackRoot is a zero over a cell with the polynomials it belongs to.
type cadStackRoot struct {
	*cadNumber
	of []cadPoly
}

func (s *cadSolver) lift(node *cadNode) {
	if s.cells++; s.cells > cadMaxCells {
		cadFail("the inequalities lead to more than %d cells", cadMaxCells)
	}
	level := len(node.sample)
	if level == len(s.names) {
		node.set = &cadSet{holds: true}
		for _, condition := range s.conditions {
			node.set.holds = node.set.holds && s.holds(condition, node.sample)
		}
		return
	}
	byKey := map[string]*cadStackRoot{}
	for _, f := range s.levels[level] {
		for _, a := range cadRootsOver(f, node.sample) {
			key := a.key()
			if byKey[key] == nil {
				byKey[key] = &cadStackRoot{cadNumber: a}
				node.roots = append(node.roots, byKey[key])
			}
			byKey[key].of = append(byKey[key].of, f)
		}
	}
	// The zeros are different numbers, so that smaller intervals separate them.
	for i, a := range node.roots {
		for _, b := range node.roots[:i] {
			for try := 0; a.interval().lo.Cmp(b.interval().hi) <= 0 && b.interval().lo.Cmp(a.interval().hi) <= 0; try++ {
				if try > cadMaxRefinements {
					cadFail("two zeros were not separated")
				}
				a.refine()
				b.refine()
			}
		}
	}
	sort.Slice(node.roots, func(a, b int) bool { return node.roots[a].interval().hi.Cmp(node.roots[b].interval().lo) < 0 })
	child := func(a *cadNumber, point bool) {
		next := &cadNode{sample: append(append([]*cadNumber(nil), node.sample...), a), point: point}
		node.children = append(node.children, next)
		s.lift(next)
	}
	for i := 0; i <= len(node.roots); i++ {
		child(cadRational(node.between(i)), false)
		if i < len(node.roots) {
			child(node.roots[i].cadNumber, node.point)
		}
	}
	node.set = s.describe(node)
}

// between is a rational number after i zeros.
func (n *cadNode) between(i int) *big.Rat {
	one := big.NewRat(1, 1)
	switch {
	case len(n.roots) == 0:
		return new(big.Rat)
	case i == 0:
		first := n.roots[0].interval().lo
		return cadBetween(new(big.Rat).Sub(first, one), first)
	case i == len(n.roots):
		last := n.roots[i-1].interval().hi
		return cadBetween(last, new(big.Rat).Add(last, one))
	}
	return cadBetween(n.roots[i-1].interval().hi, n.roots[i].interval().lo)
}

// cadRootsOver are the real zeros in the next unknown of Lazard's evaluation of f at the point.
func cadRootsOver(f cadPoly, point []*cadNumber) []*cadNumber {
	level := len(point)
	g := cadTruncated(cadLazard(f, point), point)
	if g.degree(level) == 0 {
		return nil
	}
	exact := true // every zero of the resultant below is one of g
	for i, a := range point {
		if g.degree(i) > 0 {
			exact = false
			g = cadResultant(cadFromUnivariate(a.factor, i), g, i)
		}
	}
	if len(g) == 0 {
		cadFail("a polynomial vanishes over a conjugate of a sample point")
	}
	if g.degree(level) > cadMaxNormDegree {
		cadFail("a sample point has coordinates of too high a degree")
	}
	if g.isConstant() {
		return nil
	}
	factors, err := cvFactorQ(g.univariate(level))
	if err != nil {
		cadFail("a polynomial was not factored: %v", err)
	}
	var out []*cadNumber
	original := cadLazard(f, point)
	for _, factor := range factors {
		for _, a := range cadRealRoots(factor) {
			if exact || cadSign(original, append(append([]*cadNumber(nil), point...), a)) == 0 {
				out = append(out, a)
			}
		}
	}
	return out
}

// cadLazard is Lazard's evaluation (Definition 2.6), with the symbols of the point left in: where f vanishes for all
// values of the later unknowns, it is divided by the highest power of x_i - a_i it holds. The quotient at a_i is
// the derivative of that order, up to a constant factor.
func cadLazard(f cadPoly, point []*cadNumber) cadPoly {
	for i := range point {
		for cadVanishes(f, point[:i+1]) {
			if f = f.derivative(i); len(f) == 0 {
				cadFail("a polynomial could not be evaluated at a sample point")
			}
		}
	}
	return f
}

// cadVanishes reports whether f is 0 at the point for all values of the later unknowns.
func cadVanishes(f cadPoly, point []*cadNumber) bool {
	byRest := map[cadExponents]cadPoly{}
	for e, c := range f {
		rest := e
		for i := range point {
			rest[i] = 0
		}
		for i := len(point); i < cadMaxSymbols; i++ {
			e[i] = 0
		}
		if byRest[rest] == nil {
			byRest[rest] = cadPoly{}
		}
		byRest[rest][e] = c
	}
	for _, c := range byRest {
		if cadSign(c, point) != 0 {
			return false
		}
	}
	return true
}

// cadTruncated drops the leading coefficients of f in the next unknown that are 0 at the point, and reduces the others.
func cadTruncated(f cadPoly, point []*cadNumber) cadPoly {
	coeffs := f.coefficients(len(point))
	for len(coeffs) > 1 && cadSign(coeffs[len(coeffs)-1], point) == 0 {
		coeffs = coeffs[:len(coeffs)-1]
	}
	for i, c := range coeffs {
		coeffs[i] = c.reduced(point)
	}
	return cadFromCoefficients(coeffs, len(point))
}

func (s *cadSolver) holds(condition ast.Expr, point []*cadNumber) bool {
	call := condition.(*ast.CallExpr)
	switch call.Callee.Name {
	case ast.AndHead:
		for _, part := range call.Args {
			if !s.holds(part, point) {
				return false
			}
		}
		return true
	case ast.OrHead:
		for _, part := range call.Args {
			if s.holds(part, point) {
				return true
			}
		}
		return false
	}
	c := s.comparisons[call]
	for _, d := range c.domain {
		if cadSign(d, point) == 0 {
			return false // no value
		}
	}
	sign := cadSign(c.num, point) * cadSign(c.den, point)
	switch c.head {
	case ast.LessHead:
		return sign < 0
	case ast.LessEqualHead:
		return sign <= 0
	case ast.GreaterHead:
		return sign > 0
	case ast.GreaterEqualHead:
		return sign >= 0
	case ast.EqualHead:
		return sign == 0
	}
	return sign != 0 // NotEqualHead
}

// cadReader reads quotients of polynomials in the names; divisors collects the numerators of what is divided by.
type cadReader struct {
	names    []string
	source   string
	divisors []cadPoly
}

func (r *cadReader) fraction(e ast.Expr) (num, den cadPoly) {
	one := big.NewRat(1, 1)
	if q, ok := evalNumericRat(e); ok {
		return cadConstant(q), cadConstant(one)
	}
	switch n := e.(type) {
	case *ast.Symbol:
		for i, name := range r.names {
			if n.Name == name {
				return cadSymbol(i), cadConstant(one)
			}
		}
		cadFail("the coefficients have to be rational numbers, and %q also has %s", r.source, n.Name)
	case *ast.UnaryExpr:
		num, den = r.fraction(n.Expr)
		if n.Op == ast.UnaryMinus {
			num = cadPoly{}.plus(num, big.NewRat(-1, 1))
		} else if n.Op != ast.UnaryPlus {
			break
		}
		return num, den
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			k, ok := evalNumericRat(n.Right)
			if !ok || !k.IsInt() || new(big.Rat).Abs(k).Cmp(big.NewRat(cadMaxDegree, 1)) > 0 {
				break
			}
			num, den = r.fraction(n.Left)
			power := int(k.Num().Int64())
			if power <= 0 { // x^0 has no value at 0, as in solve_inequality.go
				r.divisors = append(r.divisors, num)
				num, den, power = den, num, -power
			}
			return num.power(power), den.power(power)
		}
		a, b := r.fraction(n.Left)
		c, d := r.fraction(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			return a.times(d).plus(c.times(b), one), b.times(d)
		case ast.BinarySub:
			return a.times(d).plus(c.times(b), big.NewRat(-1, 1)), b.times(d)
		case ast.BinaryMul:
			return a.times(c), b.times(d)
		case ast.BinaryDiv:
			r.divisors = append(r.divisors, c)
			return a.times(d), b.times(c)
		}
	}
	cadFail("inequalities in several unknowns are solved between quotients of polynomials in %s with rational coefficients, and %q is not one", strings.Join(r.names, ", "), r.source)
	return nil, nil
}
