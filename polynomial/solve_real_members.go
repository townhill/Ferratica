package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
)

// The real members of a solution family (Ferratica-dwbd8).
//
// The unknown is real, and tan(x^2) = 1 gives x = ±sqrt(4*n*pi + pi)/2, which is real for n >= 0
// only. A family A(n) ± B(n)*sqrt(D(n)) with real A, B, D is real exactly where D(n) >= 0, and that is
// stated beside it. Numbers of the form alpha + beta*n (or a quadratic in n) give a bound on n; a D with
// free symbols is stated as it is, "4*n*pi - 4*a + pi >= 0".
//
// A family whose members are written with i (exp(x) = 1 gives 2*i*n*pi), or whose radicand is not real
// (sin(x^2) = 2), is a complex solution set in the sense of x^2 + 1 = 0, and carries no condition.
// Every other family with a radical of the parameter is declined unless its samples are all real.

// integerRange is the set of integers lo <= n <= hi; a nil bound is absent.
type integerRange struct{ lo, hi *big.Int }

const (
	solveMaxDroppedMembers = 8
	solveMaxMemberIndex    = 1 << 30
)

func (s *eqSolver) errRealMembers(f solveFamily) error {
	return fmt.Errorf("%w: only some members of the family %s are real, and which integers %s they belong to was not determined", ErrSolveDeclined, f.text, s.param)
}

// restrictToRealMembers returns f with the condition under which its members are real.
func (s *eqSolver) restrictToRealMembers(f solveFamily) (solveFamily, error) {
	parsed, err := parseStandaloneExpr(f.text)
	if err != nil || !containsVariable(parsed, s.param) || containsVariable(parsed, "i") || containsImaginaryUnit(parsed) {
		return f, nil
	}
	var roots []ast.Expr
	mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		if _, _, ok := splitRadical(n); ok && containsVariable(n, s.param) {
			for _, r := range roots {
				if sameExprAST(r, n) {
					return n
				}
			}
			roots = append(roots, n)
		}
		return n
	})
	if len(roots) == 0 {
		return f, nil
	}
	radicand, isSquareRoot := squareRootArgument(roots[0])
	if len(roots) > 1 || !isSquareRoot || !affineInNode(parsed, roots[0]) {
		if s.symbolic || !s.realAtSamples(f) {
			return f, s.errRealMembers(f)
		}
		return f, nil
	}
	if s.symbolic {
		f.realWhere = ast.Format(radicand) + " >= 0"
		return f, nil
	}
	return s.restrictToNonnegative(f, radicand)
}

// restrictToNonnegative keeps the members with D(n) >= 0, for D of degree at most 2 in n.
func (s *eqSolver) restrictToNonnegative(f solveFamily, radicand ast.Expr) (solveFamily, error) {
	at := func(n *big.Int) ast.Expr {
		return substituteSymbolAST(cloneExprAST(radicand), s.param, ast.NewNumberLiteral(new(big.Rat).SetInt(n)))
	}
	// D(n) = c0 + c1*n + c2*n^2 from its values at 0, 1, -1; the degree is checked exactly.
	if !s.quadraticInParameter(radicand) {
		return f, s.errRealMembers(f)
	}
	var d [3]float64
	for k, n := range []int64{0, 1, -1} {
		v, ok := systemValue(ast.Format(at(big.NewInt(n))), nil)
		if !ok {
			return f, s.errRealMembers(f)
		}
		if math.Abs(imag(v)) > 1e-9*(1+cmplx.Abs(v)) {
			// The radicand is not real: no member is.
			return f, nil
		}
		d[k] = real(v)
	}
	c0, c1, c2 := d[0], (d[1]-d[2])/2, (d[1]+d[2])/2-d[0]
	scale := math.Abs(d[0]) + math.Abs(d[1]) + math.Abs(d[2])
	nonnegative := func(n int64) (bool, error) {
		sign, err := realExprSign(at(big.NewInt(n)))
		return sign >= 0, err
	}
	// crossing is the first integer in direction step at which D has become >= 0.
	crossing := func(guess float64, step int64) (int64, bool) {
		if math.IsNaN(guess) || math.Abs(guess) > solveMaxMemberIndex {
			return 0, false
		}
		n := int64(math.Round(guess)) - 2*step
		if ok, err := nonnegative(n); err != nil || ok {
			return 0, false
		}
		for range 5 {
			n += step
			if ok, err := nonnegative(n); err != nil {
				return 0, false
			} else if ok {
				return n, true
			}
		}
		return 0, false
	}
	var ok bool
	if math.Abs(c2) <= 1e-9*scale {
		if math.Abs(c1) <= 1e-9*scale {
			return f, s.errRealMembers(f)
		}
		step := int64(1)
		if c1 < 0 {
			step = -1
		}
		bound, found := crossing(-c0/c1, step)
		if !found {
			return f, s.errRealMembers(f)
		}
		if step > 0 {
			f.members.lo = big.NewInt(bound)
		} else {
			f.members.hi = big.NewInt(bound)
		}
	} else if f, ok = s.restrictToQuadratic(f, c0, c1, c2, nonnegative, crossing); !ok {
		return f, s.errRealMembers(f)
	}
	f = f.tidy()
	if !s.boundsAgreeWithValues(f) {
		return f, s.errRealMembers(f)
	}
	return f, nil
}

// restrictToQuadratic handles D = c0 + c1*n + c2*n^2 with c2 != 0. For c2 > 0 finitely many integers
// between the roots are excluded; for c2 < 0 the integers between the roots remain.
func (s *eqSolver) restrictToQuadratic(f solveFamily, c0, c1, c2 float64, nonnegative func(int64) (bool, error), crossing func(float64, int64) (int64, bool)) (solveFamily, bool) {
	vertex, disc := -c1/(2*c2), c1*c1-4*c0*c2
	if math.Abs(vertex) > solveMaxMemberIndex {
		return f, false
	}
	if c2 > 0 {
		reach := math.Sqrt(math.Max(disc, 0)) / (2 * c2)
		if reach > solveMaxDroppedMembers {
			return f, false
		}
		for n := int64(math.Floor(vertex-reach)) - 1; n <= int64(math.Ceil(vertex+reach))+1; n++ {
			ok, err := nonnegative(n)
			if err != nil {
				return f, false
			}
			if !ok {
				f.excluded = append(f.excluded[:len(f.excluded):len(f.excluded)], big.NewInt(n))
			}
		}
		return f, true
	}
	if disc <= 0 {
		return f, false
	}
	reach := math.Sqrt(disc) / (-2 * c2)
	lo, okLo := crossing(vertex-reach, 1)
	hi, okHi := crossing(vertex+reach, -1)
	if !okLo || !okHi || lo > hi {
		return f, false
	}
	f.members = integerRange{lo: big.NewInt(lo), hi: big.NewInt(hi)}
	return f, true
}

// tidy moves the bounds past excluded members at them and drops the exclusions outside the range.
func (f solveFamily) tidy() solveFamily {
	excluded := append([]*big.Int(nil), f.excluded...)
	sort.Slice(excluded, func(a, b int) bool { return excluded[a].Cmp(excluded[b]) < 0 })
	lo, hi := f.members.lo, f.members.hi
	for _, n := range excluded {
		if lo != nil && lo.Cmp(n) == 0 {
			lo = new(big.Int).Add(n, big.NewInt(1))
		}
	}
	for j := len(excluded) - 1; j >= 0; j-- {
		if hi != nil && hi.Cmp(excluded[j]) == 0 {
			hi = new(big.Int).Sub(excluded[j], big.NewInt(1))
		}
	}
	f.members, f.excluded = integerRange{lo: lo, hi: hi}, nil
	for j, n := range excluded {
		if f.members.contains(n) && (j == 0 || excluded[j-1].Cmp(n) != 0) {
			f.excluded = append(f.excluded, n)
		}
	}
	return f
}

func (r integerRange) contains(n *big.Int) bool {
	return (r.lo == nil || n.Cmp(r.lo) >= 0) && (r.hi == nil || n.Cmp(r.hi) <= 0)
}

func (f solveFamily) admits(n int64) bool {
	k := big.NewInt(n)
	for _, e := range f.excluded {
		if e.Cmp(k) == 0 {
			return false
		}
	}
	return f.members.contains(k)
}

// firstMember is the admitted parameter value of least size.
func (f solveFamily) firstMember() int64 {
	if lo := f.members.lo; lo != nil && lo.Sign() > 0 {
		return lo.Int64()
	}
	if hi := f.members.hi; hi != nil && hi.Sign() < 0 {
		return hi.Int64()
	}
	for n := int64(0); ; n++ {
		for _, k := range []int64{n, -n} {
			if f.admits(k) {
				return k
			}
		}
	}
}

// quadraticInParameter certifies that the radicand is a polynomial of degree at most 2 in n.
func (s *eqSolver) quadraticInParameter(radicand ast.Expr) bool {
	g := newSpGens()
	p, err := solveConstantPolyIn(ast.Format(radicand), g)
	if err != nil {
		return false
	}
	gi, ok := g.index[s.param]
	if !ok {
		return false
	}
	for j, name := range g.names {
		if j == gi {
			continue
		}
		if parsed, err := parseStandaloneExpr(name); g.inverse[j] || err != nil || containsVariable(parsed, s.param) {
			return false
		}
	}
	_, degree := spCoefficientsIn(p, gi)
	return degree <= 2
}

// memberIsReal evaluates one member; known is false when it has no value.
func (s *eqSolver) memberIsReal(f solveFamily, n int64) (isReal, known bool) {
	v, ok := systemValue(f.text, map[string]complex128{s.param: complex(float64(n), 0)})
	if !ok {
		return false, false
	}
	return isNumericallyReal(v), true
}

func isNumericallyReal(v complex128) bool {
	return math.Abs(imag(v)) <= 1e-9*(1+cmplx.Abs(v))
}

func (s *eqSolver) realAtSamples(f solveFamily) bool {
	for _, n := range []int64{0, 1, -1, 2, -2, 3, -3, 10, -10, 101, -101, 1009, -1009} {
		if isReal, known := s.memberIsReal(f, n); !known || !isReal {
			return false
		}
	}
	return true
}

// boundsAgreeWithValues evaluates the members at and beside the bounds. This also shows that the
// terms beside the radical are real.
func (s *eqSolver) boundsAgreeWithValues(f solveFamily) bool {
	samples := []int64{0, 1, -1, 2, -2, 10, -10}
	for _, bound := range append([]*big.Int{f.members.lo, f.members.hi}, f.excluded...) {
		if bound != nil {
			samples = append(samples, bound.Int64()-1, bound.Int64(), bound.Int64()+1)
		}
	}
	for _, n := range samples {
		if !f.admits(n) {
			continue
		}
		if isReal, known := s.memberIsReal(f, n); !known || !isReal {
			return false
		}
	}
	return true
}

func splitRadical(e ast.Expr) (radicand, exponent ast.Expr, ok bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && (strings.EqualFold(n.Callee.Name, "sqrt") || strings.EqualFold(n.Callee.Name, "cbrt")) {
			return n.Args[0], nil, true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if q, rational := evalNumericRationalConstant(n.Right); !rational || !q.IsInt() {
				return n.Left, n.Right, true
			}
		}
	}
	return nil, nil, false
}

// affineInNode reports that node enters expr once, through sums, products and numerators only.
func affineInNode(expr, node ast.Expr) bool {
	count := func(e ast.Expr) int {
		n := 0
		mapExprAST(e, func(x ast.Expr) ast.Expr {
			if sameExprAST(x, node) {
				n++
			}
			return x
		})
		return n
	}
	if count(expr) != 1 {
		return false
	}
	for !sameExprAST(expr, node) {
		switch n := expr.(type) {
		case *ast.UnaryExpr:
			expr = n.Expr
		case *ast.BinaryExpr:
			switch {
			case n.Op == ast.BinaryPow || n.Op == ast.BinaryDiv && count(n.Right) > 0:
				return false
			case count(n.Left) > 0:
				expr = n.Left
			default:
				expr = n.Right
			}
		default:
			return false
		}
	}
	return true
}

// holdsForEveryUnknownAt looks for real values of the free symbols, of every combination of signs, at
// which f vanishes for every x: sqrt(a^2)*x = a*x holds identically for a > 0, so [0] is not its
// solution set. Only radicals and absolute values of the symbols alone make the sign matter.
func holdsForEveryUnknownAt(f ast.Expr, x string) (at string, holds bool) {
	const maxSymbols = 6
	signed := map[string]bool{}
	mapExprAST(f, func(n ast.Expr) ast.Expr {
		radicand, _, isRadical := splitRadical(n)
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 && (isAbsLikeName(call.Callee.Name) || isSignLikeName(call.Callee.Name)) {
			radicand, isRadical = call.Args[0], true
		}
		if isRadical {
			collectSymbolNames(radicand, signed)
		}
		return n
	})
	var names []string
	symbols := map[string]bool{}
	collectSymbolNames(f, symbols)
	hasSigned := false
	for _, name := range sortedKeys(symbols) {
		if name != x && name != "e" && name != "pi" && name != "i" {
			names = append(names, name)
			hasSigned = hasSigned || signed[name]
		}
	}
	if !hasSigned || len(names) > maxSymbols {
		return "", false
	}
	f = absAndSignAsRadicals(f)
	for signs := range 1 << len(names) {
		point, shown := map[string]complex128{}, make([]string, len(names))
		for k, name := range names {
			value := 0.61 + 0.37*float64(k+1)
			if signs>>k&1 == 1 {
				value = -value
			}
			point[name], shown[k] = complex(value, 0), fmt.Sprintf("%s = %.2f", name, value)
		}
		if vanishesAtEverySample(f, x, point) {
			return strings.Join(shown, ", "), true
		}
	}
	return "", false
}

func vanishesAtEverySample(f ast.Expr, x string, point map[string]complex128) bool {
	defined := 0
	for _, at := range identitySamplePoints {
		point[x] = complex(at, 0)
		text := ast.Format(f)
		v, ok := constantAnswerValue(text, point)
		if !ok {
			continue
		}
		switch solveAgainstZero(text, point, v) {
		case zeroNoValue:
			continue
		case zeroHolds:
			defined++
		default:
			return false
		}
	}
	return defined > 0
}

// absAndSignAsRadicals writes |u| as sqrt(u^2) for the evaluator, which has no abs; u is real here.
func absAndSignAsRadicals(f ast.Expr) ast.Expr {
	return mapExprAST(f, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			return n
		}
		size := ast.NewCall("sqrt", ast.NewPower(call.Args[0], ast.NewNumberLiteral(big.NewRat(2, 1))))
		switch {
		case isAbsLikeName(call.Callee.Name):
			return size
		case isSignLikeName(call.Callee.Name):
			return ast.NewDiv(call.Args[0], size)
		}
		return n
	})
}
