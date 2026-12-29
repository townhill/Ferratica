package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"unicode"

	"ferratica/ast"
)

// Inequalities in one real unknown between quotients of polynomials with rational coefficients.
//
// Each comparison is N/D compared with 0. The real zeros of every N, of every D and of every denominator as it was written split
// the line into open intervals on which no sign changes, by the intermediate value theorem. A condition is therefore decided at
// one rational point of each interval, and at each zero: there N/D is 0 when the irreducible factor of the zero divides N, it
// has no value when the factor divides a denominator, and else it has the sign of the interval beside it. All decisions are made
// in exact arithmetic; the zeros are kept apart by isolating intervals (Sturm), and written in radicals.

// inequalityMaxDegree bounds the degree of the polynomials (CLAUDE.md §7): their factorization and the isolation of the roots
// are exact, and a larger system is declined.
const inequalityMaxDegree = 60

// HasInequality reports a comparison other than = in a text, outside of the arguments of functions: piecewise has conditions of
// its own. "x!=6" is the equation x! = 6, as in the other commands, and "x != 6" is an inequality.
func HasInequality(text string) bool {
	depth := 0 // of the parentheses of functions, and those inside of them
	for i := 0; i < len(text); i++ {
		switch c := text[i]; {
		case c == '(' && (depth > 0 || i > 0 && (text[i-1] == '_' || unicode.IsLetter(rune(text[i-1])) || unicode.IsDigit(rune(text[i-1])))):
			depth++
		case c == ')' && depth > 0:
			depth--
		case depth > 0:
		case c == '<' || c == '>':
			return true
		case c == '!' && i > 0 && text[i-1] == ' ' && strings.HasPrefix(text[i:], "!="):
			return true
		}
	}
	return false
}

// inequalityComparison is num/den compared with 0; domain are the denominators as they were written.
type inequalityComparison struct {
	head     string
	num, den []*big.Rat
	domain   [][]*big.Rat
}

// inequalityRoot is a real zero of an irreducible factor, inside of [lo, hi] and alone there.
type inequalityRoot struct {
	factor []*big.Rat
	index  int // among the real zeros of the factor, in increasing order
	lo, hi *big.Rat
}

// SolveInequalitiesString solves conditions on one unknown, all of which have to hold. The solution is a list of intervals and
// points in increasing order, such as "9/11 < s < 10/11"; it is empty when there is none, and "s real" when all numbers solve it.
//
// Conditions with exp, log, roots, abs or circular functions go to solve_inequality_real.go; a periodic solution is
// then written with an integer n, which SolveRealInequalities names.
func SolveInequalitiesString(conditions []string, variable string) ([]string, error) {
	found, err := SolveRealInequalities(conditions, variable)
	if err != nil {
		return nil, err
	}
	return found.Solutions, nil
}

// solveRationalInequalities solves conditions between quotients of polynomials with rational coefficients.
func solveRationalInequalities(conditions []string, variable string) ([]string, error) {
	var parsed []ast.Expr
	comparisons := map[*ast.CallExpr]*inequalityComparison{}
	for _, text := range conditions {
		condition, err := readInequality(text)
		if err != nil {
			return nil, err
		}
		if err := collectComparisons(condition, text, variable, comparisons); err != nil {
			return nil, err
		}
		parsed = append(parsed, condition)
	}
	roots, err := inequalityRoots(comparisons)
	if err != nil {
		return nil, err
	}
	samples := inequalitySamples(roots)
	holds := func(point *big.Rat, zero []*big.Rat) bool {
		for _, condition := range parsed {
			if !inequalityHolds(condition, comparisons, point, zero) {
				return false
			}
		}
		return true
	}
	// Cells: interval 0, root 0, interval 1, root 1, ..., interval n.
	cells := make([]bool, 2*len(roots)+1)
	for i := range cells {
		if i%2 == 0 {
			cells[i] = holds(samples[i/2], nil)
		} else {
			cells[i] = holds(samples[i/2], roots[i/2].factor)
		}
	}
	bound := func(i int) (string, error) { return inequalityRootText(roots[i], variable) }
	var out []string
	for i := 0; i < len(cells); i++ {
		if !cells[i] {
			continue
		}
		last := i
		for last+1 < len(cells) && cells[last+1] {
			last++
		}
		text, err := inequalityPiece(i, last, len(roots), variable, bound)
		if err != nil {
			return nil, err
		}
		out = append(out, text)
		i = last
	}
	return out, nil
}

// inequalityPiece writes the cells first..last.
func inequalityPiece(first, last, roots int, variable string, bound func(int) (string, error)) (string, error) {
	if first == last && first%2 == 1 {
		value, err := bound(first / 2)
		return variable + " = " + value, err
	}
	below, above := "", ""
	if first > 0 {
		sign, i := " < ", first/2-1
		if first%2 == 1 {
			sign, i = " <= ", first/2
		}
		value, err := bound(i)
		if err != nil {
			return "", err
		}
		below = value + sign
	}
	if last < 2*roots {
		sign := " < "
		if last%2 == 1 {
			sign = " <= "
		}
		value, err := bound(last / 2)
		if err != nil {
			return "", err
		}
		above = sign + value
	}
	switch {
	case below == "" && above == "":
		return variable + " real", nil
	case above == "":
		value, sign, _ := strings.Cut(strings.TrimSuffix(below, " "), " <")
		return variable + " >" + sign + " " + value, nil
	}
	return below + variable + above, nil
}

// readInequality reads one condition: a comparison, a chain such as 0 < x < 1, or several with "and" and "or".
func readInequality(text string) (ast.Expr, error) {
	e, err := parseStandaloneExpr("piecewise(1, " + text + ", 0)")
	if err != nil {
		return nil, fmt.Errorf("cannot read the condition %q: %v", text, err)
	}
	call, ok := e.(*ast.CallExpr)
	if !ok || !ast.IsPiecewiseCall(e) || len(call.Args) != 3 {
		return nil, fmt.Errorf("%q is not a condition such as x^2 > 1", text)
	}
	return call.Args[1], nil
}

func collectComparisons(condition ast.Expr, text, variable string, out map[*ast.CallExpr]*inequalityComparison) error {
	call, ok := condition.(*ast.CallExpr)
	if !ok || call.Callee == nil {
		return fmt.Errorf("%q is not a condition such as x^2 > 1", text)
	}
	if call.Callee.Name == ast.AndHead || call.Callee.Name == ast.OrHead {
		for _, part := range call.Args {
			if err := collectComparisons(part, text, variable, out); err != nil {
				return err
			}
		}
		return nil
	}
	if len(call.Args) != 2 {
		return fmt.Errorf("%q is not a condition such as x^2 > 1", text)
	}
	c := &inequalityComparison{head: call.Callee.Name}
	difference := ast.NewSub(call.Args[0], call.Args[1])
	symbols := map[string]bool{}
	collectSymbolNames(difference, symbols)
	delete(symbols, variable)
	if len(symbols) > 0 {
		return declineCommand("an inequality is solved for one unknown with rational coefficients, and %q also has %s", text, strings.Join(sortedKeys(symbols), ", "))
	}
	num, den, err := dsRPQuotientFromAST(difference, variable)
	if err != nil {
		return declineCommand("an inequality is solved between quotients of polynomials in %s with rational coefficients (exponents up to %d), and %q is not one", variable, dsolvePolynomialMaxDegree, text)
	}
	c.num, c.den = dsRPTrim(num), dsRPTrim(den)
	if c.domain, err = writtenDenominators(difference, variable); err != nil {
		return declineCommand("a denominator in %q could not be read", text)
	}
	degree := len(c.num) + len(c.den)
	for _, d := range c.domain {
		degree += len(d)
	}
	if degree > inequalityMaxDegree {
		return declineCommand("the polynomials in %q have together a degree above %d", text, inequalityMaxDegree)
	}
	out[call] = c
	return nil
}

// writtenDenominators are the numerators of all divisors in e: where one is 0, e has no value, also when it cancels.
func writtenDenominators(e ast.Expr, variable string) (out [][]*big.Rat, err error) {
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		b, ok := n.(*ast.BinaryExpr)
		if !ok {
			return n
		}
		divisor := b.Right
		if b.Op == ast.BinaryPow {
			if k, ok := evalNumericRat(b.Right); !ok || k.Sign() > 0 {
				return n
			}
			divisor = b.Left // x^(-2), and x^0
		} else if b.Op != ast.BinaryDiv {
			return n
		}
		num, _, readErr := dsRPQuotientFromAST(divisor, variable)
		if readErr != nil {
			err = readErr
		} else if num = dsRPTrim(num); len(num) != 1 {
			out = append(out, num)
		}
		return n
	})
	return out, err
}

// inequalityRoots are the real zeros of all polynomials, in increasing order and with disjoint isolating intervals.
func inequalityRoots(comparisons map[*ast.CallExpr]*inequalityComparison) ([]inequalityRoot, error) {
	factors := map[string][]*big.Rat{}
	add := func(p []*big.Rat) error {
		if len(p) < 2 {
			return nil
		}
		irreducible, err := cvFactorQ(p)
		if err != nil {
			return declineCommand("%s was not factored: %v", dsolvePolyText(p, "x"), err)
		}
		for _, f := range irreducible {
			factors[dsRPKey(f)] = f
		}
		return nil
	}
	for _, c := range comparisons {
		for _, p := range append([][]*big.Rat{c.num, c.den}, c.domain...) {
			if err := add(p); err != nil {
				return nil, err
			}
		}
	}
	var roots []inequalityRoot
	for _, f := range factors {
		intervals, err := isolateRealRootIntervals(polyOverFieldFromRatCoeffs(f, "x"))
		if err != nil {
			return nil, declineCommand("the real zeros of %s were not separated: %v", dsolvePolyText(f, "x"), err)
		}
		sort.Slice(intervals, func(i, j int) bool { return intervals[i].Lo.Cmp(intervals[j].Lo) < 0 })
		for i, interval := range intervals {
			roots = append(roots, inequalityRoot{factor: f, index: i, lo: new(big.Rat).Set(interval.Lo), hi: new(big.Rat).Set(interval.Hi)})
		}
	}
	// Different irreducible polynomials have no common zero, so that halving the intervals separates all of them.
	for i := range roots {
		for j := range roots[:i] {
			for roots[i].lo.Cmp(roots[j].hi) <= 0 && roots[j].lo.Cmp(roots[i].hi) <= 0 {
				roots[i].halve()
				roots[j].halve()
			}
		}
	}
	sort.Slice(roots, func(i, j int) bool { return roots[i].hi.Cmp(roots[j].lo) < 0 })
	return roots, nil
}

// halve keeps the half of the interval that has the zero. An irreducible factor of degree above 1 is not 0 at a rational point.
func (r *inequalityRoot) halve() {
	if r.lo.Cmp(r.hi) == 0 {
		return
	}
	middle := new(big.Rat).Add(r.lo, r.hi)
	middle.Mul(middle, halfRat)
	switch at := evalPolyAtRat(r.factor, middle).Sign(); {
	case at == 0:
		r.lo, r.hi = middle, new(big.Rat).Set(middle)
	case at == evalPolyAtRat(r.factor, r.lo).Sign():
		r.lo = middle
	default:
		r.hi = middle
	}
}

// inequalitySamples is one rational point between any two neighbours, and one on either side of all zeros.
func inequalitySamples(roots []inequalityRoot) []*big.Rat {
	if len(roots) == 0 {
		return []*big.Rat{new(big.Rat)}
	}
	one := big.NewRat(1, 1)
	out := []*big.Rat{new(big.Rat).Sub(roots[0].lo, one)}
	for i := 1; i < len(roots); i++ {
		middle := new(big.Rat).Add(roots[i-1].hi, roots[i].lo)
		out = append(out, middle.Mul(middle, halfRat))
	}
	return append(out, new(big.Rat).Add(roots[len(roots)-1].hi, one))
}

// inequalityHolds decides a condition at the point, or, when zero is given, at the zero of that factor beside the point.
func inequalityHolds(condition ast.Expr, comparisons map[*ast.CallExpr]*inequalityComparison, point *big.Rat, zero []*big.Rat) bool {
	call := condition.(*ast.CallExpr)
	switch call.Callee.Name {
	case ast.AndHead:
		for _, part := range call.Args {
			if !inequalityHolds(part, comparisons, point, zero) {
				return false
			}
		}
		return true
	case ast.OrHead:
		for _, part := range call.Args {
			if inequalityHolds(part, comparisons, point, zero) {
				return true
			}
		}
		return false
	}
	c := comparisons[call]
	for _, d := range append([][]*big.Rat{c.den}, c.domain...) {
		if len(d) == 0 || zero != nil && len(dsRPRem(d, zero)) == 0 {
			return false // no value
		}
	}
	sign := 0
	if len(c.num) > 0 && (zero == nil || len(dsRPRem(c.num, zero)) > 0) {
		sign = evalPolyAtRat(c.num, point).Sign() * evalPolyAtRat(c.den, point).Sign()
	}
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

// inequalityRootText writes a zero exactly.
func inequalityRootText(r inequalityRoot, variable string) (string, error) {
	if len(r.factor) == 2 {
		return formatRat(new(big.Rat).Neg(new(big.Rat).Quo(r.factor[0], r.factor[1]))), nil
	}
	if len(r.factor) == 3 { // -b/2 -+ sqrt(b^2/4 - c)
		p := dsRPMonic(r.factor)
		centre := new(big.Rat).Mul(p[1], big.NewRat(-1, 2))
		square := new(big.Rat).Mul(centre, centre)
		root, _ := dsSqrtRat(square.Sub(square, p[0]))
		sign := "-"
		if r.index == 1 {
			sign = "+"
		}
		switch {
		case centre.Sign() != 0:
			return formatRat(centre) + " " + sign + " " + root, nil
		case sign == "-":
			return "-" + root, nil
		}
		return root, nil
	}
	if text, ok := threeRealCubicRoot(r); ok {
		return text, nil
	}
	ordered, err := signHigherDegreeOrderedRootsAST(polyOverFieldFromRatCoeffs(r.factor, variable), variable)
	if err != nil || r.index >= len(ordered) {
		// The real roots come first in the order of RootOf, and r.index counts them from the smallest one.
		if len(r.factor)-1 <= rootOrderMaxDegree {
			return rootNumberText(r.factor, r.index), nil
		}
		return "", declineCommand("a bound of the solution is a zero of %s, which was not written with roots", dsolvePolyText(dsRPPrimitive(r.factor), variable))
	}
	if q := ordered[r.index].rationalRoot; q != nil {
		return formatRat(q), nil
	}
	return ast.Format(dsolveFoldConstants(ordered[r.index].rootAST)), nil
}

// threeRealCubicRoot writes a zero of a cubic with three real zeros without complex numbers. For x = c + t with t^3 + p*t + q = 0,
// p < 0, the substitution t = 2*s*cos(u), s = sqrt(-p/3), gives cos(3*u) = -q/(2*s^3) by 4*cos(u)^3 - 3*cos(u) = cos(3*u).
// With u = arccos(-q/(2*s^3))/3 in [0, pi/3] the zeros are 2*s*cos(u - 4*pi/3) < 2*s*cos(u - 2*pi/3) < 2*s*cos(u).
func threeRealCubicRoot(r inequalityRoot) (string, bool) {
	if len(r.factor) != 4 {
		return "", false
	}
	f := dsRPMonic(r.factor)
	c := new(big.Rat).Mul(f[2], big.NewRat(-1, 3))
	q := evalPolyAtRat(f, c)
	p := evalPolyAtRat(dsRPDeriv(f), c)
	discriminant := new(big.Rat).Mul(big.NewRat(-4, 1), new(big.Rat).Mul(p, new(big.Rat).Mul(p, p)))
	if discriminant.Sub(discriminant, new(big.Rat).Mul(big.NewRat(27, 1), new(big.Rat).Mul(q, q))).Sign() <= 0 {
		return "", false
	}
	square := new(big.Rat).Mul(p, big.NewRat(-1, 3))    // s^2
	cosine2 := new(big.Rat).Quo(new(big.Rat).Mul(q, q), // (q/(2*s^3))^2
		new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(square, new(big.Rat).Mul(square, square))))
	argument, _ := dsSqrtRat(cosine2)
	if q.Sign() > 0 {
		argument = "-" + argument
	}
	size, _ := dsSqrtRat(new(big.Rat).Mul(big.NewRat(4, 1), square)) // 2*s
	text := size + "*cos(arccos(" + argument + ")/3" + [3]string{" - 4*pi/3", " - 2*pi/3", ""}[r.index] + ")"
	if angle, ok := arccosOfSquareRoot(cosine2, q.Sign() > 0); ok {
		// 3*u is a rational multiple of pi: the angle u - 2*pi*k/3, with cos(-v) = cos(v).
		angle.Quo(angle, big.NewRat(3, 1)).Add(angle, big.NewRat(int64(2*r.index-4), 3)).Abs(angle)
		text = size + "*cos(" + TidyDisplayString("("+formatRat(angle)+")*pi") + ")"
	}
	text = strings.TrimPrefix(text, "1*")
	if c.Sign() != 0 {
		text = formatRat(c) + " + " + text
	}
	return text, true
}

// arccosOfSquareRoot is arccos(±sqrt(square))/pi where that is rational: the square of the cosine of a rational multiple of pi is rational
// only for 0, 1/4, 1/2, 3/4 and 1 (Niven's theorem, for cos(2*u) = 2*cos(u)^2 - 1).
func arccosOfSquareRoot(square *big.Rat, negative bool) (*big.Rat, bool) {
	for quarters, turn := range []*big.Rat{big.NewRat(1, 2), big.NewRat(1, 3), big.NewRat(1, 4), big.NewRat(1, 6), new(big.Rat)} {
		if square.Cmp(big.NewRat(int64(quarters), 4)) != 0 {
			continue
		}
		if negative {
			return turn.Sub(big.NewRat(1, 1), turn), true
		}
		return turn, true
	}
	return nil, false
}

// CheckInequality reports a condition that cannot be read.
func CheckInequality(text string) error {
	_, err := readInequality(text)
	return err
}
