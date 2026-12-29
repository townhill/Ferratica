package polynomial

import (
	"errors"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Inequalities in one real unknown with exp, log, roots, abs and the circular functions.
//
// Each comparison is f compared with 0, where f is continuous on its real domain. The domain is what the functions in
// f need: a positive argument of log, a nonnegative radicand, a divisor that is not 0. The critical points are all
// real zeros of f and all real zeros of those arguments, radicands and divisors. On an open interval between
// neighbouring critical points f has a value everywhere or nowhere, and where it has one its sign does not change
// (intermediate value theorem). A condition is therefore decided at one rational point of each interval, and at each
// critical point by itself.
//
// The zeros come from SolveEquationString, restricted to the real ones, so the set is complete or the inequality is
// declined. Every sign, and the order of the critical points, is proved by enclosures (solve_ball_signs.go); a ball
// that holds 0 at a point that is not a known zero declines the inequality.
//
// When the unknown occurs only in sin, cos, tan, cot, sec and csc of k*x + c with rational k, every f has the period
// T = 2*pi/g, g the greatest common divisor of the k (of 2*k for tan and cot, whose period is pi/k). The conditions are then decided on one window [w, w + T) with a
// rational w that is not a critical point, and the solution is that of the window moved by T*n for every integer n.

// errNoRealInequality says that a condition is not of the kind that this file solves.
var errNoRealInequality = errors.New("not an inequality of this kind")

// inequalityMaxPoints bounds the critical points (CLAUDE.md §7); more are declined.
const inequalityMaxPoints = 64

// InequalitySolution is the solution of conditions on one real unknown: intervals and points in increasing order.
// With Parameters, an integer n, each entry stands for all n.
type InequalitySolution struct {
	Solutions  []string
	Parameters []string
}

// SolveRealInequalities is SolveInequalitiesString with the integer parameter of a periodic solution.
func SolveRealInequalities(conditions []string, variable string) (*InequalitySolution, error) {
	solutions, err := solveRationalInequalities(conditions, variable)
	if err == nil {
		return &InequalitySolution{Solutions: solutions}, nil
	}
	if inequalitiesAreRational(conditions, variable) {
		return nil, err // the reason of the exact method for polynomials stands
	}
	found, realErr := solveRealInequalities(conditions, variable)
	switch {
	case realErr == nil:
		return found, nil
	case errors.Is(realErr, errNoRealInequality):
		return nil, err
	}
	return nil, realErr
}

type guardKind int

const (
	guardPositive guardKind = iota
	guardNonnegative
	guardNonzero
)

type realGuard struct {
	expr ast.Expr
	kind guardKind
}

type realComparison struct {
	head   string
	f      ast.Expr
	guards []realGuard // inner ones first
}

type realPoint struct {
	value  ast.Expr
	text   string
	lo, hi *big.Rat
	zeroOf map[string]bool // the expressions, as ast.Format writes them, that are 0 here
}

type realInequalities struct {
	x           string
	comparisons map[*ast.CallExpr]*realComparison
	points      []*realPoint
}

var realPeriodicNames = map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}

// guardsOf lists what e needs to have a real value, the inner needs first.
func (r *realInequalities) guardsOf(e ast.Expr, out *[]realGuard) error {
	if !containsVariable(e, r.x) {
		return nil
	}
	switch n := e.(type) {
	case *ast.Symbol, *ast.NumberLiteral:
		return nil
	case *ast.UnaryExpr:
		return r.guardsOf(n.Expr, out)
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			if err := r.guardsOf(n.Left, out); err != nil {
				return err
			}
			if err := r.guardsOf(n.Right, out); err != nil {
				return err
			}
			if n.Op == ast.BinaryDiv && containsVariable(n.Right, r.x) {
				*out = append(*out, realGuard{n.Right, guardNonzero})
			}
			return nil
		}
		if containsVariable(n.Right, r.x) {
			if containsVariable(n.Left, r.x) {
				return declineCommand("a power with %s in base and exponent is not compared", r.x)
			}
			if sign, verdict := solveBallSign(n.Left); verdict != signProved || sign <= 0 || !provedRealConstant(n.Left) {
				return declineCommand("the base %s of a power is not proved positive", ast.Format(n.Left))
			}
			return r.guardsOf(n.Right, out)
		}
		if err := r.guardsOf(n.Left, out); err != nil {
			return err
		}
		k, ok := evalNumericRat(n.Right)
		switch {
		case !ok:
			return declineCommand("the exponent %s is not a rational number", ast.Format(n.Right))
		case k.IsInt() && k.Sign() < 0:
			*out = append(*out, realGuard{n.Left, guardNonzero})
		case k.IsInt():
		case k.Sign() < 0:
			*out = append(*out, realGuard{n.Left, guardPositive})
		default:
			*out = append(*out, realGuard{n.Left, guardNonnegative})
		}
		return nil
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return declineCommand("%s is not compared", ast.Format(e))
		}
		arg := n.Args[0]
		if err := r.guardsOf(arg, out); err != nil {
			return err
		}
		switch n.Callee.Name {
		case "exp", "abs", "sin", "cos", "sinh", "cosh", "tanh", "arctan", "atan":
		case "log", "ln":
			*out = append(*out, realGuard{arg, guardPositive})
		case "sqrt":
			*out = append(*out, realGuard{arg, guardNonnegative})
		case "tan", "sec":
			*out = append(*out, realGuard{ast.NewCall("cos", arg), guardNonzero})
		case "cot", "csc":
			*out = append(*out, realGuard{ast.NewCall("sin", arg), guardNonzero})
		default:
			return declineCommand("an inequality with %s of the unknown is not solved", n.Callee.Name)
		}
		return nil
	}
	return declineCommand("%s is not compared", ast.Format(e))
}

func (r *realInequalities) collect(condition ast.Expr, text string) error {
	call, ok := condition.(*ast.CallExpr)
	if !ok || call.Callee == nil {
		return errNoRealInequality
	}
	if call.Callee.Name == ast.AndHead || call.Callee.Name == ast.OrHead {
		for _, part := range call.Args {
			if err := r.collect(part, text); err != nil {
				return err
			}
		}
		return nil
	}
	if len(call.Args) != 2 {
		return errNoRealInequality
	}
	c := &realComparison{head: call.Callee.Name, f: ast.NewSub(call.Args[0], call.Args[1])}
	for _, name := range freeSymbols(c.f) {
		if name != r.x {
			return errNoRealInequality // solve_inequality_cases.go
		}
	}
	if err := r.guardsOf(c.f, &c.guards); err != nil {
		return err
	}
	r.comparisons[call] = c
	return nil
}

// realZeros are the real zeros of e as SolveEquationString finds them: a complete list, or an error.
func (r *realInequalities) realZeros(e ast.Expr) (*SolveResult, error) {
	text := ast.Format(e)
	if !containsVariable(e, r.x) {
		zero, err := solveDecideZero(text)
		switch {
		case err != nil:
			return nil, declineCommand("whether %s is 0 is not decided: %v", text, err)
		case zero:
			return nil, declineCommand("%s is 0 for every %s", text, r.x)
		}
		return &SolveResult{}, nil
	}
	res, err := SolveEquationString(text+" = 0", r.x)
	if err != nil {
		var realErr error
		if res, realErr = SolveRealEquationString(text+" = 0", r.x); realErr != nil {
			if !errors.Is(realErr, ErrNoRealMethod) {
				err = realErr
			}
			return nil, declineCommand("the real zeros of %s are not all known, so the inequality is not decided (%v); nsolve finds zeros numerically", text, err)
		}
	}
	if err := res.UseRealSolutions(); err != nil {
		return nil, declineCommand("the real zeros of %s were not separated from the complex ones: %v", text, err)
	}
	if !res.isReal {
		res.Assume(r.x, []string{r.x + " real"})
	}
	res = res.withoutComplexFamilies()
	for i, condition := range res.Conditions {
		if condition != "" {
			return nil, declineCommand("whether %s is a real zero of %s is not decided (%s)", res.Solutions[i], text, condition)
		}
	}
	return res, nil
}

// withoutComplexFamilies drops the solutions such as arcsin(2) + 2*n*pi, whose condition is that they are real: the
// value at n = 0 is proved not to be real, and the rest is a real multiple of the integer n.
func (r *SolveResult) withoutComplexFamilies() *SolveResult {
	out := *r
	out.Solutions, out.Conditions, out.members = []string{}, []string{}, nil
	for i, solution := range r.Solutions {
		if strings.HasSuffix(r.Conditions[i], " real") && familyIsNotReal(solution, r.Parameters) {
			continue
		}
		out.Solutions, out.Conditions = append(out.Solutions, solution), append(out.Conditions, r.Conditions[i])
		if i < len(r.members) {
			out.members = append(out.members, r.members[i])
		}
	}
	if len(out.Solutions) == 0 {
		out.Parameters = []string{}
	}
	return &out
}

func familyIsNotReal(solution string, parameters []string) bool {
	e, err := parseStandaloneExpr(solution)
	if err != nil || len(parameters) != 1 {
		return false
	}
	n := parameters[0]
	at := func(k int64) ast.Expr { return substituteSymbolAST(e, n, lambertNumber(k)) }
	text, err := SimplifyAutoString(ast.Format(ast.NewSub(at(1), at(0)))) // without the constant that is not real
	if err != nil {
		return false
	}
	step, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	linear := ast.NewSub(e, ast.NewAdd(at(0), ast.NewMul(ast.NewVariable(n), step)))
	_, verdict := solveBallSign(at(0))
	return verdict == signNotReal && provedRealConstant(step) && solveProvedZero(ast.Format(linear))
}

// zeroSets are the zeros of every f and of every guard, by the text of the expression.
func (r *realInequalities) zeroSets() (map[string]*SolveResult, error) {
	sets := map[string]*SolveResult{}
	add := func(e ast.Expr) error {
		key := ast.Format(e)
		if sets[key] != nil {
			return nil
		}
		res, err := r.realZeros(e)
		sets[key] = res
		return err
	}
	for _, c := range r.comparisons {
		if err := add(c.f); err != nil {
			return nil, err
		}
		for _, g := range c.guards {
			if err := add(g.expr); err != nil {
				return nil, err
			}
		}
	}
	return sets, nil
}

// addPoint records a zero of the expression key. Its enclosure is disjoint from those of the other points, or it is
// proved to be one of them.
func (r *realInequalities) addPoint(value ast.Expr, text, key string) error {
	if _, verdict := solveBallSign(value); verdict == signNotReal || verdict == signNoValue {
		return declineCommand("the zero %s is not a real number", text) // SolveResult.Assume should have dropped it
	}
	lo, hi, ok := solveBallEnds(value)
	if !ok || lo.IsInf() || hi.IsInf() {
		return declineCommand("the zero %s was not enclosed", text)
	}
	p := &realPoint{value: value, text: text, zeroOf: map[string]bool{key: true}}
	p.lo, _ = lo.Rat(nil)
	p.hi, _ = hi.Rat(nil)
	for _, q := range r.points {
		if p.hi.Cmp(q.lo) < 0 || q.hi.Cmp(p.lo) < 0 {
			continue
		}
		if q.text == text || solveProvedZero(ast.Format(ast.NewSub(value, q.value))) {
			q.zeroOf[key] = true
			return nil
		}
		return declineCommand("the zeros %s and %s are not told apart", q.text, text)
	}
	if r.points = append(r.points, p); len(r.points) > inequalityMaxPoints {
		return declineCommand("the conditions have more than %d critical points", inequalityMaxPoints)
	}
	return nil
}

// realPlace is a rational number, or a critical point.
type realPlace struct {
	sample *big.Rat
	point  *realPoint
}

// signAt is the proved sign of e at the place.
func (r *realInequalities) signAt(e ast.Expr, at realPlace) (int, error) {
	value := ast.Expr(nil)
	if at.point != nil {
		if at.point.zeroOf[ast.Format(e)] {
			return 0, nil
		}
		value = at.point.value
	} else {
		value = ast.NewNumberLiteral(at.sample)
	}
	sign, verdict := solveBallSign(substituteSymbolAST(e, r.x, value))
	if verdict != signProved {
		return 0, declineCommand("the sign of %s at %s = %s is not proved", ast.Format(e), r.x, lambertShow(value))
	}
	return sign, nil
}

func (r *realInequalities) holds(condition ast.Expr, at realPlace) (bool, error) {
	call := condition.(*ast.CallExpr)
	if head := call.Callee.Name; head == ast.AndHead || head == ast.OrHead {
		for _, part := range call.Args {
			ok, err := r.holds(part, at)
			if err != nil || ok == (head == ast.OrHead) {
				return ok, err
			}
		}
		return head == ast.AndHead, nil
	}
	c := r.comparisons[call]
	for _, g := range c.guards {
		sign, err := r.signAt(g.expr, at)
		if err != nil {
			return false, err
		}
		if sign == 0 && g.kind != guardNonnegative || sign < 0 && g.kind != guardNonzero {
			return false, nil // no real value
		}
	}
	sign, err := r.signAt(c.f, at)
	if err != nil {
		return false, err
	}
	switch c.head {
	case ast.LessHead:
		return sign < 0, nil
	case ast.LessEqualHead:
		return sign <= 0, nil
	case ast.GreaterHead:
		return sign > 0, nil
	case ast.GreaterEqualHead:
		return sign >= 0, nil
	case ast.EqualHead:
		return sign == 0, nil
	}
	return sign != 0, nil
}

func (r *realInequalities) allHold(parsed []ast.Expr, at realPlace) (bool, error) {
	for _, condition := range parsed {
		if ok, err := r.holds(condition, at); err != nil || !ok {
			return false, err
		}
	}
	return true, nil
}

// rationalBetween is a rational number with a small denominator strictly between lo and hi.
func rationalBetween(lo, hi *big.Rat) (*big.Rat, bool) {
	if lo.Cmp(hi) >= 0 {
		return nil, false
	}
	middle := new(big.Rat).Add(lo, hi)
	middle.Mul(middle, halfRat)
	for k := uint(0); k <= 64; k += 2 {
		scale := new(big.Int).Lsh(big.NewInt(1), k)
		scaled := new(big.Rat).Mul(middle, new(big.Rat).SetInt(scale))
		floor := new(big.Int).Div(scaled.Num(), scaled.Denom())
		for _, step := range []int64{0, 1} {
			q := new(big.Rat).SetFrac(new(big.Int).Add(floor, big.NewInt(step)), scale)
			if lo.Cmp(q) < 0 && q.Cmp(hi) < 0 {
				return q, true
			}
		}
	}
	return middle, true
}

func solveRealInequalities(conditions []string, variable string) (*InequalitySolution, error) {
	r := &realInequalities{x: variable, comparisons: map[*ast.CallExpr]*realComparison{}}
	var parsed []ast.Expr
	for _, text := range conditions {
		condition, err := readInequality(text)
		if err != nil {
			return nil, errNoRealInequality
		}
		if err := r.collect(condition, text); err != nil {
			return nil, err
		}
		parsed = append(parsed, condition)
	}
	if period, ok := r.period(); ok {
		return r.solvePeriodic(parsed, period)
	}
	sets, err := r.zeroSets()
	if err != nil {
		return nil, err
	}
	for _, key := range zeroSetKeys(sets) {
		res := sets[key]
		if len(res.Parameters) > 0 {
			return nil, declineCommand("%s has infinitely many real zeros, and the conditions do not have a common period", key)
		}
		for _, s := range res.Solutions {
			value, err := parseStandaloneExpr(s)
			if err != nil {
				return nil, declineCommand("the zero %s could not be read", s)
			}
			if err := r.addPoint(value, realBoundText(s), key); err != nil {
				return nil, err
			}
		}
	}
	sort.Slice(r.points, func(i, j int) bool { return r.points[i].hi.Cmp(r.points[j].lo) < 0 })
	n := len(r.points)
	cells := make([]bool, 2*n+1)
	for i := range cells {
		at := realPlace{}
		switch {
		case i%2 == 1:
			at.point = r.points[i/2]
		case n == 0:
			at.sample = new(big.Rat)
		case i == 0:
			at.sample = new(big.Rat).SetInt(new(big.Int).Sub(new(big.Int).Div(r.points[0].lo.Num(), r.points[0].lo.Denom()), big.NewInt(1)))
		case i == 2*n:
			last := r.points[n-1].hi
			at.sample = new(big.Rat).SetInt(new(big.Int).Add(new(big.Int).Div(last.Num(), last.Denom()), big.NewInt(2)))
		default:
			sample, ok := rationalBetween(r.points[i/2-1].hi, r.points[i/2].lo)
			if !ok {
				return nil, declineCommand("no rational number was found between %s and %s", r.points[i/2-1].text, r.points[i/2].text)
			}
			at.sample = sample
		}
		if cells[i], err = r.allHold(parsed, at); err != nil {
			return nil, err
		}
	}
	bound := func(i int) (string, error) { return r.points[i].text, nil }
	out := &InequalitySolution{Solutions: []string{}}
	for i := 0; i < len(cells); i++ {
		if !cells[i] {
			continue
		}
		last := i
		for last+1 < len(cells) && cells[last+1] {
			last++
		}
		text, err := inequalityPiece(i, last, n, variable, bound)
		if err != nil {
			return nil, err
		}
		out.Solutions = append(out.Solutions, text)
		i = last
	}
	return out, nil
}

// realBoundText writes a bound: Euler's number is e.
func realBoundText(s string) string {
	if s == "exp(1)" {
		return "e"
	}
	return s
}

// period is the common period 2*pi/g of the conditions, when the unknown occurs in circular functions only.
func (r *realInequalities) period() (ast.Expr, bool) {
	var g *big.Rat
	periodic := true
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if !periodic || !containsVariable(e, r.x) {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && realPeriodicNames[n.Callee.Name] {
				gens := newSpGens()
				xGen, err := gens.intern(r.x, false, true)
				if err != nil {
					periodic = false
					return
				}
				c, _, ok := solveLinearArgument(n.Args[0], gens, r.x, xGen)
				if !ok {
					periodic = false
					return
				}
				k, ok := evalNumericRat(lambertTidy(c))
				if !ok || k.Sign() == 0 {
					periodic = false
					return
				}
				if n.Callee.Name == "tan" || n.Callee.Name == "cot" {
					k.Mul(k, big.NewRat(2, 1)) // the period pi/k
				}
				if k.Abs(k); g == nil {
					g = k
				} else {
					g = ratGCD(g, k)
				}
				return
			}
			for _, arg := range n.Args {
				walk(arg)
			}
		default:
			periodic = false // the unknown itself
		}
	}
	for _, c := range r.comparisons {
		walk(c.f)
	}
	if !periodic || g == nil {
		return nil, false
	}
	return lambertTidy(ast.NewDiv(ast.NewMul(lambertNumber(2), ast.NewVariable("pi")), ast.NewNumberLiteral(g))), true
}

// periodicWindows are the left ends that are tried for the window; one that is a critical point is passed over.
var periodicWindows = []*big.Rat{new(big.Rat), big.NewRat(1, 7), big.NewRat(-1, 3), big.NewRat(3, 11), big.NewRat(-5, 13)}

var errWindowOnPoint = errors.New("the end of the window is a critical point")

func (r *realInequalities) solvePeriodic(parsed []ast.Expr, period ast.Expr) (*InequalitySolution, error) {
	sets, err := r.zeroSets()
	if err != nil {
		return nil, err
	}
	for _, w := range periodicWindows {
		out, err := r.solveWindow(parsed, period, sets, w)
		if !errors.Is(err, errWindowOnPoint) {
			return out, err
		}
	}
	return nil, declineCommand("no window of one period was found whose ends are not critical points")
}

// solveWindow decides the conditions on [w, w + period).
func (r *realInequalities) solveWindow(parsed []ast.Expr, period ast.Expr, sets map[string]*SolveResult, w *big.Rat) (*InequalitySolution, error) {
	r.points = nil
	left := ast.NewNumberLiteral(w)
	right := ast.NewAdd(left, period)
	number := func(e ast.Expr) (float64, error) {
		x, ok := solveBallFloat(e)
		if !ok {
			return 0, declineCommand("%s was not enclosed", ast.Format(e))
		}
		return x, nil
	}
	width, err := number(period)
	if err != nil {
		return nil, err
	}
	start, _ := w.Float64()
	for _, key := range zeroSetKeys(sets) {
		res := sets[key]
		for _, s := range res.Solutions {
			family, err := parseStandaloneExpr(s)
			if err != nil {
				return nil, declineCommand("the zero %s could not be read", s)
			}
			name := ""
			for _, p := range res.Parameters {
				if exprContainsSymbol(family, p) {
					if name != "" {
						return nil, declineCommand("the zeros %s have two integer parameters", s)
					}
					name = p
				}
			}
			if name == "" {
				return nil, declineCommand("the zero %s of a periodic function has no integer parameter", s)
			}
			member := func(n int64) ast.Expr { return substituteSymbolAST(family, name, lambertNumber(n)) }
			// The family is first + step*n with a real step that is not 0.
			step := ast.NewSub(member(1), member(0))
			if !solveProvedZero(ast.Format(ast.NewAdd(ast.NewSub(member(2), ast.NewMul(lambertNumber(2), member(1))), member(0)))) {
				return nil, declineCommand("the zeros %s are not equally spaced", s)
			}
			sign, verdict := solveBallSign(step)
			if verdict != signProved || sign == 0 {
				return nil, declineCommand("the spacing of the zeros %s is not proved real and different from 0", s)
			}
			first, err := number(member(0))
			if err != nil {
				return nil, err
			}
			spacing, err := number(step)
			if err != nil {
				return nil, err
			}
			from, to := (start-first)/spacing, (start+width-first)/spacing
			if from > to {
				from, to = to, from
			}
			if to-from > inequalityMaxPoints {
				return nil, declineCommand("the zeros %s are more than %d in one period", s, inequalityMaxPoints)
			}
			lowest, highest := int64(from)-2, int64(to)+2
			for n := lowest; n <= highest; n++ {
				value := lambertTidy(member(n))
				above, aboveVerdict := solveBallSign(ast.NewSub(value, left))
				below, belowVerdict := solveBallSign(ast.NewSub(right, value))
				if aboveVerdict != signProved || belowVerdict != signProved || above == 0 || below == 0 {
					return nil, errWindowOnPoint
				}
				inside := above > 0 && below > 0
				if inside && (n == lowest || n == highest) {
					return nil, declineCommand("the zeros %s in one period were not enumerated", s)
				}
				if !inside {
					continue
				}
				if err := r.addPoint(value, lambertShow(value), key); err != nil {
					return nil, err
				}
			}
		}
	}
	sort.Slice(r.points, func(i, j int) bool { return r.points[i].hi.Cmp(r.points[j].lo) < 0 })
	m := len(r.points)
	if m == 0 {
		ok, err := r.allHold(parsed, realPlace{sample: w})
		out := &InequalitySolution{Solutions: []string{}}
		if ok {
			out.Solutions = []string{r.x + " real"}
		}
		return out, err
	}
	// Cells around the circle: 2*i is the point i, 2*i + 1 the interval after it; the last interval ends at the
	// first point of the next period.
	cells := make([]bool, 2*m)
	all := true
	for i := range cells {
		at := realPlace{point: r.points[i/2]}
		if i%2 == 1 {
			upper := (*big.Rat)(nil)
			if i/2+1 < m {
				upper = r.points[i/2+1].lo
			} else {
				lo, _, ok := solveBallEnds(right)
				if !ok || lo.IsInf() {
					return nil, declineCommand("the end of the window was not enclosed")
				}
				upper, _ = lo.Rat(nil)
			}
			sample, ok := rationalBetween(r.points[i/2].hi, upper)
			if !ok {
				return nil, declineCommand("no rational number was found after %s", r.points[i/2].text)
			}
			at = realPlace{sample: sample}
		}
		if cells[i], err = r.allHold(parsed, at); err != nil {
			return nil, err
		}
		all = all && cells[i]
	}
	if all {
		return &InequalitySolution{Solutions: []string{r.x + " real"}}, nil
	}
	symbols := map[string]bool{r.x: true}
	name := ""
	for _, candidate := range solveIntegerNames {
		if !symbols[candidate] {
			name = candidate
			break
		}
	}
	shift := ast.NewMul(period, ast.NewVariable(name))
	bound := func(i int) string { // the point i, counted on into the next period
		value := ast.NewAdd(r.points[i%m].value, shift)
		if i >= m {
			value = ast.NewAdd(value, period)
		}
		return lambertShow(value)
	}
	begin := 0
	for cells[begin] { // all is false, so some cell is
		begin++
	}
	out := &InequalitySolution{Solutions: []string{}, Parameters: []string{name}}
	for k := begin + 1; k < begin+1+2*m; k++ {
		if !cells[k%(2*m)] {
			continue
		}
		last := k
		for cells[(last+1)%(2*m)] {
			last++
		}
		next := last
		if turns := k / (2 * m); turns > 0 { // the same run, written from the first period
			k, last = k-2*m*turns, last-2*m*turns
		}
		switch {
		case k == last && k%2 == 0:
			out.Solutions = append(out.Solutions, r.x+" = "+bound(k/2))
		default:
			lower, upper := bound(k/2)+" < ", " < "+bound(last/2+1)
			if k%2 == 0 {
				lower = bound(k/2) + " <= "
			}
			if last%2 == 0 {
				upper = " <= " + bound(last/2)
			}
			out.Solutions = append(out.Solutions, lower+r.x+upper)
		}
		k = next
	}
	if len(out.Solutions) == 0 {
		out.Parameters = nil
	}
	return out, nil
}

func zeroSetKeys(sets map[string]*SolveResult) []string {
	keys := make([]string, 0, len(sets))
	for key := range sets {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

// inequalitiesAreRational reports conditions that are all between quotients of polynomials in the unknown with
// rational coefficients, or cannot be read.
func inequalitiesAreRational(conditions []string, variable string) bool {
	rational := true
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		call, ok := e.(*ast.CallExpr)
		if !ok || call.Callee == nil {
			return
		}
		if call.Callee.Name == ast.AndHead || call.Callee.Name == ast.OrHead {
			for _, part := range call.Args {
				walk(part)
			}
			return
		}
		if len(call.Args) == 2 {
			if _, _, err := dsRPQuotientFromAST(ast.NewSub(call.Args[0], call.Args[1]), variable); err != nil {
				rational = false
			}
		}
	}
	for _, text := range conditions {
		if condition, err := readInequality(text); err == nil {
			walk(condition)
		}
	}
	return rational
}
