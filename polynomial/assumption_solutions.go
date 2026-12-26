package polynomial

import (
	"cmp"
	"math"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Assumptions about the unknown of an equation: solve x^2 = 4 under x > 0 has the solution 2.
//
// The unknown is bound in the equation, so the engine solves without the assumptions about it
// (ForgetAssumptions). Afterwards each solution is put into them here. A solution at which one of them
// certainly fails is left out, one at which all hold stays as it is, and one that is not decided stays
// with the comparison that remains: sqrt(a) under x > 1 has the condition sqrt(a) > 1. An order compares real
// numbers, so x > 0 and "x real" leave out a complex solution.
//
// A solution with an integer parameter n is a family. Where a comparison is linear in n it becomes a
// bound of n (n >= 0), and a family with at most solutionMaxMembers members left is written out:
// sin(x) = 0 under 0 < x < 4 has the solution pi.

// solutionMaxMembers is the largest number of members of a family that are written out.
const solutionMaxMembers = 12

// solutionRequirement is one comparison that a solution has to satisfy, or, with word set, "integer" or
// "real" about left.
type solutionRequirement struct {
	left, right ast.Expr
	op, word    string
}

func (r solutionRequirement) text() string {
	side := func(e ast.Expr) string {
		if simple, err := SimplifyExactString(ast.Format(e)); err == nil {
			return simple
		}
		return assumptionText(e)
	}
	if r.word != "" {
		return side(r.left) + " " + r.word
	}
	plain := side(r.left) + " " + r.op + " " + side(r.right)
	comparison, err := parseCondition(plain)
	if err != nil {
		return plain
	}
	// Solved for its symbol, if that is possible; not the difference of the sides compared with 0.
	solved := plainRelation(comparison)
	if ast.Format(solved) == ast.Format(comparison) {
		return complexLiteralPublicNotation(plain)
	}
	if _, _, right, ok := ast.ComparisonParts(solved); ok && (!isZeroExpr(right) || isZeroExpr(r.right)) {
		return ast.Format(solved)
	}
	return plain
}

func isZeroExpr(e ast.Expr) bool {
	q, ok := rationalConstant(e)
	return ok && q.Sign() == 0
}

// onlyRootName stands for the value of a square root, onlyRoot.
const onlyRootName = "sqrt_value_"

// onlyRoot replaces the only square root with a symbol under it by onlyRootName. ok is false when there
// is none, are several, or another symbol is left.
func onlyRoot(exprs ...ast.Expr) (out []ast.Expr, under ast.Expr, ok bool) {
	const root = onlyRootName
	found, other := "", false
	replace := func(e ast.Expr) ast.Expr {
		return mapExprAST(e, func(n ast.Expr) ast.Expr {
			c, ok := n.(*ast.CallExpr)
			if !ok || !strings.EqualFold(c.Callee.Name, "sqrt") || len(c.Args) != 1 || len(freeSymbols(c)) == 0 {
				return n
			}
			text := ast.Format(c)
			other = other || found != "" && found != text
			found, under = text, c.Args[0]
			return &ast.Symbol{Name: root}
		})
	}
	names := map[string]bool{}
	for _, e := range exprs {
		out = append(out, replace(e))
		for _, name := range freeSymbols(out[len(out)-1]) {
			names[name] = true
		}
	}
	return out, under, found != "" && !other && len(names) == 1 && names[root]
}

// failsForEveryRoot decides an order in which one square root stands, with nothing else that may be
// complex: the comparison holds only for real numbers, so the root is one, and it is not negative.
// -sqrt(a) > 1 fails for every a.
func failsForEveryRoot(r solutionRequirement) (fails bool) {
	sides, _, ok := onlyRoot(r.left, r.right)
	if !ok {
		return false
	}
	before := assumptionsSnapshot()
	defer before.restore()
	if applyAssumption(onlyRootName, "nonnegative") != nil {
		return false
	}
	_, fails = assumptionsDecide(ast.Format(sides[0]) + " " + r.op + " " + ast.Format(sides[1]))
	return fails
}

// realRoot is the condition u >= 0 for which p*sqrt(u) + q, with real constants p != 0 and q, is real.
func realRoot(e ast.Expr) (condition solutionRequirement, ok bool) {
	parts, under, ok := onlyRoot(e)
	if !ok {
		return condition, false
	}
	at := func(n int64) ast.Expr {
		return substituteSymbolAST(parts[0], onlyRootName, ast.NewNumberLiteral(big.NewRat(n, 1)))
	}
	slope := ast.NewSub(at(1), at(0))
	ok = false
	dfTry(func() {
		v := newDfEnv()
		line := ast.NewAdd(at(0), ast.NewMul(&ast.Symbol{Name: onlyRootName}, slope))
		ok = v.sub(v.fromAST(parts[0]), v.fromAST(line)).isZero() &&
			v.isReal(v.fromAST(at(0))) && v.isReal(v.fromAST(slope)) && v.sign(v.fromAST(slope)) != 0
	})
	return solutionRequirement{left: under, op: ">=", right: ast.NewNumberLiteral(new(big.Rat))}, ok
}

// parameterRange is what is left of the values of an integer parameter; nil is no bound.
type parameterRange struct {
	lowest, highest *big.Int
	except          []*big.Int
}

func (r *parameterRange) atLeast(n *big.Int) {
	if r.lowest == nil || r.lowest.Cmp(n) < 0 {
		r.lowest = n
	}
}

func (r *parameterRange) atMost(n *big.Int) {
	if r.highest == nil || r.highest.Cmp(n) > 0 {
		r.highest = n
	}
}

func (r *parameterRange) empty() bool {
	return r.lowest != nil && r.highest != nil && r.lowest.Cmp(r.highest) > 0
}

func (r *parameterRange) has(n *big.Int) bool {
	return !slices.ContainsFunc(r.except, func(x *big.Int) bool { return x.Cmp(n) == 0 })
}

func (r *parameterRange) conditions(name string) []string {
	var out []string
	if r.lowest != nil && r.highest != nil && r.lowest.Cmp(r.highest) == 0 {
		return []string{name + " = " + r.lowest.String()}
	}
	if r.lowest != nil {
		out = append(out, name+" >= "+r.lowest.String())
	}
	if r.highest != nil {
		out = append(out, name+" <= "+r.highest.String())
	}
	for _, n := range r.except {
		if (r.lowest == nil || r.lowest.Cmp(n) <= 0) && (r.highest == nil || r.highest.Cmp(n) >= 0) {
			out = append(out, name+" != "+n.String())
		}
	}
	return out
}

// solutionRequirements puts the values of the unknowns into the assumptions about them. The assumptions
// are in the form in which AssumeStatements returns them.
func solutionRequirements(assumptions []string, values map[string]ast.Expr) []solutionRequirement {
	zero, one := ast.NewNumberLiteral(new(big.Rat)), ast.NewNumberLiteral(big.NewRat(1, 1))
	var out []solutionRequirement
	for _, statement := range assumptions {
		sides, ops := splitComparisons(statement)
		if len(ops) == 0 {
			name, word, _ := strings.Cut(statement, " ")
			at, unknown := values[name]
			if !unknown {
				continue
			}
			compare := func(op string, right ast.Expr) {
				out = append(out, solutionRequirement{left: at, op: op, right: right})
			}
			switch word {
			case "positive":
				compare(">", zero)
			case "negative":
				compare("<", zero)
			case "nonnegative":
				compare(">=", zero)
			case "nonpositive":
				compare("<=", zero)
			case "nonzero":
				compare("!=", zero)
			case "unit_interval": // abs(x) <= 1
				compare(">=", ast.NewNumberLiteral(big.NewRat(-1, 1)))
				compare("<=", one)
			default:
				out = append(out, solutionRequirement{left: at, word: word})
			}
			continue
		}
		exprs, named := make([]ast.Expr, len(sides)), make([]bool, len(sides))
		readable := true
		for i, side := range sides {
			e, err := parseStandaloneExpr(side)
			if err != nil {
				readable = false
				break
			}
			exprs[i] = mapExprAST(e, func(n ast.Expr) ast.Expr {
				if s, ok := n.(*ast.Symbol); ok {
					if at, unknown := values[s.Name]; unknown {
						named[i] = true
						return at
					}
				}
				return n
			})
		}
		if !readable {
			continue
		}
		for i, op := range ops {
			if named[i] || named[i+1] {
				out = append(out, solutionRequirement{left: exprs[i], op: op, right: exprs[i+1]})
			}
		}
	}
	return out
}

// bigConstant is the value of a constant at 256 bits.
func bigConstant(e ast.Expr) (re, im *big.Float, ok bool) {
	ev, err := NewAnswerEvaluator(ast.Format(e), "")
	if err != nil {
		return nil, nil, false
	}
	v := ev.Eval(map[string]complex128{})
	if v.Err != "" || v.Re == nil || v.Im == nil {
		return nil, nil, false
	}
	return v.Re, v.Im, true
}

func freeSymbols(e ast.Expr) []string {
	names := map[string]bool{}
	collectSymbolNames(e, names)
	for name := range names {
		if _, constant := IsBuiltinConstantName(name); constant || name == "i" || name == "I" {
			delete(names, name)
		}
	}
	return sortedNames(names)
}

// decideRequirement says whether r holds or fails, neither when that is not known. more are the
// requirements that take the place of r then.
func decideRequirement(r solutionRequirement) (holds, fails bool, more []solutionRequirement) {
	constant := len(freeSymbols(r.left)) == 0 && (r.word != "" || len(freeSymbols(r.right)) == 0)
	if r.word == "integer" && newAssumptionRewriter().isInteger(r.left) {
		return true, false, nil
	}
	if r.word == "real" || r.word == "integer" || assumptionIsOrder(r.op) {
		// Only a real number can satisfy it.
		gap := r.left
		if r.word == "" {
			gap = ast.NewSub(r.left, r.right)
		}
		isReal := false
		var re, im ast.Expr
		v := newAssumptionEnv()
		dfTry(func() {
			v.knowAssumptions()
			u := v.fromAST(gap)
			if isReal = v.isReal(u); isReal {
				return
			}
			if a, b, ok := v.parts(u); ok && !b.isZero() {
				re, _ = parseStandaloneExpr(v.format(a))
				im, _ = parseStandaloneExpr(v.format(b))
			}
		})
		switch {
		case r.word == "real" && isReal:
			return true, false, nil
		case !isReal && re != nil && im != nil:
			zero := ast.NewNumberLiteral(new(big.Rat))
			more = append(more, solutionRequirement{left: im, op: "=", right: zero})
			if r.word == "" {
				more = append(more, solutionRequirement{left: re, op: r.op, right: zero})
			} else if r.word == "integer" {
				more = append(more, solutionRequirement{left: re, word: "integer"})
			}
			return false, false, more
		case !isReal && constant:
			if _, im, ok := bigConstant(gap); ok && !closeFloats(im, new(big.Float)) {
				return false, true, nil
			}
		}
	}
	if r.word != "" {
		if r.word == "real" {
			if condition, ok := realRoot(r.left); ok {
				return false, false, []solutionRequirement{condition}
			}
		}
		if r.word == "integer" && constant {
			if q, ok := asRatDefinite(r.left); ok {
				return q.IsInt(), !q.IsInt(), nil
			}
			if re, _, ok := bigConstant(r.left); ok {
				_, near := nearestInteger(re)
				return false, !near, nil
			}
		}
		return false, false, nil
	}
	if holds, fails = assumptionsDecide(ast.Format(r.left) + " " + r.op + " " + ast.Format(r.right)); holds || fails {
		return holds, fails, nil
	}
	if !constant {
		if assumptionIsOrder(r.op) {
			fails = failsForEveryRoot(r)
		}
		return false, fails, nil
	}
	if comparison, err := parseCondition(ast.Format(r.left) + " " + r.op + " " + ast.Format(r.right)); err == nil {
		switch decideConstants(comparison) {
		case pwTrue:
			return true, false, nil
		case pwFalse, pwNone:
			return false, true, nil
		}
	}
	// Two numbers that differ at 256 bits.
	a, _, okLeft := bigConstant(r.left)
	b, _, okRight := bigConstant(r.right)
	if okLeft && okRight && !closeFloats(a, b) {
		holds = assumptionSigns[r.op]&(1<<(a.Cmp(b)+1)) != 0
		return holds, !holds, nil
	}
	return false, false, nil
}

// nearestInteger is the integer next to x, and whether x is that integer up to rounding.
func nearestInteger(x *big.Float) (*big.Int, bool) {
	half := big.NewFloat(0.5)
	if x.Sign() < 0 {
		half.Neg(half)
	}
	n, _ := new(big.Float).SetPrec(rsBigPrec).Add(x, half).Int(nil)
	return n, closeFloats(x, new(big.Float).SetPrec(rsBigPrec).SetInt(n))
}

// boundParameter turns a comparison that is linear in its only symbol, the integer parameter name, into
// a bound of it.
func boundParameter(r solutionRequirement, name string, in *parameterRange) bool {
	gap := ast.NewSub(r.left, r.right)
	if r.word != "" || !slices.Equal(freeSymbols(gap), []string{name}) {
		return false
	}
	integer := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	at0, at1 := substituteSymbolAST(gap, name, integer(0)), substituteSymbolAST(gap, name, integer(1))
	slope := ast.NewSub(at1, at0)
	linear, rising := false, 0
	var root *big.Rat
	v := newDfEnv()
	dfTry(func() {
		line := ast.NewAdd(at0, ast.NewMul(&ast.Symbol{Name: name}, slope))
		linear = v.sub(v.fromAST(gap), v.fromAST(line)).isZero()
		rising = v.sign(v.fromAST(slope))
	})
	if !linear || rising == 0 {
		return false
	}
	x := ast.NewDiv(ast.NewMul(integer(-1), at0), slope)
	value, _, ok := bigConstant(x)
	if !ok {
		return false
	}
	below, near := nearestInteger(value) // the integer at the root, or the one below it
	if near {
		root = new(big.Rat).SetInt(below)
		exact := false
		dfTry(func() { exact = v.sub(v.fromAST(x), v.fromAST(ast.NewNumberLiteral(root))).isZero() })
		if !exact {
			return false
		}
	} else if new(big.Float).SetInt(below).Cmp(value) > 0 {
		below.Sub(below, big.NewInt(1))
	}
	above := new(big.Int).Add(below, big.NewInt(1))
	op := r.op
	if rising < 0 {
		op = map[string]string{"<": ">", "<=": ">=", ">": "<", ">=": "<=", "=": "=", "!=": "!="}[op]
	}
	switch op {
	case ">":
		in.atLeast(above)
	case ">=":
		if !near {
			below = above
		}
		in.atLeast(below)
	case "<":
		if near {
			below = new(big.Int).Sub(below, big.NewInt(1))
		}
		in.atMost(below)
	case "<=":
		in.atMost(below)
	case "=":
		in.atLeast(below)
		if !near {
			below = new(big.Int).Sub(below, big.NewInt(1))
		}
		in.atMost(below)
	case "!=":
		if near {
			in.except = append(in.except, below)
		}
	}
	return true
}

// solutionCheck is what the assumptions about the unknowns say of one solution.
type solutionCheck struct {
	excluded bool
	open     []string // the conditions that remain, those the solution had before included
	members  []solutionMember
	family   string // the parameter of members
}

// solutionMember is one member of a family, with the conditions that remain for it.
type solutionMember struct {
	n    *big.Int
	open []string
}

// conditionsNotAssumed leaves out the conditions that the assumptions imply, and keeps them all when one of
// them contradicts the assumptions or cannot be read.
func conditionsNotAssumed(conditions []string) []string {
	open, err := OpenConditions(conditions)
	if err != nil {
		return conditions
	}
	return open
}

// checkSolution puts the values into the assumptions. own are the conditions that the solution has
// already, and parameters the names that stand for integers in it. With list, a family with few members
// is given by them.
func checkSolution(assumptions []string, values map[string]ast.Expr, own, parameters []string, list bool) solutionCheck {
	pending := solutionRequirements(assumptions, values)
	if len(pending) == 0 {
		return solutionCheck{open: conditionsNotAssumed(own)}
	}
	before := assumptionsSnapshot()
	defer before.restore()
	for _, p := range parameters {
		applyAssumption(p, "integer")
	}
	for _, c := range own {
		AssumeStatements(c) // one that cannot be read is not used
	}
	ranges := map[string]*parameterRange{}
	var open []string
	// A reduction puts requirements about simpler sides in the place of one. When their number is used up,
	// the requirements that are left are decided as they are, and stay as conditions if they are not.
	const maxReductions = 100
	for reductions := 0; len(pending) > 0; {
		r := pending[0]
		pending = pending[1:]
		holds, fails, more := decideRequirement(r)
		switch {
		case fails:
			return solutionCheck{excluded: true}
		case holds:
			continue
		case more != nil && reductions < maxReductions:
			reductions++
			pending = append(pending, more...)
			continue
		}
		bounded := false
		for _, p := range parameters {
			in := ranges[p]
			if in == nil {
				in = &parameterRange{}
			}
			if bounded = boundParameter(r, p, in); bounded {
				ranges[p] = in
				break
			}
		}
		if text := r.text(); !bounded && !slices.Contains(open, text) {
			open = append(open, text)
		}
	}
	out := solutionCheck{}
	for _, p := range parameters {
		in := ranges[p]
		if in == nil {
			continue
		}
		if in.empty() {
			return solutionCheck{excluded: true}
		}
		if len(parameters) == 1 {
			if members, ok := in.members(p, append(slices.Clone(own), open...)); ok && (list || len(members) == 0) {
				out.family, out.members = p, members
				out.excluded = len(members) == 0
				return out
			}
		}
		for _, c := range in.conditions(p) {
			AssumeStatements(c)
			open = append(open, c)
		}
	}
	// What the solution needed before may follow now: n != 0 from n >= 1.
	before.restore()
	for _, p := range parameters {
		applyAssumption(p, "integer")
	}
	for _, c := range open {
		AssumeStatements(c)
	}
	for _, c := range own {
		if holds, _ := assumptionsDecide(c); !holds && !slices.Contains(open, c) {
			out.open = append(out.open, c)
		}
	}
	out.open = append(out.open, open...)
	return out
}

// members lists the values that are left when they are few, with the conditions that are open at each.
func (r *parameterRange) members(name string, conditions []string) ([]solutionMember, bool) {
	if r.lowest == nil || r.highest == nil {
		return nil, false
	}
	count := new(big.Int).Sub(r.highest, r.lowest)
	if !count.IsInt64() || count.Int64() >= solutionMaxMembers {
		return nil, false
	}
	var out []solutionMember
next:
	for k := int64(0); k <= count.Int64(); k++ {
		n := new(big.Int).Add(r.lowest, big.NewInt(k))
		if !r.has(n) {
			continue
		}
		member := solutionMember{n: n}
		for _, c := range conditions {
			parsed, err := parseCondition(c)
			if err != nil {
				return nil, false
			}
			at := substituteSymbolAST(parsed, name, ast.NewNumberLiteral(new(big.Rat).SetInt(n)))
			switch decideConstants(at) {
			case pwFalse, pwNone:
				continue next
			case pwOpen:
				if len(freeSymbols(at)) == 0 {
					return nil, false
				}
				member.open = append(member.open, ast.Format(plainRelation(at)))
			}
		}
		out = append(out, member)
	}
	return out, true
}

func memberOf(e ast.Expr, name string, n *big.Int) string {
	text := ast.Format(substituteSymbolAST(e, name, ast.NewNumberLiteral(new(big.Rat).SetInt(n))))
	if simple, err := SimplifyExactString(text); err == nil {
		return simple
	}
	return text
}

func splitConditions(joined string) []string {
	if joined == "" {
		return nil
	}
	return strings.Split(joined, " and ")
}

// Assume leaves out the solutions that the assumptions about the variable exclude, and adds what
// remains open to Conditions. The assumptions are those that AssumeStatements returned; the engine must
// not know the ones about the variable any more (ForgetAssumptions).
func (r *SolveResult) Assume(variable string, assumptions []string) {
	kept := SolveResult{Solutions: []string{}, Parameters: r.Parameters}
	listed := false
	add := func(solution, condition string) {
		for i, s := range kept.Solutions {
			if s == solution && kept.Conditions[i] == condition {
				return
			}
		}
		kept.Solutions, kept.Conditions = append(kept.Solutions, solution), append(kept.Conditions, condition)
	}
	for i, s := range r.Solutions {
		own := ""
		if i < len(r.Conditions) {
			own = r.Conditions[i]
		}
		at, err := parseStandaloneExpr(s)
		if err != nil {
			add(s, own)
			continue
		}
		var parameters []string
		for _, p := range r.Parameters {
			if exprContainsSymbol(at, p) {
				parameters = append(parameters, p)
			}
		}
		check := checkSolution(assumptions, map[string]ast.Expr{variable: at}, splitConditions(own), parameters, true)
		switch {
		case check.excluded:
		case check.family != "":
			listed = true
			for _, m := range check.members {
				add(memberOf(at, check.family, m.n), strings.Join(m.open, " and "))
			}
		default:
			add(s, strings.Join(check.open, " and "))
		}
	}
	kept.Parameters = slices.DeleteFunc(slices.Clone(r.Parameters), func(p string) bool {
		return !slices.ContainsFunc(kept.Solutions, func(s string) bool {
			e, err := parseStandaloneExpr(s)
			return err != nil || exprContainsSymbol(e, p)
		})
	})
	if numbers := realSolutionNumbers(&kept); listed && numbers != nil { // the members of several families in one order
		order := make([]int, len(kept.Solutions))
		for i := range order {
			order[i] = i
		}
		slices.SortStableFunc(order, func(i, j int) int { return cmp.Compare(numbers.Roots[i].Re, numbers.Roots[j].Re) })
		sorted := make([]string, len(order))
		for i, k := range order {
			sorted[i] = kept.Solutions[k]
		}
		kept.Solutions = sorted
	}
	kept.members = make([]int64, len(kept.Solutions))
	*r = kept
}

// PointUnderAssumptions says whether the assumptions about the unknowns exclude the point, or which
// conditions they leave open. own are the conditions that it has already.
func PointUnderAssumptions(assumptions, unknowns, values, own, parameters []string) (open []string, excluded bool) {
	at := map[string]ast.Expr{}
	for i, name := range unknowns {
		e, err := parseStandaloneExpr(values[i])
		if err != nil {
			continue
		}
		at[name] = e
	}
	check := checkSolution(assumptions, at, own, parameters, false)
	return check.open, check.excluded
}

// Assume leaves out the roots that the assumptions about the variable exclude. A root that is as close to a
// bound as its own rounding is kept.
func (r *NSolveResult) Assume(variable string, assumptions []string) {
	rational := func(x float64) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).SetFloat64(x)) }
	r.Roots = slices.DeleteFunc(slices.Clone(r.Roots), func(root NSolveRoot) bool {
		excluded := func(re float64) bool {
			at := rational(re)
			if root.Im != 0 {
				at = ast.NewAdd(at, ast.NewMul(rational(root.Im), &ast.Symbol{Name: "i"}))
			}
			return checkSolution(assumptions, map[string]ast.Expr{variable: at}, nil, nil, false).excluded
		}
		const rounding = 1e-12
		return excluded(root.Re) && excluded(root.Re*(1+rounding)+1e-300) && excluded(root.Re*(1-rounding)-1e-300)
	})
	if r.residuals == nil {
		return
	}
	r.Residual = 0
	for _, root := range r.Roots {
		r.Residual = math.Max(r.Residual, r.residuals[root])
	}
}
