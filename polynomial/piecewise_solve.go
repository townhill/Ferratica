package polynomial

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Equations with functions by cases.
//
// lhs - rhs is written as one list of cases (pwLift). The equation of each value is solved by the
// solver, and a solution counts when the condition of its case holds at it and those of the cases
// before fail. A condition that is not decided, because of a symbol or of the integer parameter of a
// family, stays beside the solution. Every case must be solved: a list with a case missing would not be
// the solutions of the equation.
//
// The conditions are inequalities, so the solutions are the real ones as soon as a case has one: |x| = 2
// has 2 and -2, and not the circle of complex numbers of that size.

// solveStepNames are the functions that solve writes by cases when it has no other method.
var solveStepNames = []string{"abs", "sign", "max", "min", "heaviside"}

// equationDifference is lhs - rhs, or lhs when rhs is 0.
func equationDifference(equation string) (ast.Expr, error) {
	text, err := nsolveEquationText(equation)
	if err != nil {
		return nil, err
	}
	return parseStandaloneExpr(text)
}

// solveByCases solves e = 0 for the variable, e holding functions by cases.
func solveByCases(e ast.Expr, variable string) (out *SolveResult, err error) {
	if steps, ok := stepsAsCases(e, "max", "min", "heaviside"); ok {
		e = steps
	}
	withoutAssumptions([]string{variable}, func() { out, err = solveCases(e, variable) })
	return out, err
}

func solveCases(e ast.Expr, variable string) (*SolveResult, error) {
	if !containsVariable(e, variable) {
		return nil, fmt.Errorf("%w: the equation does not contain %s", ErrSolveDeclined, variable)
	}
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
	}
	out := &SolveResult{Solutions: []string{}, Parameters: []string{}, Conditions: []string{}}
	add := func(solution, condition string, member int64) {
		if i := slices.Index(out.Solutions, solution); i >= 0 {
			if condition == "" || out.Conditions[i] == condition {
				out.Conditions[i] = condition
				return
			}
			if out.Conditions[i] == "" {
				return
			}
		}
		out.Solutions = append(out.Solutions, solution)
		out.Conditions = append(out.Conditions, condition)
		out.members = append(out.members, member)
	}
	zeroCase := false
	for i, c := range cases {
		if c.value == nil {
			continue
		}
		if zero, err := solveDecideZero(ast.Format(c.value)); err == nil && zero {
			zeroCase = true
			continue
		}
		if !containsVariable(c.value, variable) {
			if !newPwEnv().neverZero(c.value) {
				return nil, fmt.Errorf("%w: whether %s is 0 is not decided", ErrSolveDeclined, ast.Format(c.value))
			}
			continue
		}
		found, err := SolveEquationString(ast.Format(c.value), variable)
		if err != nil {
			return nil, fmt.Errorf("in the case %s: %w", ast.Format(c.value), err)
		}
		for j, s := range found.Solutions {
			at, err := parseStandaloneExpr(s)
			if err != nil {
				return nil, err
			}
			own := ""
			if j < len(found.Conditions) {
				own = found.Conditions[j]
			}
			condition, holds, err := conditionAt(cases[:i+1], variable, at)
			if err != nil {
				return nil, err
			}
			if !holds {
				continue
			}
			add(s, joinConditions(own, condition), found.members[j])
			for _, p := range found.Parameters {
				if exprMentionsSymbol(at, p) && !slices.Contains(out.Parameters, p) {
					out.Parameters = append(out.Parameters, p)
				}
			}
		}
	}
	if zeroCase {
		points, err := zeroCells(e, variable)
		if err != nil {
			return nil, err
		}
		for _, p := range points {
			add(p, "", 0)
		}
	}
	sortRealSolutions(out)
	return out, nil
}

func joinConditions(a, b string) string {
	switch {
	case a == "":
		return b
	case b == "":
		return a
	}
	return a + " and " + b
}

// neverZero reports a value without the variable that is not 0.
func (v *dfEnv) neverZero(e ast.Expr) bool {
	nonzero := false
	dfTry(func() {
		u := v.fromAST(e)
		if u.isConstant() {
			re, im, ok := v.parts(u)
			nonzero = v.isReal(u) && v.sign(u) != 0 || ok && (v.sign(re) != 0 || v.sign(im) != 0)
		}
	})
	return nonzero || decideComparison(v, ast.NewCall(ast.EqualHead, e, zeroExprAST())) == pwFalse
}

// conditionAt says whether the last of the cases is the one that applies at variable = at: its
// condition holds there and the others fail. What is not decided is returned as text.
func conditionAt(cases []pwCase, variable string, at ast.Expr) (open string, holds bool, err error) {
	var parts []ast.Expr
	for i, c := range cases {
		if c.condition == nil {
			break
		}
		there := substituteSymbolAST(c.condition, variable, at)
		last := i == len(cases)-1
		reduced, truth := reduceCondition(there, decideConstants)
		switch {
		case truth == pwNone, last && truth == pwFalse, !last && truth == pwTrue:
			return "", false, nil
		case truth == pwOpen && !last:
			parts = append(parts, ast.NegateCondition(reduced))
		case truth == pwOpen:
			parts = append(parts, reduced)
		}
	}
	if len(parts) == 0 {
		return "", true, nil
	}
	for i, p := range parts {
		parts[i] = plainRelation(p)
	}
	whole, truth := reduceCondition(ast.NewConnective(ast.AndHead, parts...), decideConstants)
	switch truth {
	case pwTrue:
		return "", true, nil
	case pwFalse, pwNone:
		return "", false, nil
	}
	return ast.Format(whole), true, nil
}

// plainRelation writes a comparison with one symbol for that symbol: -a < 0 as a > 0, and 2*n*pi > 0 as
// n > 0.
func plainRelation(c ast.Expr) ast.Expr {
	sign, left, right, ok := ast.ComparisonParts(c)
	signs, known := map[string]int{
		ast.LessHead: dfNeg, ast.GreaterHead: dfPos, ast.EqualHead: dfNil, ast.NotEqualHead: dfNeg | dfPos,
		ast.LessEqualHead: dfNeg | dfNil, ast.GreaterEqualHead: dfPos | dfNil,
	}[sign]
	if !ok || !known {
		return c
	}
	out := c
	dfTry(func() {
		v := newPwEnv()
		gap := v.sub(v.fromAST(left), v.fromAST(right))
		names := map[string]bool{}
		gap.symbols(names)
		if len(names) != 1 {
			return
		}
		if plain, err := parseCondition(v.relation(gap, signs)); err == nil {
			out = plain
		}
	})
	return out
}

// zeroCells are the points of the line at which a case with the value 0 applies. It declines when one
// applies on an interval, all of which solves the equation.
func zeroCells(e ast.Expr, variable string) ([]string, error) {
	v := newPwEnv()
	line, why := cutLine(v, e, variable, dfRange{})
	if line == nil {
		return nil, fmt.Errorf("%w: a case is 0 = 0, and where it applies was not found: %s", ErrSolveDeclined, why)
	}
	var points []string
	for _, c := range line.cells {
		if c.value == nil || !v.isZeroValue(c.value) {
			continue
		}
		if c.isPoint() {
			points = append(points, v.format(c.at))
			continue
		}
		where := "every " + variable
		switch {
		case c.r.lo != nil && c.r.hi != nil:
			where += " between " + v.format(c.r.lo) + " and " + v.format(c.r.hi)
		case c.r.lo != nil:
			where += " > " + v.format(c.r.lo)
		case c.r.hi != nil:
			where += " < " + v.format(c.r.hi)
		}
		return nil, &solveRegionError{where}
	}
	return points, nil
}

// solveRegionError declines an equation that every number of an interval solves.
type solveRegionError struct{ where string }

func (e *solveRegionError) Error() string {
	return fmt.Sprintf("%v: %s is a solution, and a solution set that is a region is not supported", ErrSolveDeclined, e.where)
}

func (e *solveRegionError) Unwrap() error { return ErrSolveDeclined }

// sortRealSolutions puts the solutions in increasing order when every one is a real constant.
func sortRealSolutions(r *SolveResult) {
	v := newDfEnv()
	forms := make([]*dfForm, len(r.Solutions))
	order := make([]int, len(r.Solutions))
	if _, ok := dfTry(func() {
		for i, s := range r.Solutions {
			u, ok := v.readForm(s)
			if !ok || !u.isConstant() || !v.isReal(u) {
				v.fail("not a real constant")
			}
			forms[i], order[i] = u, i
		}
		slices.SortStableFunc(order, func(i, j int) int {
			gap := v.sub(forms[i], forms[j])
			s := v.sign(gap)
			if s == 0 && !gap.isZero() {
				v.fail("no order")
			}
			return s
		})
	}); !ok {
		return
	}
	sorted := SolveResult{}
	for _, i := range order {
		sorted.Solutions = append(sorted.Solutions, r.Solutions[i])
		sorted.Conditions = append(sorted.Conditions, r.Conditions[i])
		sorted.members = append(sorted.members, r.members[i])
	}
	if len(order) > 0 {
		r.Solutions, r.Conditions, r.members = sorted.Solutions, sorted.Conditions, sorted.members
	}
}

// ---- nsolve ----

// nsolveCasesRoots finds the roots of a function by cases whose values are polynomials: the real roots
// of each value at which its case applies.
func nsolveCasesRoots(e ast.Expr, variable string) (*NSolveResult, error) {
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return nil, err
	}
	out := &NSolveResult{Method: NSolveMethodPolynomial, Iterations: -1}
	for i, c := range cases {
		if c.value == nil {
			continue
		}
		if !containsVariable(c.value, variable) {
			if newPwEnv().neverZero(c.value) {
				continue
			}
			return nil, fmt.Errorf("the case %s has no single roots", ast.Format(c.value))
		}
		exact, _ := SolveEquationString(ast.Format(c.value), variable)
		one, err := nsolvePolynomialRoots(c.value, ast.Format(c.value), variable)
		if err != nil {
			// A repeated root, say: the exact solutions, when they are real numbers.
			if one = realSolutionNumbers(exact); one == nil {
				return nil, fmt.Errorf("in the case %s: %w", ast.Format(c.value), err)
			}
		}
		// The conditions order real numbers.
		reals := slices.DeleteFunc(slices.Clone(one.Roots), func(r NSolveRoot) bool { return r.Im != 0 })
		slices.SortFunc(reals, func(a, b NSolveRoot) int { return cmp.Compare(a.Re, b.Re) })
		f, err := numericFunctionWithSteps(ast.Format(c.value), variable)
		if err != nil {
			return nil, err
		}
		places, ok := rootsAsExact(reals, exact)
		if !ok {
			return nil, fmt.Errorf("two roots of the case %s are too close to tell where it applies", ast.Format(c.value))
		}
		for j, root := range reals {
			holds, ok := conditionAtRoot(cases[:i+1], variable, root.Re, places[j])
			if !ok {
				return nil, fmt.Errorf("whether the case %s applies at its root %s is not decided", ast.Format(c.value), nsolveNumber(root.Re))
			}
			if !holds || slices.ContainsFunc(out.Roots, func(r NSolveRoot) bool { return r == root }) {
				continue
			}
			// Of the case, not of e: the rounding of a root at the edge can be outside of its case.
			value, err := f(root.Re)
			if err != nil {
				return nil, fmt.Errorf("the case %s has no value at its root %s: %w", ast.Format(c.value), nsolveNumber(root.Re), err)
			}
			out.addRoot(root, math.Abs(value))
		}
	}
	if len(out.Roots) == 0 {
		return nil, fmt.Errorf("no case has a real root where it applies")
	}
	slices.SortFunc(out.Roots, func(a, b NSolveRoot) int {
		if a.Re < b.Re {
			return -1
		}
		return 1
	})
	return out, nil
}

// realSolutionNumbers is the solutions as numbers, nil when one of them is not a real number.
func realSolutionNumbers(exact *SolveResult) *NSolveResult {
	if exact == nil || len(exact.Parameters) > 0 {
		return nil
	}
	out := &NSolveResult{}
	for i, s := range exact.Solutions {
		x, err := NumericRealConstantString(s)
		if err != nil || exact.Conditions[i] != "" {
			return nil
		}
		out.Roots = append(out.Roots, NSolveRoot{Re: x})
	}
	return out
}

// rootsAsExact is the exact solution that each numeric root rounds, so that a condition such as x < 1 is
// not decided by that rounding, or nil for a root without one. roots are real and ascending. Where the
// real solutions are as many, the two lists correspond in their order, however close the roots are. ok is
// false when a root is next to several solutions, or shares its solution with another root.
func rootsAsExact(roots []NSolveRoot, exact *SolveResult) (places []ast.Expr, ok bool) {
	places = make([]ast.Expr, len(roots))
	if exact == nil {
		return places, true
	}
	// The values have 256 bits, so that this much is rounding.
	vanishes := func(x *big.Float) bool { return x.Sign() == 0 || x.MantExp(nil) < -caseNoiseBits }
	type solution struct {
		e     ast.Expr
		value *big.Float
	}
	var solutions []solution
	for _, s := range exact.Solutions {
		e, err := parseStandaloneExpr(s)
		if err != nil {
			continue
		}
		if re, im, ok := bigConstant(e); ok && vanishes(im) {
			solutions = append(solutions, solution{e, re})
		}
	}
	slices.SortFunc(solutions, func(a, b solution) int { return a.value.Cmp(b.value) })
	near := func(root NSolveRoot, s solution) bool {
		gap, _ := new(big.Float).Sub(s.value, big.NewFloat(root.Re)).Float64()
		return math.Abs(gap) <= 1e-12*math.Max(1, math.Abs(root.Re))
	}
	inOrder := len(solutions) == len(roots)
	for i := 0; inOrder && i < len(roots); i++ {
		inOrder = near(roots[i], solutions[i]) && (i == 0 || !vanishes(new(big.Float).Sub(solutions[i].value, solutions[i-1].value)))
	}
	taken := map[int]bool{}
	for i, root := range roots {
		if inOrder {
			places[i] = solutions[i].e
			continue
		}
		for k, s := range solutions {
			if !near(root, s) {
				continue
			}
			if places[i] != nil || taken[k] {
				return nil, false
			}
			places[i], taken[k] = s.e, true
		}
	}
	return places, true
}

// conditionAtRoot says whether the last of the cases applies at a root: at its exact place when that is
// known, and else over an enclosure of the root (conditionOverRoot), unless the number itself is a root.
// ok is false when that is not decided.
func conditionAtRoot(cases []pwCase, variable string, root float64, place ast.Expr) (holds, ok bool) {
	value := cases[len(cases)-1].value
	if place == nil {
		number := ast.NewNumberLiteral(new(big.Rat).SetFloat64(root))
		isRoot := false
		dfTry(func() { isRoot = newPwEnv().fromAST(substituteSymbolAST(value, variable, number)).isZero() })
		if !isRoot {
			lo, hi, ok := rootEnclosure(value, variable, root)
			if !ok {
				return false, false
			}
			return conditionOverRoot(cases, variable, lo, hi)
		}
		place = number
	}
	open, holds, err := conditionAt(cases, variable, place)
	return holds, err == nil && open == ""
}

// rootEnclosure is an interval around a simple root that f changes its sign on, by the signs at rational
// points (constantEnclosure). root is within its rounding. The interval is bisected to far below
// what a condition usually has to tell apart.
func rootEnclosure(f ast.Expr, variable string, root float64) (lo, hi *big.Rat, ok bool) {
	const bisections = 160
	sign := func(x *big.Rat) int {
		for _, prec := range constantEnclosurePrecisions {
			iv, ok := constantEnclosure(f, map[string]*big.Rat{variable: x}, prec)
			switch {
			case !ok:
				return 0
			case iv.lo.Sign() > 0:
				return 1
			case iv.hi.Sign() < 0:
				return -1
			}
		}
		return 0
	}
	at := new(big.Rat).SetFloat64(root)
	margin := new(big.Rat).Mul(new(big.Rat).Abs(at), new(big.Rat).SetFloat64(0x1p-50))
	lo, hi = new(big.Rat).Sub(at, margin), new(big.Rat).Add(at, margin)
	below := sign(lo)
	if below == 0 || sign(hi) != -below {
		return nil, nil, false
	}
	for range bisections {
		middle := new(big.Rat).Add(lo, hi)
		middle.Quo(middle, big.NewRat(2, 1))
		switch sign(middle) {
		case below:
			lo = middle
		case -below:
			hi = middle
		default:
			return lo, hi, true // still an enclosure
		}
	}
	return lo, hi, true
}

// conditionOverRoot is conditionAtRoot for a root of which the enclosure [lo, hi] is known: a comparison is
// decided where its sides differ by the same sign over all of it, by interval arithmetic.
func conditionOverRoot(cases []pwCase, variable string, lo, hi *big.Rat) (holds, ok bool) {
	decide := func(comparison ast.Expr) pwTruth {
		if !containsVariable(comparison, variable) {
			return decideConstants(comparison)
		}
		sign, left, right, ok := ast.ComparisonParts(comparison)
		if !ok {
			return pwOpen
		}
		gap, ok := boxEnclosure(roundingsOver(ast.NewSub(left, right), variable, lo, hi), variable, lo, hi, 384)
		switch {
		case ok && gap.lo.Sign() > 0:
			return compareSign(sign, 1)
		case ok && gap.hi.Sign() < 0:
			return compareSign(sign, -1)
		case ok && gap.lo.Sign() == 0 && gap.hi.Sign() == 0:
			return compareSign(sign, 0)
		}
		return pwOpen
	}
	for i, c := range cases {
		if c.condition == nil {
			break
		}
		condition := c.condition
		if steps, ok := stepsAsCases(condition, "max", "min", "sign", "heaviside"); ok {
			condition = steps
		}
		_, truth := reduceCondition(condition, decide)
		last := i == len(cases)-1
		switch {
		case truth == pwOpen:
			return false, false
		case truth == pwNone, last && truth == pwFalse, !last && truth == pwTrue:
			return false, true
		}
	}
	return true, true
}

// roundingsOver puts the integers that floor, ceiling, round and trunc are over all of [lo, hi] in their
// place. One that is not constant there stays.
func roundingsOver(e ast.Expr, variable string, lo, hi *big.Rat) ast.Expr {
	half := big.NewRat(1, 2)
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return n
		}
		name := stepFunctionName(call)
		if name != "floor" && name != "ceiling" && name != "round" && name != "trunc" {
			return n
		}
		u, ok := boxEnclosure(call.Args[0], variable, lo, hi, 384)
		if !ok {
			return n
		}
		below, _ := u.lo.Rat(nil)
		above, _ := u.hi.Rat(nil)
		if name == "round" {
			below, above = new(big.Rat).Add(below, half), new(big.Rat).Add(above, half)
		}
		value := floorRat(below)
		if below.IsInt() || value.Cmp(floorRat(above)) != 0 {
			return n
		}
		// Every number of the interval is strictly between value and value + 1.
		if name == "ceiling" || name == "trunc" && value.Sign() < 0 {
			value.Add(value, big.NewInt(1))
		}
		return ast.NewNumberLiteral(new(big.Rat).SetInt(value))
	})
}

// ---- hooks ----

// solveWithSteps is the second attempt of SolveEquationString: abs, sign, max, min and heaviside by
// cases. ok is false when the equation has none of them.
func solveWithSteps(equation, variable string) (out *SolveResult, ok bool, err error) {
	e, err := equationDifference(equation)
	if err != nil {
		return nil, false, nil
	}
	cases, ok := stepsAsCases(e, solveStepNames...)
	if !ok || !containsVariable(cases, variable) {
		return nil, false, nil
	}
	out, err = solveByCases(cases, variable)
	return out, true, err
}

var errNoCasesText = errors.New("no function by cases")

// casesDifference is lhs - rhs when the equation holds a function by cases.
func casesDifference(equation string) (ast.Expr, error) {
	if !textMayHoldCases(equation) || !HoldsCasesString(equation) {
		return nil, errNoCasesText
	}
	return equationDifference(strings.TrimSpace(equation))
}
