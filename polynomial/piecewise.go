package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"slices"
	"strings"

	"ferratica/ast"
)

// Functions defined by cases (ast/cases.go), for the commands that support them.
//
// The engine behind the other commands has no such function: to it, piecewise is a name without a
// rule. So the cases are taken apart first, and the engine sees one value at a time:
//
//   - pwReduce takes the conditions that are decided out of a tree. A case whose condition fails goes
//     away without its value being looked at, and the first condition that holds ends the list.
//   - pwLift writes an expression that holds functions by cases, 2*f(x) + g(x), as one list of cases.
//   - pwLine (piecewise_line.go) cuts the real line at the points where a condition in one variable
//     changes, so that on each cell the expression is one value without conditions.
//
// TRUTH. A comparison holds, fails, or has no truth value: the sides cannot be ordered (i > 0) or
// one has no value (1/0 > 0). It may also be open: it depends on a symbol, or its sign is not
// established. A conjunction with a part that fails fails, and a disjunction with a part that holds
// holds, whatever the other parts are. The value of a function by cases is that of the first
// condition that holds; where a condition without a truth value comes before that, and where no
// condition holds, the function is undefined.
//
// max, min and heaviside are functions by cases with a name of their own. Where the engine has no
// answer for one, it is written by cases (stepsAsCases).

// pwTruth is the truth of a condition.
type pwTruth int

const (
	pwOpen  pwTruth = iota // not decided
	pwTrue                 // it holds
	pwFalse                // it fails
	pwNone                 // it has no truth value
)

func pwTruthOf(holds bool) pwTruth {
	if holds {
		return pwTrue
	}
	return pwFalse
}

const (
	// pwMaxCases bounds the cases an expression is written with.
	pwMaxCases = 64
	// pwUndefinedName is the symbol that stands for "undefined" inside a tree while it is reduced. No
	// identifier holds a NUL.
	pwUndefinedName = "\x00undefined"
	// UndefinedText is the result of an expression without a value.
	UndefinedText = "undefined"
)

var pwUndefined = ast.Expr(&ast.Symbol{Name: pwUndefinedName})

func isPwUndefined(e ast.Expr) bool {
	s, ok := e.(*ast.Symbol)
	return ok && s != nil && s.Name == pwUndefinedName
}

// holdsCases reports a function by cases anywhere in e.
func holdsCases(e ast.Expr) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool { return ast.IsPiecewiseCall(c) })
}

func holdsCall(e ast.Expr, is func(*ast.CallExpr) bool) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return holdsCall(n.Expr, is)
	case *ast.BinaryExpr:
		return holdsCall(n.Left, is) || holdsCall(n.Right, is)
	case *ast.CallExpr:
		return is(n) || slices.ContainsFunc(n.Args, func(a ast.Expr) bool { return holdsCall(a, is) })
	}
	return false
}

// textMayHoldCases is false for a text without the words that write a function by cases. It spares
// every other expression a second parse.
func textMayHoldCases(text string) bool {
	lower := strings.ToLower(text)
	return strings.Contains(lower, ast.PiecewiseHead) || strings.Contains(lower, "if")
}

// readCases parses text when it holds a function by cases.
func readCases(text string) (ast.Expr, bool) {
	if !textMayHoldCases(text) {
		return nil, false
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil || !holdsCases(parsed) {
		return nil, false
	}
	return parsed, true
}

var casesCallStart = regexp.MustCompile(`(?i)\b(?:` + ast.PiecewiseHead + `|if)\s*\(`)

// HoldsCasesString reports whether text holds a function by cases. The text itself need not be an
// expression: it may be an equation or a matrix with one inside.
func HoldsCasesString(text string) bool {
	for _, at := range casesCallStart.FindAllStringIndex(text, -1) {
		depth := 0
		for i := at[1] - 1; i < len(text); i++ {
			switch text[i] {
			case '(':
				depth++
			case ')':
				depth--
			}
			if depth == 0 {
				if _, ok := readCases(text[at[0] : i+1]); ok {
					return true
				}
				break
			}
		}
	}
	return false
}

// boundWithoutCases is a bound, or the point of a limit, with its cases, max, min and heaviside given
// their values. Any other text comes back as it is, and so do steps without a known value.
func boundWithoutCases(text string) (string, error) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil || !needsStepValues(parsed) {
		return text, nil // what reads the bound reports the error
	}
	value, err := SimplifyExactString(text)
	if err != nil {
		return text, nil
	}
	if _, ok := readCases(value); ok || value == UndefinedText {
		return "", fmt.Errorf("the case that applies is not decided in %s", strings.TrimSpace(text))
	}
	return value, nil
}

// ---- deciding ----

// pwDecide is the truth of a comparison whose sides hold no function by cases.
type pwDecide func(comparison ast.Expr) pwTruth

// decideConstants decides comparisons between numbers and exact constants.
func decideConstants(comparison ast.Expr) pwTruth {
	return decideComparison(newPwEnv(), comparison)
}

// newPwEnv is an environment that knows what the user has assumed about symbols.
func newPwEnv() *dfEnv {
	v := newDfEnv()
	dfTry(v.knowAssumptions)
	return v
}

// decideComparison decides a comparison from the exact difference of its sides. With a symbol in it,
// it is open unless assumptions about every symbol settle the sign: without one a symbol need not be
// real.
func decideComparison(v *dfEnv, comparison ast.Expr) pwTruth {
	comparison = foldStepValues(comparison)
	sign, left, right, ok := ast.ComparisonParts(comparison)
	if !ok {
		return pwOpen
	}
	if withoutValue(left) || withoutValue(right) {
		return pwNone
	}
	if l, _, ok := evalGaussianConstant(left); ok {
		if r, _, ok := evalGaussianConstant(right); ok {
			return compareNumbers(sign, l, r)
		}
	}
	truth := pwOpen
	dfTry(func() {
		l, r := v.fromAST(left), v.fromAST(right)
		gap := v.sub(l, r)
		if !l.isConstant() || !r.isConstant() {
			signs := 0
			if pwAssumedReal(comparison) && v.isReal(l) && v.isReal(r) {
				signs = v.signSet(gap)
			}
			truth = compareSigns(sign, signs)
			return
		}
		truth = compareConstants(v, sign, l, r, gap)
	})
	if truth == pwOpen && anyAssumptionInForce() {
		truth = decideAssumed(sign, left, right)
	}
	if truth == pwOpen && pwConstantText(comparison) {
		// Two constants whose normal forms differ although they may be equal: sin(1)^2+cos(1)^2 = 1.
		if zero, err := solveDecideZero(ast.Format(ast.NewSub(left, right))); err == nil && zero {
			return compareSign(sign, 0)
		}
	}
	return truth
}

// withoutValue reports a division by the number zero in e, or a negative power of it.
func withoutValue(e ast.Expr) bool {
	isZero := func(e ast.Expr) bool {
		q, _, ok := evalGaussianConstant(e)
		return ok && q.re.Sign() == 0 && q.im.Sign() == 0
	}
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if b, ok := n.(*ast.BinaryExpr); ok && !found {
			switch b.Op {
			case ast.BinaryDiv:
				found = isZero(b.Right)
			case ast.BinaryPow:
				q, _, ok := evalGaussianConstant(b.Right)
				found = ok && q.im.Sign() == 0 && q.re.Sign() < 0 && isZero(b.Left)
			}
		}
		return n
	})
	return found
}

// compareNumbers decides a comparison of two numbers a + b*i with rational a and b.
func compareNumbers(sign string, l, r gaussianRat) pwTruth {
	order, equal := l.re.Cmp(r.re), l.re.Cmp(r.re) == 0 && l.im.Cmp(r.im) == 0
	switch {
	case sign == ast.EqualHead:
		return pwTruthOf(equal)
	case sign == ast.NotEqualHead:
		return pwTruthOf(!equal)
	case l.im.Sign() != 0 || r.im.Sign() != 0:
		return pwNone
	}
	return compareSign(sign, order)
}

// compareConstants decides a comparison of two constants, gap being their difference.
func compareConstants(v *dfEnv, sign string, l, r, gap *dfForm) pwTruth {
	if v.isReal(l) && v.isReal(r) {
		if gap.isZero() {
			return compareSign(sign, 0)
		}
		if s := v.sign(gap); s != 0 {
			return compareSign(sign, s)
		}
		return pwOpen
	}
	// Numbers that are not real are equal or not, and in no order.
	equal := pwOpen
	if gap.isZero() {
		equal = pwTrue
	} else if re, im, ok := v.parts(gap); ok && (v.sign(re) != 0 || v.sign(im) != 0) {
		equal = pwFalse
	}
	switch {
	case sign == ast.EqualHead:
		return equal
	case sign == ast.NotEqualHead && equal != pwOpen:
		return pwTruthOf(equal == pwFalse)
	case sign == ast.NotEqualHead:
		return pwOpen
	}
	for _, side := range []*dfForm{l, r} {
		if _, im, ok := v.parts(side); ok && !im.isZero() && v.sign(im) != 0 {
			return pwNone
		}
	}
	return pwOpen
}

// decideAssumed decides left sign right by the assumptions alone, in which a symbol is complex until
// one says that it is real (assumption_relations.go). An equation among them, a = 1, gives a its value.
func decideAssumed(sign string, left, right ast.Expr) pwTruth {
	l, r := substituteAssumedValues(left), substituteAssumedValues(right)
	if !sameExprAST(l, left) || !sameExprAST(r, right) {
		var truth pwTruth
		withoutAssumptions(valuedSymbols(), func() { truth = decideConstants(ast.NewCall(sign, l, r)) })
		if truth != pwOpen {
			return truth
		}
	}
	if (sign == ast.NotEqualHead || sign == ast.EqualHead) && assumedDifferent(l, r) {
		return pwTruthOf(sign == ast.NotEqualHead)
	}
	return compareSigns(sign, assumptionDifferenceSigns(l, r))
}

// valuedSymbols are the symbols to which an equation among the assumptions gives a value.
func valuedSymbols() []string {
	values, _ := assumedValues()
	names := make([]string, len(values))
	for i, s := range values {
		names[i] = s.name
	}
	return names
}

// pwAssumedReal reports whether the comparison has symbols and every one is assumed to be real.
func pwAssumedReal(comparison ast.Expr) bool {
	symbols := map[string]bool{}
	collectSymbolNames(comparison, symbols)
	found := false
	for name := range symbols {
		if _, constant := IsBuiltinConstantName(name); constant {
			continue
		}
		if !snapshotSymbolAssumptions(name).Real {
			return false
		}
		found = true
	}
	return found
}

// compareSigns is the truth of a comparison whose difference left - right has one of the signs, a set
// of dfNeg, dfNil and dfPos, or 0 when nothing is known of it. It is open when the signs disagree.
func compareSigns(sign string, signs int) pwTruth {
	truth := pwOpen
	for _, one := range []struct{ of, sign int }{{dfNeg, -1}, {dfNil, 0}, {dfPos, 1}} {
		if signs&one.of == 0 {
			continue
		}
		t := compareSign(sign, one.sign)
		if truth != pwOpen && t != truth {
			return pwOpen
		}
		truth = t
	}
	return truth
}

// pwConstantText reports a comparison without symbols and without a division, whose sides then
// have a value.
func pwConstantText(comparison ast.Expr) bool {
	symbols := map[string]bool{}
	collectSymbolNames(comparison, symbols)
	for name := range symbols {
		if _, constant := IsBuiltinConstantName(name); !constant {
			return false
		}
	}
	divides := false
	mapExprAST(comparison, func(e ast.Expr) ast.Expr {
		if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryDiv || b.Op == ast.BinaryPow) {
			if q, _, ok := evalGaussianConstant(b.Right); !ok || q.im.Sign() != 0 || q.re.Sign() <= 0 {
				divides = true
			}
		}
		return e
	})
	return !divides
}

// compareSign is the truth of a comparison whose difference left - right has the sign s.
func compareSign(sign string, s int) pwTruth {
	switch sign {
	case ast.LessHead:
		return pwTruthOf(s < 0)
	case ast.LessEqualHead:
		return pwTruthOf(s <= 0)
	case ast.GreaterHead:
		return pwTruthOf(s > 0)
	case ast.GreaterEqualHead:
		return pwTruthOf(s >= 0)
	case ast.EqualHead:
		return pwTruthOf(s == 0)
	case ast.NotEqualHead:
		return pwTruthOf(s != 0)
	}
	return pwOpen
}

// ---- reducing ----

// pwReduce takes the decided conditions out of e. The result is pwUndefined when e has no value, and
// may hold pwUndefined as the value of a case.
func pwReduce(e ast.Expr, decide pwDecide) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner := pwReduce(n.Expr, decide)
		if isPwUndefined(inner) {
			return pwUndefined
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}
	case *ast.BinaryExpr:
		left, right := pwReduce(n.Left, decide), pwReduce(n.Right, decide)
		if isPwUndefined(left) || isPwUndefined(right) {
			return pwUndefined
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		if ast.IsPiecewiseCall(n) {
			return reduceCases(ast.PiecewiseCases(n), decide)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = pwReduce(a, decide)
			if isPwUndefined(args[i]) && !ast.IsListCall(n) {
				return pwUndefined
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

func reduceCases(cases []ast.Case, decide pwDecide) ast.Expr {
	var kept []ast.Case
	for _, c := range cases {
		if c.Condition == nil {
			kept = append(kept, ast.Case{Value: pwReduce(c.Value, decide)})
			break
		}
		condition, truth := reduceCondition(c.Condition, decide)
		if truth == pwFalse {
			continue
		}
		if truth == pwNone {
			break
		}
		value := pwReduce(c.Value, decide)
		if truth == pwTrue {
			kept = append(kept, ast.Case{Value: value})
			break
		}
		kept = append(kept, ast.Case{Value: value, Condition: condition})
	}
	for len(kept) > 0 && isPwUndefined(kept[len(kept)-1].Value) {
		kept = kept[:len(kept)-1] // where no case is left, the function is undefined anyway
	}
	switch {
	case len(kept) == 0:
		return pwUndefined
	case kept[0].Condition == nil:
		return kept[0].Value
	}
	return ast.NewPiecewise(kept)
}

// reduceCondition decides a condition, or leaves out the parts of it that are decided.
func reduceCondition(c ast.Expr, decide pwDecide) (ast.Expr, pwTruth) {
	if sign, left, right, ok := ast.ComparisonParts(c); ok {
		left, right = pwReduce(left, decide), pwReduce(right, decide)
		if isPwUndefined(left) || isPwUndefined(right) {
			return nil, pwNone
		}
		reduced := ast.NewCall(sign, left, right)
		if holdsCases(left) || holdsCases(right) {
			return reduced, pwOpen
		}
		return reduced, decide(reduced)
	}
	head, parts, ok := ast.ConnectiveParts(c)
	if !ok {
		return c, pwOpen
	}
	settles, neutral := pwFalse, pwTrue // of a conjunction
	if head == ast.OrHead {
		settles, neutral = pwTrue, pwFalse
	}
	var open []ast.Expr
	none := false
	for _, p := range parts {
		reduced, truth := reduceCondition(p, decide)
		switch truth {
		case settles:
			return nil, settles
		case neutral:
		case pwNone:
			none = true
			open = append(open, p)
		default:
			open = append(open, reduced)
		}
	}
	switch {
	case len(open) == 0:
		return nil, neutral
	case none && len(open) == 1:
		return nil, pwNone
	}
	return ast.NewConnective(head, open...), pwOpen
}

// ---- lifting ----

// pwCase is a case of a lifted expression: a nil condition always holds, and a nil value is
// undefined. No value and no side of a condition holds a function by cases. The first condition
// that holds counts.
type pwCase struct {
	value, condition ast.Expr
}

var errTooManyCases = fmt.Errorf("the expression has more than %d cases", pwMaxCases)

// pwLift writes e as one list of cases, taking apart its conditions one after the other.
func pwLift(e ast.Expr, decide pwDecide) ([]pwCase, error) {
	count := 0
	var lift func(e ast.Expr, known map[string]pwTruth) ([]pwCase, error)
	lift = func(e ast.Expr, known map[string]pwTruth) ([]pwCase, error) {
		e = pwReduce(e, func(c ast.Expr) pwTruth {
			if t, ok := known[ast.Format(c)]; ok {
				return t
			}
			return decide(c)
		})
		if isPwUndefined(e) {
			e = nil
		}
		var condition ast.Expr
		if e != nil {
			condition = firstCondition(e)
		}
		if condition == nil {
			if count++; count > pwMaxCases {
				return nil, errTooManyCases
			}
			return []pwCase{{value: e}}, nil
		}
		branch := func(truth pwTruth) ([]pwCase, error) {
			assumed := map[string]pwTruth{}
			for text, t := range known {
				assumed[text] = t
			}
			assumeCondition(condition, truth, assumed)
			decided := func(e ast.Expr) ast.Expr { return replaceCondition(e, condition, truth) }
			return lift(decided(e), assumed)
		}
		holds, err := branch(pwTrue)
		if err != nil {
			return nil, err
		}
		fails, err := branch(pwFalse)
		if err != nil {
			return nil, err
		}
		for i, c := range holds {
			if c.condition == nil {
				holds[i].condition = condition
			} else {
				holds[i].condition = ast.NewConnective(ast.AndHead, condition, c.condition)
			}
		}
		return append(holds, fails...), nil
	}
	return lift(e, map[string]pwTruth{})
}

// firstCondition is the condition of the first case of a function by cases in e whose conditions
// hold no function by cases themselves, and nil when e has none.
func firstCondition(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return firstCondition(n.Expr)
	case *ast.BinaryExpr:
		if c := firstCondition(n.Left); c != nil {
			return c
		}
		return firstCondition(n.Right)
	case *ast.CallExpr:
		if ast.IsPiecewiseCall(n) {
			if inner := firstCondition(n.Args[1]); inner != nil {
				return inner
			}
			return n.Args[1]
		}
		for _, a := range n.Args {
			if c := firstCondition(a); c != nil {
				return c
			}
		}
	}
	return nil
}

// replaceCondition drops or settles every case of e that has this very condition first in its list.
func replaceCondition(e, condition ast.Expr, truth pwTruth) ast.Expr {
	text := ast.Format(condition)
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.CallExpr:
			if ast.IsPiecewiseCall(n) && ast.Format(n.Args[1]) == text {
				if truth == pwTrue {
					return walk(n.Args[0])
				}
				switch rest := n.Args[2:]; {
				case len(rest) == 0:
					return pwUndefined
				case len(rest) == 1:
					return walk(rest[0])
				default:
					return walk(&ast.CallExpr{Callee: n.Callee, Args: rest})
				}
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	return walk(e)
}

// assumeCondition records what follows for the comparisons of c when it holds or fails.
func assumeCondition(c ast.Expr, truth pwTruth, known map[string]pwTruth) {
	if _, _, _, ok := ast.ComparisonParts(c); ok {
		known[ast.Format(c)] = truth
		known[ast.Format(ast.NegateCondition(c))] = pwTruthOf(truth == pwFalse)
		return
	}
	head, parts, _ := ast.ConnectiveParts(c)
	if head == ast.AndHead && truth == pwTrue || head == ast.OrHead && truth == pwFalse {
		for _, p := range parts {
			assumeCondition(p, truth, known)
		}
	}
}

// casesExpression is the function with these cases, and pwUndefined when it has no value anywhere.
func casesExpression(cases []pwCase) ast.Expr {
	last := -1
	for i, c := range cases {
		if c.value != nil {
			last = i
		}
	}
	var out []ast.Case
	var outside []ast.Expr // the conditions of the values that are undefined, negated
	for _, c := range cases[:last+1] {
		if c.value == nil {
			if c.condition != nil {
				outside = append(outside, ast.NegateCondition(c.condition))
			}
			continue
		}
		parts := outside
		if c.condition != nil {
			parts = append(slices.Clone(outside), c.condition)
		}
		one := ast.Case{Value: c.value}
		if len(parts) > 0 {
			one.Condition = ast.NewConnective(ast.AndHead, parts...)
		}
		out = append(out, one)
	}
	switch {
	case len(out) == 0:
		return pwUndefined
	case out[0].Condition == nil:
		return out[0].Value
	}
	return ast.NewPiecewise(out)
}

// pwText prints a reduced expression: a value that is undefined in part is written by cases first.
func pwText(e ast.Expr, decide pwDecide) (string, error) {
	if list, ok := e.(*ast.CallExpr); ok && ast.IsListCall(list) {
		entries := make([]string, len(list.Args))
		for i, a := range list.Args {
			var err error
			if entries[i], err = pwText(a, decide); err != nil {
				return "", err
			}
		}
		return "[" + strings.Join(entries, ", ") + "]", nil
	}
	if !isPwUndefined(e) && exprMentionsSymbol(e, pwUndefinedName) {
		cases, err := pwLift(e, decide)
		if err != nil {
			return "", err
		}
		e = casesExpression(cases)
	}
	if isPwUndefined(e) {
		return UndefinedText, nil
	}
	return ast.Format(e), nil
}

// ---- subs and simplify ----

// substituteIntoCases is the text of SubsArithmeticString for an expression with cases: the
// conditions between constants are decided first, so that a case that does not apply is never
// evaluated.
func substituteIntoCases(substituted ast.Expr) (string, error) {
	return pwText(foldNumbersAndSteps(pwReduce(substituted, decideConstants)), decideConstants)
}

// foldNumbersAndSteps is foldNumbers, and the values of the functions with a step at numbers.
func foldNumbersAndSteps(e ast.Expr) ast.Expr {
	folded, _ := foldNumbers(e)
	if stepped := foldStepValues(folded); !sameExprAST(stepped, folded) {
		folded, _ = foldNumbers(stepped)
	}
	return folded
}

// simplifyCases simplifies an expression with cases: it is written as one list of cases, and each
// value and each side of a condition is simplified on its own.
func simplifyCases(e ast.Expr) (string, error) {
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return "", err
	}
	simplify := func(e ast.Expr) ast.Expr {
		text, err := SimplifyExactString(ast.Format(e))
		if err != nil {
			return e
		}
		out, err := parseStandaloneExpr(text)
		if err != nil {
			return e
		}
		return out
	}
	for i, c := range cases {
		if c.value != nil {
			cases[i].value = simplify(c.value)
		}
		if c.condition != nil {
			cases[i].condition = mapComparisons(c.condition, func(sign string, left, right ast.Expr) ast.Expr {
				return ast.NewCall(sign, simplify(left), simplify(right))
			})
		}
	}
	// A side may have become a constant.
	return pwText(pwReduce(casesExpression(joinCases(cases)), decideConstants), decideConstants)
}

// mapComparisons rebuilds a condition with f of each comparison.
func mapComparisons(c ast.Expr, f func(sign string, left, right ast.Expr) ast.Expr) ast.Expr {
	if sign, left, right, ok := ast.ComparisonParts(c); ok {
		return f(sign, left, right)
	}
	head, parts, _ := ast.ConnectiveParts(c)
	out := make([]ast.Expr, len(parts))
	for i, p := range parts {
		out[i] = mapComparisons(p, f)
	}
	return ast.NewConnective(head, out...)
}

// joinCases joins neighbours with the same value: x < 0 and x > 3 with one value are one case, x < 0
// or x > 3. It leaves a condition alone that may have no truth value somewhere, since the function
// is then undefined there whatever the value of the case is.
func joinCases(cases []pwCase) []pwCase {
	var out []pwCase
	for _, c := range cases {
		n := len(out)
		if n == 0 || c.value == nil || out[n-1].value == nil || ast.Format(c.value) != ast.Format(out[n-1].value) ||
			!alwaysTrueOrFalse(out[n-1].condition) || !alwaysTrueOrFalse(c.condition) {
			out = append(out, c)
			continue
		}
		if c.condition == nil {
			out[n-1].condition = nil
		} else {
			out[n-1].condition = ast.NewConnective(ast.OrHead, out[n-1].condition, c.condition)
		}
	}
	return out
}

// alwaysTrueOrFalse reports a condition that has a truth value for all real values of its symbols.
func alwaysTrueOrFalse(c ast.Expr) bool {
	if c == nil {
		return true
	}
	ok := true
	mapComparisons(c, func(sign string, left, right ast.Expr) ast.Expr {
		ok = ok && definiteExprEntireByStructure(left) && definiteExprEntireByStructure(right)
		return ast.NewCall(sign, left, right)
	})
	return ok
}

// ---- the functions with a step ----

// foldStepValues replaces abs, sign, max, min, floor, ceiling, round, trunc, frac, mod and heaviside of
// numbers and exact constants by their values. heaviside(0) is left as it is: its value is a convention
// that this program does not fix, and mod(x, 0) has none.
//
// round goes to the even neighbour at a half, trunc towards 0, frac(x) is x - trunc(x), and mod(x, m)
// is x - m*floor(x/m), which has the sign of m.
func foldStepValues(e ast.Expr) ast.Expr {
	if !holdsCall(e, func(c *ast.CallExpr) bool { return stepFunctionName(c) != "" }) {
		return e
	}
	v := newDfEnv()
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok {
			if value, ok := v.stepValue(call); ok {
				return value
			}
		}
		return n
	})
}

// stepFunctionName is the plain name of a function with steps, and "" for any other call.
func stepFunctionName(c *ast.CallExpr) string {
	if c == nil || c.Callee == nil || len(c.Args) == 0 {
		return ""
	}
	name := strings.ToLower(c.Callee.Name)
	switch name {
	case "max", "min":
		return name
	case "mod":
		if len(c.Args) == 2 {
			return name
		}
	}
	if len(c.Args) != 1 {
		return ""
	}
	switch name {
	case "abs", "sign", "floor", "ceiling", "heaviside", "round", "trunc", "frac":
		return name
	case "modulus":
		return "abs"
	case "sgn":
		return "sign"
	case "ceil":
		return "ceiling"
	}
	return ""
}

func (v *dfEnv) stepValue(c *ast.CallExpr) (value ast.Expr, ok bool) {
	name := stepFunctionName(c)
	if name == "" {
		return nil, false
	}
	integer := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	dfTry(func() {
		args := make([]*dfForm, len(c.Args))
		for i, a := range c.Args {
			args[i] = v.fromAST(a)
			if !args[i].isConstant() || !v.isReal(args[i]) {
				return
			}
		}
		u := args[0]
		sign, known := 0, u.isZero()
		if !known && name != "max" && name != "min" && name != "mod" {
			sign = v.sign(u)
			known = sign != 0
		}
		switch name {
		case "abs":
			if known && sign >= 0 {
				value = c.Args[0]
			} else if known {
				value = v.constantAST(v.neg(u))
			}
		case "sign":
			if known {
				value = integer(int64(sign))
			}
		case "heaviside":
			if sign != 0 {
				value = integer(int64((sign + 1) / 2))
			}
		case "floor", "ceiling":
			if name == "ceiling" {
				u = v.neg(u)
			}
			n, ok := v.floorOf(u)
			if !ok {
				return
			}
			if name == "ceiling" {
				n.Neg(n)
			}
			value = ast.NewNumberLiteral(new(big.Rat).SetInt(n))
		case "round":
			if n, ok := v.roundOf(u); ok {
				value = ast.NewNumberLiteral(new(big.Rat).SetInt(n))
			}
		case "trunc", "frac":
			if !known {
				return
			}
			n, ok := v.floorOf(v.absOfSign(u, sign))
			if !ok {
				return
			}
			if sign < 0 {
				n.Neg(n)
			}
			whole := new(big.Rat).SetInt(n)
			if name == "trunc" {
				value = ast.NewNumberLiteral(whole)
			} else {
				value = v.constantAST(v.sub(u, dfRatForm(whole)))
			}
		case "mod":
			m := args[1]
			if m.isZero() || !m.isConstant() || v.sign(m) == 0 {
				return
			}
			if n, ok := v.floorOf(v.mul(u, v.inv(m))); ok {
				value = v.constantAST(v.sub(u, v.mul(m, dfRatForm(new(big.Rat).SetInt(n)))))
			}
		case "max", "min":
			best := 0
			for i := 1; i < len(args); i++ {
				gap := v.sub(args[i], args[best])
				if gap.isZero() {
					continue
				}
				s := v.sign(gap)
				if s == 0 {
					return
				}
				if (s > 0) == (name == "max") {
					best = i
				}
			}
			value = c.Args[best]
		}
	})
	return value, value != nil
}

// floorOf is the floor of a real constant.
func (v *dfEnv) floorOf(u *dfForm) (*big.Int, bool) {
	if q, ok := u.rat(); ok {
		return new(big.Int).Div(q.Num(), q.Denom()), true
	}
	return v.floorOfConstant(u)
}

func (v *dfEnv) absOfSign(u *dfForm, sign int) *dfForm {
	if sign < 0 {
		return v.neg(u)
	}
	return u
}

// roundOf is the integer nearest to a real constant, the even one of two at the same distance.
func (v *dfEnv) roundOf(u *dfForm) (*big.Int, bool) {
	if q, ok := u.rat(); ok {
		return roundHalfEven(q), true
	}
	return v.floorOf(v.add(u, dfRatForm(big.NewRat(1, 2)))) // an irrational number is not halfway
}

func roundHalfEven(q *big.Rat) *big.Int {
	up := new(big.Rat).Add(q, big.NewRat(1, 2))
	n := new(big.Int).Div(up.Num(), up.Denom())
	if up.IsInt() && n.Bit(0) == 1 {
		n.Sub(n, big.NewInt(1))
	}
	return n
}

// stepsAsCases writes the calls of the functions named by cases: max, min, heaviside, and abs and sign
// of a real argument. ok is false when e has none of them. heaviside(u) is 0 for u < 0 and 1 for
// u > 0, and undefined at u = 0.
func stepsAsCases(e ast.Expr, names ...string) (out ast.Expr, ok bool) {
	named := func(c *ast.CallExpr) bool { return slices.Contains(names, stepFunctionName(c)) }
	if !holdsCall(e, named) {
		return nil, false
	}
	minus := func(e ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e} }
	zero, one := ast.NewNumberLiteral(new(big.Rat)), ast.NewNumberLiteral(big.NewRat(1, 1))
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, isCall := n.(*ast.CallExpr)
		if !isCall || !named(call) {
			return n
		}
		switch stepFunctionName(call) {
		case "heaviside":
			u := call.Args[0]
			return ast.NewPiecewise([]ast.Case{
				{Value: zero, Condition: ast.NewCall(ast.LessHead, u, zero)},
				{Value: one, Condition: ast.NewCall(ast.GreaterHead, u, zero)},
			})
		case "abs":
			u := call.Args[0]
			return ast.NewPiecewise([]ast.Case{{Value: minus(u), Condition: ast.NewCall(ast.LessHead, u, zero)}, {Value: u}})
		case "sign":
			u := call.Args[0]
			return ast.NewPiecewise([]ast.Case{
				{Value: ast.NewNumberLiteral(big.NewRat(-1, 1)), Condition: ast.NewCall(ast.LessHead, u, zero)},
				{Value: one, Condition: ast.NewCall(ast.GreaterHead, u, zero)},
				{Value: zero},
			})
		case "max", "min":
			sign := ast.GreaterHead
			if stepFunctionName(call) == "min" {
				sign = ast.LessHead
			}
			// The first argument that is beyond all the later ones; the last one when none is.
			last := len(call.Args) - 1
			if last == 0 {
				return call.Args[0]
			}
			cases := make([]ast.Case, last+1)
			for i, a := range call.Args[:last] {
				var beyond []ast.Expr
				for _, later := range call.Args[i+1:] {
					beyond = append(beyond, ast.NewCall(sign, a, later))
				}
				cases[i] = ast.Case{Value: a, Condition: ast.NewConnective(ast.AndHead, beyond...)}
			}
			cases[last] = ast.Case{Value: call.Args[last]}
			return ast.NewPiecewise(cases)
		}
		return n
	}), true
}

// stepsRoute reads an expression that the engine has declined, and writes its max, min and heaviside
// by cases. ok is false when it has none of them.
func stepsRoute(text string) (ast.Expr, bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, false
	}
	return stepsAsCases(parsed, "max", "min", "heaviside")
}
