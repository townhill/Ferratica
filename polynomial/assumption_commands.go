package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"slices"
	"strings"

	"ferratica/ast"
)

// What the commands other than simplify do with the assumptions in force: they rewrite their input by
// the rules of assumption_rewrite.go, take symbols from facts where they decide signs, and leave out of
// their conditions what follows from the assumptions.

// ForgetAssumptions removes the assumptions about the names, and every comparison in which one of them
// stands. A variable of integration, of a sum or of a limit is another symbol than the one of its name
// outside, so a command forgets what was assumed about it.
func ForgetAssumptions(names ...string) {
	assumptionRegistry.Lock()
	defer assumptionRegistry.Unlock()
	for _, name := range names {
		delete(assumptionRegistry.bySymbol, name)
	}
	assumptionRegistry.relations = slices.DeleteFunc(slices.Clone(assumptionRegistry.relations), func(r *assumedRelation) bool {
		return slices.ContainsFunc(names, func(name string) bool { return r.names[name] })
	})
}

// RewriteUnderAssumptions is expr with the values that equations among the assumptions give to symbols,
// rewritten by the rules that hold under the assumptions. An expression that no rule changes, or that
// cannot be read, is returned as it is.
func RewriteUnderAssumptions(expr string) string {
	if !anyAssumptionInForce() {
		return expr
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return expr
	}
	valued := substituteAssumedValues(parsed)
	w := newAssumptionRewriter()
	var rewritten ast.Expr
	withoutAnyAssumption(func() { rewritten = w.rewrite(valued) })
	if sameExprAST(rewritten, parsed) {
		return expr
	}
	return complexLiteralPublicNotation(TidyDisplayString(assumptionFoldPowers(ast.Format(rewritten))))
}

// RewriteResultUnderAssumptions is RewriteUnderAssumptions for a result: one that the rules change is
// simplified as well, whole or, for the terms of a series, one term at a time. A result that they do not
// change keeps its form.
//
// A function by cases is simplified case by case, without the cases that the assumptions exclude.
func RewriteResultUnderAssumptions(result string, terms bool) string {
	out := RewriteUnderAssumptions(result)
	if cases, ok := readCases(out); ok && anyAssumptionInForce() {
		if simple, err := simplifyCases(cases); err == nil {
			return complexLiteralPublicNotation(simple)
		}
		return out
	}
	if out == result {
		return result
	}
	if byTerm, ok := simplifiedTerms(out); ok && len(byTerm) <= len(out) {
		out = byTerm
	}
	if terms {
		return out
	}
	if whole, err := SimplifyAutoString(out); err == nil && len(whole) < len(out) {
		return whole
	}
	return out
}

// simplifiedTerms simplifies each term of a sum.
func simplifiedTerms(text string) (string, bool) {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return "", false
	}
	var simplify func(e ast.Expr) (ast.Expr, bool)
	simplify = func(e ast.Expr) (ast.Expr, bool) {
		if n, ok := e.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
			l, okL := simplify(n.Left)
			r, okR := simplify(n.Right)
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, okL && okR
		}
		out, err := SimplifyAutoString(ast.Format(e))
		if err != nil {
			return nil, false
		}
		term, err := parseStandaloneExpr(out)
		return term, err == nil
	}
	out, ok := simplify(e)
	if !ok {
		return "", false
	}
	return complexLiteralPublicNotation(TidyDisplayString(ast.Format(out))), true
}

// OpenConditions returns the conditions that do not follow from the assumptions in force. It is an
// error when the assumptions contradict one: a result that needs it says nothing then.
func OpenConditions(conditions []string) ([]string, error) {
	if !anyAssumptionInForce() || len(conditions) == 0 {
		return conditions, nil
	}
	var open []string
	for _, c := range conditions {
		holds, fails := assumptionsDecide(c)
		if fails {
			return nil, fmt.Errorf("the result that was found holds only for %s, which contradicts the assumptions", c)
		}
		if !holds {
			open = append(open, c)
		}
	}
	return open, nil
}

// PointsUnderAssumptions leaves out the points, equations such as x = 3, that the assumptions exclude,
// and rewrites the others: x = a is x = 1 for a = 1.
func PointsUnderAssumptions(points []string) []string {
	var out []string
points:
	for _, p := range points {
		if strings.Contains(p, " and ") { // it fails when one part does
			for _, part := range strings.Split(p, " and ") {
				if _, fails := assumptionsDecide(part); fails {
					continue points
				}
			}
			out = append(out, p)
			continue
		}
		if _, excluded := assumptionsDecide(p); excluded {
			continue
		}
		if name, at, ok := strings.Cut(p, " = "); ok {
			p = name + " = " + RewriteUnderAssumptions(at)
		}
		out = append(out, p)
	}
	return out
}

// assumptionsDecide reports whether a comparison, or a chain, holds or fails at every point that
// satisfies the assumptions. Neither is set for one that cannot be read or decided.
func assumptionsDecide(condition string) (holds, fails bool) {
	sides, ops := splitComparisons(condition)
	if len(ops) == 0 || len(sides) != len(ops)+1 {
		return false, false
	}
	exprs := make([]ast.Expr, len(sides))
	for i, side := range sides {
		var err error
		if exprs[i], err = parseStandaloneExpr(strings.TrimSpace(side)); err != nil {
			return false, false
		}
		exprs[i] = substituteAssumedValues(exprs[i])
	}
	holds = true
	for i, op := range ops {
		if op == "!=" && assumedDifferent(exprs[i], exprs[i+1]) {
			continue
		}
		signs := assumptionDifferenceSigns(exprs[i], exprs[i+1])
		allowed := assumptionSigns[op]
		holds = holds && signs != 0 && signs&^allowed == 0
		fails = fails || signs != 0 && signs&allowed == 0
	}
	return holds, fails
}

// assumedDifferent reports whether left != right is one of the assumptions, or left - right is a symbol
// that is not 0. It holds for complex values too.
func assumedDifferent(left, right ast.Expr) (different bool) {
	v := newAssumptionEnv()
	dfTry(func() {
		u := v.fromAST(ast.NewSub(left, right))
		for _, name := range assumedSymbols() {
			s := snapshotSymbolAssumptions(name)
			different = different || (s.NonZero || s.Positive || s.Negative) &&
				(u.equal(dfSymbolForm(name)) || v.neg(u).equal(dfSymbolForm(name)))
		}
		for _, r := range assumedRelations() {
			if r.op == "!=" {
				w := v.fromAST(ast.NewSub(r.left, r.right))
				different = different || u.equal(w) || v.neg(u).equal(w)
			}
		}
	})
	return different
}

// assumptionDifferenceSigns is the set of the signs that left - right can have under the assumptions,
// or 0 when it is not known to be real. abs(w) is compared with a bound through w and -w.
func assumptionDifferenceSigns(left, right ast.Expr) int {
	signsOf := func(l, r ast.Expr) (signs int) {
		v := newAssumptionEnv()
		dfTry(func() {
			v.knowAssumptions()
			u := v.fromAST(ast.NewSub(l, r))
			if v.isReal(u) {
				signs = v.signSet(u)
			}
		})
		return signs
	}
	signs := signsOf(left, right)
	if w, isAbs := assumptionAbsArg(left); isAbs && signs&(signs-1) != 0 {
		above, below := signsOf(w, right), signsOf(assumptionNegate(w), right)
		if above != 0 && below != 0 {
			// abs(w) - c is the larger of w - c and -w - c.
			both := 0
			for _, a := range []int{dfNeg, dfNil, dfPos} {
				for _, b := range []int{dfNeg, dfNil, dfPos} {
					if above&a != 0 && below&b != 0 {
						both |= max(a, b)
					}
				}
			}
			signs &= both
		}
	}
	return signs
}

// assumedSign is the sign of a text under the assumptions, dfNeg, dfNil or dfPos, or 0 when they do not
// decide it.
func assumedSign(text string) int {
	if !anyAssumptionInForce() {
		return 0
	}
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return 0
	}
	signs := assumptionDifferenceSigns(e, ast.NewNumberLiteral(new(big.Rat)))
	if signs&(signs-1) != 0 {
		return 0
	}
	return signs
}

var assumptionNameInText = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*`)

// AssumedValuesInEquation is assumedValuesInText for the equations of a differential system.
func AssumedValuesInEquation(text string) string { return assumedValuesInText(text) }

// assumedValuesInText puts the values that equations among the assumptions give to symbols in a text
// that the expression parser does not read, such as a differential equation. A name before a
// parenthesis is a function and stays.
func assumedValuesInText(text string) string {
	values, _ := assumedValues()
	if len(values) == 0 {
		return text
	}
	var b strings.Builder
	last := 0
	for _, at := range assumptionNameInText.FindAllStringIndex(text, -1) {
		if at[0] > 0 && text[at[0]-1] >= '0' && text[at[0]-1] <= '9' || strings.HasPrefix(strings.TrimSpace(text[at[1]:]), "(") {
			continue
		}
		for _, s := range values {
			if s.name == text[at[0]:at[1]] {
				b.WriteString(text[last:at[0]] + "(" + assumptionText(s.value) + ")")
				last = at[1]
			}
		}
	}
	return b.String() + text[last:]
}

// assumptionSample is a point that satisfies the assumptions, for the symbols they speak of. It is nil
// when there are none, or none was found.
func assumptionSample() map[string]float64 {
	if !anyAssumptionInForce() {
		return nil
	}
	v := newAssumptionEnv()
	if _, ok := dfTry(v.knowAssumptions); !ok || len(v.facts.list) == 0 {
		return nil
	}
	points := v.samplePoints(nil, 1)
	if len(points) == 0 {
		return nil
	}
	return points[0]
}
