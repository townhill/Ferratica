package polynomial

import (
	"fmt"
	"math/big"
	"slices"

	"ferratica/ast"
)

// The real line cut at the points where the cases of a function change.
//
// A comparison l < r in the variable x changes its truth only at a zero of l - r, at a point where a
// side is not continuous, and at an end of the set where a side is real. The points come from the
// analysis of the definite integral (criticalFunctions and zerosOn), which finds all of them or
// aborts. On an open interval between two neighbours every comparison has one truth value, that of
// any point inside, which a rational number decides exactly.
//
// A comparison with parameters is taken when l - r is linear in x and the sign of the coefficient of x
// is known; its one zero must be comparable with the other points. Nothing is assumed about a
// parameter that the user has not assumed.

// pwCell is a point of the line, or an open interval between two neighbouring points.
type pwCell struct {
	at    *dfForm // the point, nil for an interval
	r     dfRange // the interval
	value ast.Expr
	// open: whether a condition holds at the point is not decided, so its value is not known.
	open bool
}

func (c pwCell) isPoint() bool { return c.at != nil }

// pwLine is a part of the line, cut into intervals and the points between them, in order. A value nil
// is undefined.
type pwLine struct {
	v        *dfEnv
	variable string
	cells    []pwCell
}

type pwComparison struct {
	expr  ast.Expr
	zeros map[string]bool // the keys of the zeros of left - right
	// With parameters: the zero, and the sign of left - right above it.
	zero  *dfForm
	above int
}

// cutLine cuts the range at the points where a condition of e changes, and at the points in marks. why
// is the reason when it cannot. abs and sign in a condition, as in x > abs(x - 3), are written by cases
// when the points are not found with them.
func cutLine(v *dfEnv, e ast.Expr, variable string, r dfRange, marks ...*dfForm) (line *pwLine, why string) {
	assumed := v.facts.assumed
	if line, why = v.cutLineOnce(e, variable, r, marks...); line != nil {
		return line, ""
	}
	rewritten := false
	plain := mapExprAST(e, func(n ast.Expr) ast.Expr {
		if _, _, _, ok := ast.ComparisonParts(n); !ok {
			return n
		}
		byCases, ok := stepsAsCases(n, "abs", "sign")
		if !ok {
			return n
		}
		rewritten = true
		return byCases
	})
	if rewritten {
		v.facts.assumed = assumed
		if line, _ := v.cutLineOnce(plain, variable, r, marks...); line != nil {
			return line, ""
		}
	}
	return nil, why
}

func (v *dfEnv) cutLineOnce(e ast.Expr, variable string, r dfRange, marks ...*dfForm) (line *pwLine, why string) {
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return nil, err.Error()
	}
	why, ok := dfTry(func() {
		v.facts.variable = variable
		line = &pwLine{v: v, variable: variable}
		comparisons, points := line.comparisons(cases, r)
		for _, p := range marks {
			if v.contains(r, p) {
				points = append(points, p)
			}
		}
		points = v.orderPoints(points)
		line.fill(cases, comparisons, points, r)
	})
	if !ok {
		return nil, why
	}
	return line, ""
}

// orderPoints sorts the points and drops equal ones. It aborts when two are in no known order.
func (v *dfEnv) orderPoints(points []*dfForm) []*dfForm {
	for i, p := range points {
		for _, q := range points[:i] {
			if gap := v.sub(p, q); !gap.isZero() && v.sign(gap) == 0 {
				v.facts.openOrder = gap
				v.fail(fmt.Sprintf("the points %s and %s where the cases change could not be ordered", v.format(q), v.format(p)))
			}
		}
	}
	return v.sortConstants(points)
}

// comparisons lists the comparisons in the variable, by text, and the points of the range where one
// of them may change.
func (l *pwLine) comparisons(cases []pwCase, r dfRange) (map[string]*pwComparison, []*dfForm) {
	v := l.v
	found := map[string]*pwComparison{}
	var points []*dfForm
	x := dfSymbolForm(dfVariableName)
	for _, c := range cases {
		if c.condition == nil {
			continue
		}
		mapComparisons(c.condition, func(sign string, left, right ast.Expr) ast.Expr {
			comparison := ast.NewCall(sign, left, right)
			text := ast.Format(comparison)
			if found[text] != nil || !containsVariable(comparison, l.variable) {
				return comparison
			}
			one := &pwComparison{expr: comparison, zeros: map[string]bool{}}
			found[text] = one
			a := v.substitute(v.fromAST(left), l.variable, x)
			b := v.substitute(v.fromAST(right), l.variable, x)
			gap := v.sub(a, b)
			if v.hasParameters(a) || v.hasParameters(b) {
				points = append(points, l.linearComparison(one, gap, text, r)...)
				return comparison
			}
			critical, blocked := v.criticalFunctions(a, b)
			if blocked != "" {
				v.fail("the condition " + text + " could not be analysed: " + blocked)
			}
			for _, c := range critical {
				if c.singular || c.radicand {
					points = append(points, v.zerosOn(c.g, r)...)
				}
			}
			if gap.hasSymbol(dfVariableName) {
				for _, z := range v.zerosOn(gap, r) {
					one.zeros[z.key()] = true
					points = append(points, z)
				}
			}
			return comparison
		})
	}
	return found, points
}

// hasParameters reports a symbol other than the variable.
func (v *dfEnv) hasParameters(u *dfForm) bool {
	names := map[string]bool{}
	u.symbols(names)
	delete(names, dfVariableName)
	return len(names) > 0
}

func (l *pwLine) linearComparison(one *pwComparison, gap *dfForm, text string, r dfRange) []*dfForm {
	v := l.v
	c1, c0, ok := v.linearIn(gap, dfVariableName)
	if !ok {
		v.fail("the condition " + text + " could not be solved for " + l.variable)
	}
	one.above = v.sign(c1)
	if one.above == 0 {
		v.fail("the condition " + text + " depends on the sign of " + v.format(c1))
	}
	one.zero = v.neg(v.mul(c0, v.inv(c1)))
	for _, side := range []*dfForm{r.lo, r.hi} {
		if side == nil {
			continue
		}
		if gap := v.sub(one.zero, side); !gap.isZero() && v.sign(gap) == 0 {
			v.facts.openOrder = gap
			v.fail(fmt.Sprintf("the bound %s could not be compared with %s, where the cases change", v.format(side), v.format(one.zero)))
		}
	}
	if !v.contains(r, one.zero) {
		return nil
	}
	return []*dfForm{one.zero}
}

// fill finds the value on every cell.
func (l *pwLine) fill(cases []pwCase, comparisons map[string]*pwComparison, points []*dfForm, r dfRange) {
	lo := r.lo
	for i := 0; i <= len(points); i++ {
		hi := r.hi
		if i < len(points) {
			hi = points[i]
		}
		l.cells = append(l.cells, l.cell(cases, comparisons, pwCell{r: dfRange{lo, hi}}))
		if i < len(points) {
			l.cells = append(l.cells, l.cell(cases, comparisons, pwCell{at: points[i]}))
		}
		lo = hi
	}
}

func (l *pwLine) cell(cases []pwCase, comparisons map[string]*pwComparison, c pwCell) pwCell {
	var sample ast.Expr
	if c.isPoint() {
		sample = l.v.constantAST(c.at)
	} else if q, ok := l.v.interiorPoint(c.r, big.NewRat(1, 2)); ok {
		sample = ast.NewNumberLiteral(q)
	}
	for _, one := range cases {
		truth := pwTrue
		if one.condition != nil {
			_, truth = reduceCondition(one.condition, func(comparison ast.Expr) pwTruth {
				return l.truth(comparisons[ast.Format(comparison)], comparison, c, sample)
			})
		}
		switch truth {
		case pwTrue:
			c.value = one.value
			return c
		case pwNone:
			return c
		case pwOpen:
			if !c.isPoint() {
				l.v.fail("the condition " + ast.Format(one.condition) + " is not decided")
			}
			c.open = true
			return c
		}
	}
	return c
}

// truth is the truth of a comparison on a cell, with sample a number in it.
func (l *pwLine) truth(one *pwComparison, comparison ast.Expr, c pwCell, sample ast.Expr) pwTruth {
	if one == nil {
		return decideComparison(l.v, comparison)
	}
	sign, left, right, _ := ast.ComparisonParts(comparison)
	if one.zero != nil {
		var gap *dfForm
		switch {
		case c.isPoint():
			gap = l.v.sub(c.at, one.zero)
		case c.r.lo != nil:
			// No zero lies inside the cell, so it is above the zero when its lower end is not below.
			gap = l.v.sub(c.r.lo, one.zero)
			if gap.isZero() {
				return compareSign(sign, one.above)
			}
		case c.r.hi != nil:
			gap = l.v.sub(c.r.hi, one.zero)
			if gap.isZero() {
				return compareSign(sign, -one.above)
			}
		}
		if gap == nil {
			return pwOpen
		}
		if gap.isZero() {
			return compareSign(sign, 0)
		}
		s := l.v.sign(gap)
		if s == 0 {
			return pwOpen
		}
		return compareSign(sign, s*one.above)
	}
	if c.isPoint() && one.zeros[c.at.key()] {
		return compareSign(sign, 0)
	}
	if sample == nil {
		return pwOpen
	}
	return decideComparison(l.v, ast.NewCall(sign,
		substituteSymbolAST(left, l.variable, sample), substituteSymbolAST(right, l.variable, sample)))
}

// merged joins two intervals with the same value when the point between them has it too. With
// ignorePoints, the value at the point does not count, as for an integral.
func (l *pwLine) merged(ignorePoints bool) []pwCell {
	same := func(a, b ast.Expr) bool {
		return a == nil && b == nil || a != nil && b != nil && ast.Format(a) == ast.Format(b)
	}
	out := []pwCell{l.cells[0]}
	for i := 1; i+1 < len(l.cells); i += 2 {
		point, next := l.cells[i], l.cells[i+1]
		last := &out[len(out)-1]
		if same(last.value, next.value) && (ignorePoints || !point.open && same(last.value, point.value)) {
			last.r.hi = next.r.hi
			continue
		}
		out = append(out, point, next)
	}
	return out
}

// ---- writing a line ----

// pwSegment is an interval with a value, with or without its ends. A point has lo = hi.
type pwSegment struct {
	lo, hi            *dfForm
	withLow, withHigh bool
	value             ast.Expr
}

// write is the function with these values, cases with the same value being joined. The segments are in
// order and do not overlap. A function that has a value everywhere ends in a value without a
// condition.
func (l *pwLine) write(segments []pwSegment) ast.Expr {
	v := l.v
	x := ast.NewVariable(l.variable)
	at := func(p *dfForm) ast.Expr { return v.constantAST(p) }
	touch := func(a, b pwSegment) bool {
		return a.hi != nil && b.lo != nil && v.sub(a.hi, b.lo).isZero()
	}
	var texts []string
	groups := map[string][]pwSegment{}
	covered := len(segments) > 0 && segments[0].lo == nil && segments[len(segments)-1].hi == nil
	for i, s := range segments {
		text := ast.Format(s.value)
		if groups[text] == nil {
			texts = append(texts, text)
		}
		group := groups[text]
		if n := len(group); n > 0 && i > 0 && ast.Format(segments[i-1].value) == text && touch(group[n-1], s) && (group[n-1].withHigh || s.withLow) {
			group[n-1].hi, group[n-1].withHigh = s.hi, s.withHigh
		} else {
			group = append(group, s)
		}
		groups[text] = group
		if i > 0 && !(touch(segments[i-1], s) && (segments[i-1].withHigh || s.withLow)) {
			covered = false
		}
	}
	condition := func(s pwSegment) ast.Expr {
		if s.lo != nil && s.hi != nil && v.sub(s.lo, s.hi).isZero() {
			return ast.NewCall(ast.EqualHead, x, at(s.lo))
		}
		below := func(closed bool) string {
			if closed {
				return ast.LessEqualHead
			}
			return ast.LessHead
		}
		switch {
		case s.lo == nil:
			return ast.NewCall(below(s.withHigh), x, at(s.hi))
		case s.hi == nil && s.withLow:
			return ast.NewCall(ast.GreaterEqualHead, x, at(s.lo))
		case s.hi == nil:
			return ast.NewCall(ast.GreaterHead, x, at(s.lo))
		}
		return ast.NewConnective(ast.AndHead, ast.NewCall(below(s.withLow), at(s.lo), x), ast.NewCall(below(s.withHigh), x, at(s.hi)))
	}
	var out []ast.Case
	for i, text := range texts {
		group := groups[text]
		one := ast.Case{Value: group[0].value}
		switch {
		case covered && i == len(texts)-1:
		case group[0].lo == nil && group[len(group)-1].hi == nil && l.onlyPointsBetween(group):
			var parts []ast.Expr
			for _, s := range group[1:] {
				parts = append(parts, ast.NewCall(ast.NotEqualHead, x, at(s.lo)))
			}
			if len(parts) > 0 {
				one.Condition = ast.NewConnective(ast.AndHead, parts...)
			}
		default:
			parts := make([]ast.Expr, len(group))
			for j, s := range group {
				parts[j] = condition(s)
			}
			one.Condition = ast.NewConnective(ast.OrHead, parts...)
		}
		out = append(out, one)
	}
	if len(out) == 0 {
		return pwUndefined
	}
	// The value that needs no condition comes last.
	if i := slices.IndexFunc(out, func(c ast.Case) bool { return c.Condition == nil }); i >= 0 && i != len(out)-1 {
		out = append(slices.Delete(slices.Clone(out), i, i+1), out[i])
	}
	if out[0].Condition == nil {
		return out[0].Value
	}
	return ast.NewPiecewise(out)
}

func (l *pwLine) onlyPointsBetween(group []pwSegment) bool {
	for i, s := range group[1:] {
		if s.lo == nil || group[i].hi == nil || !l.v.sub(s.lo, group[i].hi).isZero() {
			return false
		}
	}
	return true
}
