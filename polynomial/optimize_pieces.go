package polynomial

import (
	"math/big"
	"slices"

	"ferratica/ast"
)

// The pieces of the line on which a function is one analytic expression, for the largest and the smallest value of a
// function of one variable (optimize_line.go explains the method).

// lineNeed is what a guard must be for the function to have a real value.
type lineNeed int

const (
	needNonnegative lineNeed = iota // and the function is continuous at 0 from inside
	needPositive
	needNonzero
)

type lineGuard struct {
	g    *dfForm
	need lineNeed
}

// linePiece is an open interval with what is known on it and the function there. expr is nil where it has no
// real value.
type linePiece struct {
	r     dfRange
	facts []dfFact
	expr  ast.Expr
}

type lineTruth struct {
	linePiece
	truth pwTruth
}

// ---- facts ----

// on runs f with the facts of a piece. A calculation that had to assume something about a parameter aborts.
func (o *lineSearch) on(p linePiece, f func()) {
	v := o.v
	before := v.facts
	defer func() { v.facts = before }()
	v.facts = &dfFacts{list: slices.Clone(p.facts), variable: before.variable}
	v.work = 0
	f()
	if len(v.facts.assumed) > 0 || v.facts.asked > 0 {
		about := "a parameter"
		if len(v.facts.assumed) > 0 {
			about = v.displayVariable(v.facts.assumed[0].u)
		}
		v.fail("the answer depends on the sign of " + about + "; say what is known with --assume")
	}
}

// within is the piece cut down to the range.
func (o *lineSearch) within(p linePiece, r dfRange) linePiece {
	v := o.v
	out := linePiece{r: r, expr: p.expr}
	o.on(p, func() {
		x := dfSymbolForm(dfVariableName)
		if r.lo != nil {
			v.know(v.sub(x, r.lo), dfPos)
		}
		if r.hi != nil {
			v.know(v.sub(r.hi, x), dfPos)
		}
		out.facts = slices.Clone(v.facts.list)
	})
	return out
}

func (o *lineSearch) mark(p *dfForm) {
	if p != nil && !o.markSeen[p.key()] {
		o.markSeen[p.key()] = true
		o.marks = append(o.marks, p)
	}
}

// form reads a resolved expression on a piece.
func (o *lineSearch) form(e ast.Expr, p linePiece) *dfForm {
	var u *dfForm
	o.on(p, func() { u = o.v.refresh(o.v.fromAST(e)) })
	return u
}

// ---- cutting ----

// zeros are all zeros of g inside the piece, in order. It aborts when they are not all found.
func (o *lineSearch) zeros(g *dfForm, p linePiece) []*dfForm {
	v := o.v
	if v.hasParameters(g) || !dfConstantRange(p.r) {
		return o.parametricZeros(g, p)
	}
	v.work = 0
	var out []*dfForm
	why, ok := dfTry(func() { out = v.zerosOn(g, p.r) })
	if ok {
		return out
	}
	// A common exponential hides a zero: exp(-x) - x*exp(-x) = exp(-x)*(1 - x).
	seen := map[string]bool{}
	for _, t := range g.terms {
		for _, f := range t.f {
			if f.a.kind != dfExp || !f.a.hasSymbol(dfVariableName) || seen[f.a.key] || len(seen) > 3 {
				continue
			}
			seen[f.a.key] = true
			if _, ok := dfTry(func() {
				v.work = 0
				inverse := dfAtomForm(f.a, new(big.Rat).Neg(f.e))
				rest := &dfForm{}
				for _, t := range g.terms {
					rest = v.add(rest, v.mul(&dfForm{terms: []dfTerm{t}}, inverse))
				}
				out = v.zerosOn(rest, p.r)
			}); ok {
				return out
			}
		}
	}
	v.fail(o.zerosUnknown(g, why))
	return nil
}

// zerosUnknown says why the zeros of g are not all known, without the words of the definite integral.
func (o *lineSearch) zerosUnknown(g *dfForm, why string) string {
	const infinitely = "the interval holds infinitely many zeros of a trigonometric function"
	if why == infinitely || why == "the interval holds too many singular points" {
		return why
	}
	return "the zeros of " + o.v.displayVariable(g) + " could not all be found in closed form"
}

// parametricZeros solves a polynomial of degree 1 or 2 in the variable, or in a power of it, whose coefficients hold
// parameters. The signs that decide come from the assumptions.
func (o *lineSearch) parametricZeros(g *dfForm, p linePiece) []*dfForm {
	v := o.v
	var out []*dfForm
	o.on(p, func() {
		settled := func(c *dfForm) {
			if c.isZero() || v.signSet(c)&dfNil != 0 {
				v.fail("whether " + v.displayVariable(c) + " is 0 is not known; say what is known with --assume")
			}
		}
		m, s := v.splitContent(g, func(dfFactor) bool { return true })
		factors := m.f
		var sums []*dfForm
		if len(s.terms) == 1 {
			factors = append(slices.Clone(factors), s.terms[0].f...)
		} else {
			sums = append(sums, s)
		}
		for _, f := range factors {
			w := dfAtomForm(f.a, dfOneRat)
			switch {
			case !f.a.hasSymbol(dfVariableName):
				if f.a.kind != dfExp && f.a.kind != dfPrime {
					settled(w)
				}
			case f.e.Sign() < 0 || f.a.kind == dfExp:
			case f.a.kind == dfSymbol:
				out = append(out, dfZeroForm)
			case f.a.kind == dfBase:
				sums = append(sums, f.a.args[0])
			default:
				v.fail("the zeros of " + v.displayVariable(w) + " depend on a parameter")
			}
		}
		for _, s := range sums {
			coefficients, ok := v.polynomialIn(s, dfVariableName)
			if !ok {
				v.fail("the zeros of " + v.displayVariable(s) + " depend on a parameter")
			}
			for len(coefficients) > 1 && coefficients[len(coefficients)-1].isZero() {
				coefficients = coefficients[:len(coefficients)-1]
			}
			if len(coefficients) < 2 {
				settled(coefficients[0])
				continue
			}
			settled(coefficients[len(coefficients)-1])
			out = append(out, v.polynomialZeros(coefficients, p.r)...)
		}
		var inside []*dfForm
		for _, z := range out {
			if v.contains(p.r, z) {
				inside = append(inside, z)
			}
		}
		out = v.orderPoints(inside)
	})
	return out
}

// signOf is the sign of a form without the variable. It aborts when the sign is not known.
func (o *lineSearch) signOf(g *dfForm) int {
	v := o.v
	if g.isZero() {
		return 0
	}
	if v.isReal(g) {
		switch v.signSet(g) {
		case dfPos:
			return 1
		case dfNeg:
			return -1
		case dfNil:
			return 0
		}
	}
	if g.isConstant() {
		if zero, err := solveDecideZero(ast.Format(v.sumAST(g))); err == nil && zero {
			return 0
		}
		v.fail("the sign of " + v.format(g) + " could not be decided")
	}
	v.fail("the sign of " + v.displayVariable(g) + " is not known; say what is known with --assume")
	return 0
}

type signedPiece struct {
	linePiece
	sign int
}

// cut splits the piece at the zeros of g, which is real on it, and gives the sign of g on each part.
func (o *lineSearch) cut(p linePiece, g *dfForm) []signedPiece {
	v := o.v
	known, sign := false, 0
	o.on(p, func() {
		g = v.refresh(g)
		switch {
		case g.isZero():
			known = true
		case !g.hasSymbol(dfVariableName):
			known, sign = true, o.signOf(g)
		case v.isReal(g):
			switch v.signSet(g) {
			case dfPos:
				known, sign = true, 1
			case dfNeg:
				known, sign = true, -1
			}
		}
	})
	if known {
		return []signedPiece{{p, sign}}
	}
	zs := o.zeros(g, p)
	if len(o.marks)+len(zs) > lineMaxPieces {
		v.fail("the line is cut into too many pieces")
	}
	var out []signedPiece
	lo := p.r.lo
	for i := 0; i <= len(zs); i++ {
		hi := p.r.hi
		if i < len(zs) {
			hi = zs[i]
			o.mark(hi)
		}
		part := p
		if len(zs) > 0 {
			part = o.within(p, dfRange{lo, hi})
		}
		s := o.signOn(part, g)
		o.on(part, func() {
			v.know(g, 1<<(s+1))
			part.facts = slices.Clone(v.facts.list)
		})
		out = append(out, signedPiece{part, s})
		lo = hi
	}
	return out
}

// lineSamples are the places inside a piece where a sign is read off.
var lineSamples = []*big.Rat{big.NewRat(1, 2), big.NewRat(1, 3), big.NewRat(4, 5), big.NewRat(1, 9)}

// signOn is the sign of g on a piece without a zero of it.
func (o *lineSearch) signOn(p linePiece, g *dfForm) int {
	v := o.v
	sign := 0
	o.on(p, func() { sign = v.sign(v.refresh(g)) })
	if sign != 0 {
		return sign
	}
	if g.onlyVariable() && dfConstantRange(p.r) {
		for _, share := range lineSamples {
			x, ok := v.interiorPoint(p.r, share)
			if !ok {
				continue
			}
			if s := v.signAt(g, x); s != 0 {
				return s
			}
			switch v.constantSign(v.substitute(g, dfVariableName, dfRatForm(x))) {
			case dfPos:
				return 1
			case dfNeg:
				return -1
			}
		}
	}
	v.fail("the sign of " + v.displayVariable(g) + " on a part of the line could not be decided")
	return 0
}

// ---- the domains of the functions ----

// lineGuards are the guards of a function on the real line. known is false for a function whose real domain, or
// whose continuity on it, is not on this list.
func (o *lineSearch) lineGuards(name string, args []*dfForm) (guards []lineGuard, known bool) {
	v := o.v
	canonical, ok := dfCallName(name, len(args))
	if !ok || len(args) != 1 {
		return nil, false
	}
	u, one := args[0], dfOneForm
	switch canonical {
	case "exp", "sin", "cos", "sinh", "cosh", "tanh", "sech", "arctan", "arcsinh", "erf", "erfc", "erfi",
		"FresnelS", "FresnelC", "Si", "Shi":
		return nil, true
	case "sqrt", "cbrt":
		return []lineGuard{{u, needNonnegative}}, true
	case "log", "Ei", "Ci", "Chi", "Gamma", "Digamma":
		return []lineGuard{{u, needPositive}}, true
	case "li":
		return []lineGuard{{v.sub(u, one), needPositive}}, true
	case "tan", "sec":
		return []lineGuard{{v.trig("cos", u), needNonzero}}, true
	case "cot", "csc":
		return []lineGuard{{v.trig("sin", u), needNonzero}}, true
	case "coth", "csch", "arccot":
		return []lineGuard{{u, needNonzero}}, true
	case "arcsin", "arccos":
		return []lineGuard{{v.sub(one, u), needNonnegative}, {v.add(one, u), needNonnegative}}, true
	case "arctanh":
		return []lineGuard{{v.sub(one, u), needPositive}, {v.add(one, u), needPositive}}, true
	case "arccosh":
		return []lineGuard{{v.sub(u, one), needNonnegative}}, true
	case "arccoth":
		return []lineGuard{{v.sub(v.powInt(u, 2), one), needPositive}}, true
	case "arcsec", "arccsc":
		return []lineGuard{{v.sub(v.powInt(u, 2), one), needNonnegative}}, true
	case "dilog":
		return []lineGuard{{v.sub(one, u), needNonnegative}}, true
	}
	return nil, false
}

// powerGuards are those of base^exponent.
func (o *lineSearch) powerGuards(base, exponent *dfForm) []lineGuard {
	if q, ok := exponent.rat(); ok {
		switch {
		case q.IsInt() && q.Sign() >= 0:
			return nil
		case q.IsInt():
			return []lineGuard{{base, needNonzero}}
		case q.Sign() > 0:
			return []lineGuard{{base, needNonnegative}}
		}
	}
	return []lineGuard{{base, needPositive}}
}

func (o *lineSearch) unknownFunction(name string) {
	o.v.fail("where " + name + " is real and continuous is not on the list of the exact method")
}

func lowerName(name string) string {
	b := []byte(name)
	for i, c := range b {
		if c >= 'A' && c <= 'Z' {
			b[i] = c + 'a' - 'A'
		}
	}
	return string(b)
}

// violates reports that a guard with this sign leaves no real value.
func (n lineNeed) violates(sign int) bool {
	switch n {
	case needNonnegative:
		return sign < 0
	case needPositive:
		return sign <= 0
	}
	return sign == 0
}

// ---- resolving on pieces ----

func undefinedOn(p linePiece) linePiece { p.expr = nil; return p }

// resolve cuts the piece until e is one expression without steps and cases on every part.
func (o *lineSearch) resolve(e ast.Expr, p linePiece) []linePiece {
	v := o.v
	if !containsVariable(e, dfVariableName) {
		var value *dfForm
		o.on(p, func() { value = o.at(e, nil) })
		p.expr = nil
		if value != nil {
			p.expr = v.sumAST(value)
		}
		return []linePiece{p}
	}
	switch n := e.(type) {
	case *ast.Symbol:
		p.expr = e
		return []linePiece{p}
	case *ast.UnaryExpr:
		return o.resolveAll([]ast.Expr{n.Expr}, nil, p, func(p linePiece, kids []ast.Expr) []linePiece {
			p.expr = &ast.UnaryExpr{Op: n.Op, Expr: kids[0]}
			return []linePiece{p}
		})
	case *ast.BinaryExpr:
		return o.resolveAll([]ast.Expr{n.Left, n.Right}, nil, p, func(p linePiece, kids []ast.Expr) []linePiece {
			whole := &ast.BinaryExpr{Op: n.Op, Left: kids[0], Right: kids[1]}
			switch n.Op {
			case ast.BinaryDiv:
				return o.guarded(whole, []lineGuard{{o.form(kids[1], p), needNonzero}}, p)
			case ast.BinaryPow:
				return o.guarded(whole, o.powerGuards(o.form(kids[0], p), o.form(kids[1], p)), p)
			}
			p.expr = whole
			return []linePiece{p}
		})
	case *ast.CallExpr:
		if ast.IsPiecewiseCall(n) {
			return o.resolveCases(ast.PiecewiseCases(n), p)
		}
		if n.Callee == nil || ast.IsListCall(n) {
			break
		}
		return o.resolveAll(n.Args, nil, p, func(p linePiece, kids []ast.Expr) []linePiece {
			whole := &ast.CallExpr{Callee: n.Callee, Args: kids}
			if name := stepFunctionName(whole); name != "" {
				return o.resolveStep(name, whole, p)
			}
			forms := make([]*dfForm, len(kids))
			for i, k := range kids {
				forms[i] = o.form(k, p)
			}
			guards, known := o.lineGuards(n.Callee.Name, forms)
			if !known {
				o.unknownFunction(n.Callee.Name)
			}
			return o.guarded(whole, guards, p)
		})
	}
	v.fail("the function holds a construct that the exact method does not read")
	return nil
}

// resolveAll resolves the expressions one after the other and gives their values to then.
func (o *lineSearch) resolveAll(rest, done []ast.Expr, p linePiece, then func(linePiece, []ast.Expr) []linePiece) []linePiece {
	if len(rest) == 0 {
		return then(p, done)
	}
	var out []linePiece
	for _, q := range o.resolve(rest[0], p) {
		if q.expr == nil {
			out = append(out, q)
			continue
		}
		out = append(out, o.resolveAll(rest[1:], append(slices.Clone(done), q.expr), q, then)...)
	}
	return out
}

// guarded is the expression where its guards allow it, and undefined elsewhere.
func (o *lineSearch) guarded(whole ast.Expr, guards []lineGuard, p linePiece) []linePiece {
	p.expr = whole
	parts := []linePiece{p}
	for _, guard := range guards {
		var next []linePiece
		for _, q := range parts {
			if q.expr == nil {
				next = append(next, q)
				continue
			}
			for _, s := range o.cut(q, guard.g) {
				if guard.need.violates(s.sign) {
					o.markEnds(s.linePiece)
					s.expr = nil
				}
				next = append(next, s.linePiece)
			}
		}
		parts = next
	}
	return parts
}

func (o *lineSearch) markEnds(p linePiece) { o.mark(p.r.lo); o.mark(p.r.hi) }

// resolveStep replaces a function with steps by its branch on every part.
func (o *lineSearch) resolveStep(name string, whole *ast.CallExpr, p linePiece) []linePiece {
	v := o.v
	number := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	u := whole.Args[0]
	var out []linePiece
	switch name {
	case "abs", "sign", "heaviside":
		for _, s := range o.cut(p, o.form(u, p)) {
			switch {
			case name == "heaviside" && s.sign == 0:
				s.expr = nil
			case name == "heaviside":
				s.expr = number(int64((s.sign + 1) / 2))
			case name == "sign":
				s.expr = number(int64(s.sign))
			case s.sign < 0:
				s.expr = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: u}
			default:
				s.expr = u
			}
			out = append(out, s.linePiece)
		}
		return out
	case "max", "min":
		p.expr = whole.Args[0]
		parts := []linePiece{p}
		for _, other := range whole.Args[1:] {
			var next []linePiece
			for _, q := range parts {
				best := q.expr
				for _, s := range o.cut(q, v.sub(o.form(other, q), o.form(best, q))) {
					s.expr = best
					if s.sign > 0 && name == "max" || s.sign < 0 && name == "min" {
						s.expr = other
					}
					next = append(next, s.linePiece)
				}
			}
			parts = next
		}
		return parts
	}
	// The functions with infinitely many steps are cut where the argument, or its quotient by the modulus, is an
	// integer (round: a half more than an integer), and read off inside.
	w := o.form(u, p)
	if name == "mod" {
		m := o.form(whole.Args[1], p)
		if m.hasSymbol(dfVariableName) {
			v.fail("a modulus that depends on the variable is not analysed")
		}
		if o.signOf(m) == 0 {
			return []linePiece{undefinedOn(p)}
		}
		w = v.div(w, m)
	}
	turn := v.mul2(dfPiForm, w)
	guard := v.trig("sin", turn)
	if name == "round" {
		guard = v.trig("cos", turn)
	}
	if v.hasParameters(w) {
		v.fail(whole.Callee.Name + " of a parameter is not analysed")
	}
	parts := []signedPiece{{p, 0}}
	if w.hasSymbol(dfVariableName) {
		parts = o.cut(p, guard)
	}
	for _, s := range parts {
		value, ok := o.stepInside(name, whole, s.linePiece)
		if !ok {
			v.fail("the value of " + whole.Callee.Name + " on a part of the line could not be decided")
		}
		s.expr = value
		out = append(out, s.linePiece)
	}
	return out
}

// stepInside is a function with infinitely many steps on a piece without a step.
func (o *lineSearch) stepInside(name string, whole *ast.CallExpr, p linePiece) (ast.Expr, bool) {
	for _, share := range lineSamples {
		x, ok := o.v.interiorPoint(p.r, share)
		if !ok {
			continue
		}
		at := func(e ast.Expr) ast.Expr {
			return substituteSymbolAST(e, dfVariableName, ast.NewNumberLiteral(x))
		}
		u := whole.Args[0]
		read, scale := name, ast.Expr(nil)
		argument := at(u)
		switch name {
		case "frac":
			read = "trunc"
		case "mod":
			read, scale = "floor", whole.Args[1]
			argument = ast.NewDiv(argument, scale)
		}
		value, ok := o.v.stepValue(ast.NewCall(read, argument))
		if !ok {
			continue
		}
		switch name {
		case "frac":
			return ast.NewSub(u, value), true
		case "mod":
			return ast.NewSub(u, ast.NewMul(scale, value)), true
		}
		return value, true
	}
	return nil, false
}

func (o *lineSearch) resolveCases(cases []ast.Case, p linePiece) []linePiece {
	var out []linePiece
	left := []linePiece{p}
	for _, c := range cases {
		if c.Condition == nil {
			for _, q := range left {
				out = append(out, o.resolve(c.Value, q)...)
			}
			return out
		}
		var next []linePiece
		for _, q := range left {
			for _, t := range o.truths(c.Condition, q) {
				switch t.truth {
				case pwTrue:
					out = append(out, o.resolve(c.Value, t.linePiece)...)
				case pwFalse:
					next = append(next, t.linePiece)
				default:
					out = append(out, undefinedOn(t.linePiece))
				}
			}
		}
		left = next
	}
	for _, q := range left {
		out = append(out, undefinedOn(q))
	}
	return out
}

// truths cuts the piece until the condition is true, false or without a truth value on every part.
func (o *lineSearch) truths(condition ast.Expr, p linePiece) []lineTruth {
	if sign, left, right, ok := ast.ComparisonParts(condition); ok {
		var out []lineTruth
		for _, l := range o.resolve(left, p) {
			if l.expr == nil {
				out = append(out, lineTruth{l, pwNone})
				continue
			}
			for _, r := range o.resolve(right, l) {
				if r.expr == nil {
					out = append(out, lineTruth{r, pwNone})
					continue
				}
				gap := o.v.sub(o.form(l.expr, r), o.form(r.expr, r))
				for _, s := range o.cut(r, gap) {
					out = append(out, lineTruth{s.linePiece, compareSign(sign, s.sign)})
				}
			}
		}
		return out
	}
	head, parts, ok := ast.ConnectiveParts(condition)
	if !ok {
		o.v.fail("a condition could not be read")
	}
	settles := pwFalse
	if head == ast.OrHead {
		settles = pwTrue
	}
	open := []lineTruth{{p, pwTrue}}
	if settles == pwTrue {
		open[0].truth = pwFalse
	}
	for _, part := range parts {
		var next []lineTruth
		for _, q := range open {
			if q.truth == settles {
				next = append(next, q)
				continue
			}
			for _, t := range o.truths(part, q.linePiece) {
				if t.truth != settles && q.truth == pwNone {
					t.truth = pwNone
				}
				next = append(next, t)
			}
		}
		open = next
	}
	return open
}

// ---- values at a point ----

// at is the value of e where the variable is the constant x, and nil where e has no real value.
func (o *lineSearch) at(e ast.Expr, x *dfForm) *dfForm {
	v := o.v
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == dfVariableName {
			return x
		}
	case *ast.ComplexLiteral:
		v.fail("a number that is not real has no place in an order")
	case *ast.UnaryExpr:
		u := o.at(n.Expr, x)
		if u == nil || n.Op == ast.UnaryPlus {
			return u
		}
		return v.neg(u)
	case *ast.BinaryExpr:
		l, r := o.at(n.Left, x), o.at(n.Right, x)
		if l == nil || r == nil {
			return nil
		}
		switch n.Op {
		case ast.BinaryAdd:
			return v.add(l, r)
		case ast.BinarySub:
			return v.sub(l, r)
		case ast.BinaryMul:
			return v.mul(l, r)
		case ast.BinaryDiv:
			if o.signIsZero(r) {
				return nil
			}
			return v.div(l, r)
		case ast.BinaryPow:
			for _, guard := range o.powerGuards(l, r) {
				if o.violated(guard) {
					return nil
				}
			}
			return v.power(l, r)
		}
	case *ast.CallExpr:
		if ast.IsPiecewiseCall(n) {
			for _, c := range ast.PiecewiseCases(n) {
				truth := pwTrue
				if c.Condition != nil {
					truth = o.holdsAt(c.Condition, x)
				}
				switch truth {
				case pwTrue:
					return o.at(c.Value, x)
				case pwNone:
					return nil
				}
			}
			return nil
		}
		if n.Callee == nil || ast.IsListCall(n) {
			break
		}
		args := make([]*dfForm, len(n.Args))
		for i, a := range n.Args {
			if args[i] = o.at(a, x); args[i] == nil {
				return nil
			}
		}
		if name := stepFunctionName(n); name != "" {
			return o.stepAt(name, args)
		}
		guards, known := o.lineGuards(n.Callee.Name, args)
		if !known {
			if !containsVariable(e, dfVariableName) {
				break // a constant that dfEnv reads
			}
			o.unknownFunction(n.Callee.Name)
		}
		for _, guard := range guards {
			if o.violated(guard) {
				return nil
			}
		}
		inverse, _ := dfCallName(n.Callee.Name, len(args))
		if value, ok := v.trigOfInverse(inverse, args[0]); ok {
			return value
		}
		return v.call(n.Callee.Name, args)
	}
	return v.fromAST(e)
}

// signIsZero reports that a constant is 0. For a form with parameters that may be 0 it aborts.
func (o *lineSearch) signIsZero(g *dfForm) bool {
	if g.isZero() {
		return true
	}
	if o.v.signSet(g)&dfNil == 0 {
		return false
	}
	return o.signOf(g) == 0
}

func (o *lineSearch) violated(guard lineGuard) bool {
	if guard.need == needNonzero {
		return o.signIsZero(guard.g)
	}
	if guard.need == needNonnegative && !guard.g.isZero() && o.v.isReal(guard.g) && o.v.signSet(guard.g)&dfNeg == 0 {
		return false
	}
	return guard.need.violates(o.signOf(guard.g))
}

func (o *lineSearch) stepAt(name string, args []*dfForm) *dfForm {
	v := o.v
	u := args[0]
	switch name {
	case "abs":
		return v.absOfSign(u, o.signOf(u))
	case "sign":
		return dfIntForm(int64(o.signOf(u)))
	case "heaviside":
		if s := o.signOf(u); s != 0 {
			return dfIntForm(int64((s + 1) / 2))
		}
		return nil
	case "max", "min":
		best := u
		for _, w := range args[1:] {
			if s := o.signOf(v.sub(w, best)); s > 0 && name == "max" || s < 0 && name == "min" {
				best = w
			}
		}
		return best
	}
	kids := make([]ast.Expr, len(args))
	for i, a := range args {
		kids[i] = v.constantAST(a)
	}
	value, ok := v.stepValue(ast.NewCall(name, kids...))
	if !ok {
		v.fail("the value of " + name + " at a point could not be decided")
	}
	return v.fromAST(value)
}

func (o *lineSearch) holdsAt(condition ast.Expr, x *dfForm) pwTruth {
	if sign, left, right, ok := ast.ComparisonParts(condition); ok {
		l, r := o.at(left, x), o.at(right, x)
		if l == nil || r == nil {
			return pwNone
		}
		return compareSign(sign, o.signOf(o.v.sub(l, r)))
	}
	head, parts, ok := ast.ConnectiveParts(condition)
	if !ok {
		o.v.fail("a condition could not be read")
	}
	settles, truth := pwFalse, pwTrue
	if head == ast.OrHead {
		settles, truth = pwTrue, pwFalse
	}
	for _, part := range parts {
		switch t := o.holdsAt(part, x); {
		case t == settles:
			return settles
		case t == pwNone:
			truth = pwNone
		}
	}
	return truth
}

// trigOfInverse is sin, cos or tan of a multiple of an inverse function and of pi, in radicals: sin(2*arccos(w)) is
// 2*w*sqrt(1 - w^2).
func (v *dfEnv) trigOfInverse(name string, u *dfForm) (*dfForm, bool) {
	if name != "sin" && name != "cos" && name != "tan" {
		return nil, false
	}
	const largest = 6
	var angle *dfAtom
	times := 0
	rest := &dfForm{}
	for _, t := range u.terms {
		if angle == nil && len(t.f) == 1 && t.f[0].e.Cmp(dfOneRat) == 0 && t.f[0].a.kind == dfCall && t.c.IsInt() {
			switch t.f[0].a.name {
			case "arcsin", "arccos", "arctan":
				if n := t.c.Num(); n.IsInt64() && n.Int64() <= largest && n.Int64() >= -largest {
					angle, times = t.f[0].a, int(n.Int64())
					continue
				}
			}
		}
		if len(t.f) != 1 || t.f[0].a.key != dfPiAtom.key || t.f[0].e.Cmp(dfOneRat) != 0 {
			return nil, false
		}
		rest.terms = append(rest.terms, t)
	}
	if angle == nil {
		return nil, false
	}
	w := angle.args[0]
	other := func(sign int64) *dfForm {
		return v.pow(v.add(dfOneForm, v.scale(v.powInt(w, 2), big.NewRat(sign, 1))), dfHalfRat)
	}
	var s, c *dfForm
	switch angle.name {
	case "arcsin":
		s, c = w, other(-1)
	case "arccos":
		s, c = other(-1), w
	default:
		c = v.inv(other(1))
		s = v.mul(w, c)
	}
	if times < 0 {
		s, times = v.neg(s), -times
	}
	sn, cn := dfZeroForm, dfOneForm
	for range times {
		sn, cn = v.add(v.mul(sn, c), v.mul(cn, s)), v.sub(v.mul(cn, c), v.mul(sn, s))
	}
	sr, cr := v.trig("sin", rest), v.trig("cos", rest)
	sine, cosine := v.add(v.mul(sr, cn), v.mul(cr, sn)), v.sub(v.mul(cr, cn), v.mul(sr, sn))
	switch name {
	case "sin":
		return sine, true
	case "cos":
		return cosine, true
	}
	return v.div(sine, cosine), true
}
