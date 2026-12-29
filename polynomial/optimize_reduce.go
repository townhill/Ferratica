package polynomial

import (
	"math/big"
	"slices"

	"ferratica/ast"
)

// Two steps that turn a problem in several variables into an easier one with the same answer.

// solveByElimination uses an equation c*x + p = 0, with a polynomial p in the other variables and a constant c that is not 0, to be
// rid of x. Every point of the set has x = -p/c, and p is defined everywhere, so nothing is lost or added.
// It is nil without an error when no condition has this form.
func (t *optimizeTask) solveByElimination() (*Optimum, error) {
	where, variable, value := t.eliminable()
	if where < 0 {
		return nil, nil
	}
	name := t.vars[variable]
	reduced := &optimizeTask{f: substituteSymbolAST(t.f, name, value), maximize: t.maximize,
		vars: slices.Delete(slices.Clone(t.vars), variable, variable+1)}
	for i, c := range t.where {
		if i != where {
			c.left, c.right = substituteSymbolAST(c.left, name, value), substituteSymbolAST(c.right, name, value)
			reduced.where = append(reduced.where, c)
		}
	}
	out, err := reduced.solve()
	if err != nil || !out.Feasible {
		return out, err
	}
	o := newPointSearch(t)
	why, ok := dfTry(func() {
		for i, p := range out.Points {
			x := o.valueAt(value, reduced.vars, pointExprs(p.Coordinates))
			if x == nil {
				o.v.fail("the equation gives no real value for " + name)
			}
			out.Points[i].Coordinates = slices.Insert(slices.Clone(p.Coordinates), variable, o.text(x))
			if p.Periodic != "" {
				out.Points[i].Periodic, out.AllPoints = "", false
			}
		}
		if out.Attained {
			return
		}
		along := value
		for i, name := range reduced.vars {
			along = substituteSymbolAST(along, name, out.path[i])
		}
		out.path = slices.Insert(slices.Clone(out.path), variable, along)
		out.Approached = slices.Insert(slices.Clone(out.Approached), variable, o.limitText(along))
	})
	if !ok {
		return nil, optimizeDecline("%s", why)
	}
	return out, nil
}

// eliminable finds the equation with the simplest polynomial p, the last variable first; where is -1 when there is none.
func (t *optimizeTask) eliminable() (where, variable int, value ast.Expr) {
	where = -1
	least := 0
	for i, c := range t.where {
		if !c.equation() {
			continue
		}
		v := newPwEnv()
		p, ok := readSetPolynomial(v, ast.NewSub(c.left, c.right), t.vars)
		if !ok {
			continue
		}
		for k := range t.vars {
			var slope *dfForm
			alone, degree := true, 0
			rest := setPolynomial{}
			for _, m := range p {
				switch {
				case m.powers[k] == 0:
					rest = append(rest, m)
					degree = max(degree, m.degree())
				case m.degree() == 1:
					slope = m.c
				default:
					alone = false
				}
			}
			if !alone || slope == nil || where >= 0 && degree > least {
				continue
			}
			var x ast.Expr
			if _, ok := dfTry(func() {
				if v.sign(slope) != 0 {
					x = v.sumAST(v.neg(v.div(rest.form(v, t.vars), slope)))
				}
			}); ok && x != nil {
				where, variable, value, least = i, k, x, degree
			}
		}
	}
	return where, variable, value
}

// form is the polynomial as one expression.
func (p setPolynomial) form(v *dfEnv, vars []string) *dfForm {
	out := dfZeroForm
	for _, m := range p {
		term := m.c
		for k, n := range m.powers {
			if n > 0 {
				term = v.mul(term, v.powInt(dfSymbolForm(vars[k]), int64(n)))
			}
		}
		out = v.add(out, term)
	}
	return out
}

// limitText is the limit of a coordinate along a path, as the variable of the path goes to infinity.
func (o *lineSearch) limitText(along ast.Expr) string {
	limit := o.v.limit(o.v.fromAST(along), dfVariableName, nil, 1)
	switch {
	case limit.value != nil:
		return o.text(limit.value)
	case limit.sign > 0:
		return "oo"
	case limit.sign < 0:
		return "-oo"
	}
	o.v.fail("where the value is approached could not be decided")
	return ""
}

// peel is a function h that grows, or falls, with u: f = h(u).
type peel struct {
	inner ast.Expr
	outer func(ast.Expr) ast.Expr
	falls bool
	// positive and nonnegative say what u has to be for h(u) to be real.
	positive, nonnegative bool
	name                  string
}

// solveByPeeling solves for u when f = h(u) with h strictly monotone: h takes the best value of u to the best value of f.
//
// Where h has a domain, as the square root has, the best value of u has to lie inside it, and for the smallest value this says
// that u is in the domain on the whole set. Otherwise this declines.
func (t *optimizeTask) solveByPeeling() (*Optimum, error) {
	p, ok := t.outermost()
	if !ok {
		return nil, nil
	}
	inner := &optimizeTask{f: p.inner, vars: t.vars, where: t.where, maximize: t.maximize != p.falls}
	out, err := inner.solve()
	if err != nil || !out.Feasible {
		return out, err
	}
	o := newPointSearch(t)
	why, done := dfTry(func() {
		if out.Value == "oo" || out.Value == "-oo" {
			sign := int64(1)
			if out.Value == "-oo" {
				sign = -1
			}
			if sign < 0 && (p.positive || p.nonnegative) {
				o.v.fail("the set holds points where the function has no real value")
			}
			along := p.outer(ast.NewMul(ast.NewNumberLiteral(big.NewRat(sign, 1)), ast.NewVariable(dfVariableName)))
			out.Value = o.limitText(along)
			return
		}
		value, err := parseStandaloneExpr(out.Value)
		if err != nil {
			o.v.fail(err.Error())
		}
		s := o.signOf(o.at(value, nil))
		if p.positive && s <= 0 || p.nonnegative && (s < 0 || s == 0 && inner.maximize && !out.Attained) {
			o.v.fail("the set holds points where the function has no real value, or none where it has one")
		}
		u := o.at(p.outer(value), nil)
		if u == nil {
			o.v.fail("the function has no real value at the best point of " + ast.Format(p.inner))
		}
		out.Value = o.text(u)
	})
	if !done {
		return nil, optimizeDecline("%s", why)
	}
	return out, nil
}

// outermost reads f as h(u).
func (t *optimizeTask) outermost() (peel, bool) {
	free := func(e ast.Expr) bool {
		return !slices.ContainsFunc(t.vars, func(name string) bool { return containsVariable(e, name) })
	}
	sign := func(e ast.Expr) int {
		s := 0
		dfTry(func() { v := newPwEnv(); s = v.sign(v.fromAST(e)) })
		return s
	}
	switch n := t.f.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return peel{inner: n.Expr, falls: true, outer: func(u ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: u} }}, true
		}
	case *ast.BinaryExpr:
		left := func(u ast.Expr) ast.Expr { return &ast.BinaryExpr{Op: n.Op, Left: u, Right: n.Right} }
		right := func(u ast.Expr) ast.Expr { return &ast.BinaryExpr{Op: n.Op, Left: n.Left, Right: u} }
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			if free(n.Right) {
				return peel{inner: n.Left, outer: left}, true
			}
			if free(n.Left) {
				return peel{inner: n.Right, outer: right, falls: n.Op == ast.BinarySub}, true
			}
		case ast.BinaryMul, ast.BinaryDiv:
			if free(n.Right) {
				if s := sign(n.Right); s != 0 {
					return peel{inner: n.Left, outer: left, falls: s < 0}, true
				}
			}
			if free(n.Left) && n.Op == ast.BinaryMul {
				if s := sign(n.Left); s != 0 {
					return peel{inner: n.Right, outer: right, falls: s < 0}, true
				}
			}
		case ast.BinaryPow:
			if q, ok := rationalConstant(n.Right); ok && !q.IsInt() && q.Sign() > 0 {
				return peel{inner: n.Left, outer: left, nonnegative: true}, true
			}
			if s := 0; free(n.Left) {
				dfTry(func() { v := newPwEnv(); s = v.sign(v.sub(v.fromAST(n.Left), dfOneForm)) })
				if s > 0 {
					return peel{inner: n.Right, outer: right}, true
				}
			}
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			break
		}
		p := peel{inner: n.Args[0], outer: func(u ast.Expr) ast.Expr { return &ast.CallExpr{Callee: n.Callee, Args: []ast.Expr{u}} }}
		switch name, _ := dfCallName(n.Callee.Name, 1); name {
		case "exp", "arctan", "sinh", "tanh", "arcsinh":
			return p, true
		case "log":
			p.positive = true
			return p, true
		case "sqrt", "cbrt":
			p.nonnegative = true
			return p, true
		}
	}
	return peel{}, false
}

// pointExprs reads coordinates, which are exact constants that this package has written.
func pointExprs(coordinates []string) []ast.Expr {
	out := make([]ast.Expr, len(coordinates))
	for i, c := range coordinates {
		e, err := parseStandaloneExpr(c)
		if err != nil {
			panic(dfAbort{"a coordinate cannot be read: " + c})
		}
		out[i] = e
	}
	return out
}
