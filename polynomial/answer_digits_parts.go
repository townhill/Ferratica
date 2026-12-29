package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// The parts of a complex number in the digits evaluator (answer_digits.go): re, im, arg, and conj, also written conjugate.
// arg z is in (-pi, pi], and arg 0 has no value, as in the command `call`.
//
// Only values: diff, integrate and simplify read these names as they did before. Simplify in particular takes a symbol for a
// real number, so that an expression with one of the four is not given to the exact side as it is. withoutParts writes
// it without them: re u = (u + conj u)/2, im u = (u - conj u)/(2i), and conj carried down to the numbers.

var partNames = map[string]string{"re": "re", "im": "im", "arg": "arg", "conj": "conj", "conjugate": "conj"}

// partOf is re, im, arg or conj for a call of it, "" for anything else.
func partOf(e ast.Expr) string {
	c, ok := e.(*ast.CallExpr)
	if !ok || c.Callee == nil || len(c.Args) != 1 {
		return ""
	}
	return partNames[strings.ToLower(strings.TrimSpace(c.Callee.Name))]
}

func partFunction(n *digitsNode) string {
	if n.op != digitsCall || len(n.kids) != 1 {
		return ""
	}
	return partNames[strings.ToLower(strings.TrimSpace(n.name))]
}

// realCall reports a function whose values are all real.
func (n *digitsNode) realCall() bool {
	if n.op != digitsCall || len(n.kids) != 1 {
		return false
	}
	switch strings.ToLower(strings.TrimSpace(n.name)) {
	case "abs", "modulus", "floor", "ceil", "ceiling":
		return true
	}
	return false
}

func holdsParts(e ast.Expr) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool { return partOf(c) != "" })
}

// part is the value of re, im, arg or conj.
func (d *digitsRun) part(n *digitsNode) digitsNumber {
	u := d.value(n.kids[0])
	if n.partCall == "arg" {
		return d.argument(n.kids[0], u)
	}
	of := func(z gaussianRat) gaussianRat {
		switch n.partCall {
		case "re":
			return gaussianRat{z.re, new(big.Rat)}
		case "im":
			return gaussianRat{z.im, new(big.Rat)}
		}
		return gaussianRat{z.re, new(big.Rat).Neg(z.im)}
	}
	if u.lin != nil {
		return d.exact(digitsLinear{of(u.lin.one), of(u.lin.pi)}) // pi is real
	}
	switch n.partCall {
	case "re":
		return inexact(ball.FromReal(u.b.Re))
	case "im":
		return inexact(ball.FromReal(u.b.Im))
	}
	return inexact(ball.Complex{Re: u.b.Re, Im: ball.FromReal(u.b.Im).Neg().Re})
}

// argument is the argument of a value: the imaginary part of its logarithm.
func (d *digitsRun) argument(kid *digitsNode, u digitsNumber) digitsNumber {
	if u.b.IsZero() || u.b.HasZero() && d.isZero(kid.e) {
		fail(ball.Undefined, "arg(0) has no value")
	}
	if u.b.IsReal() || u.b.Im.HasZero() && d.isReal(kid.e) {
		if d.signOf(kid.e, inexact(ball.FromReal(u.b.Re))) > 0 {
			return d.integer(0)
		}
		return d.exact(digitsLinear{gaussianInt(0, 0), gaussianInt(1, 0)})
	}
	return inexact(ball.FromReal(d.c.Log(u.b).Im))
}

// ---- the exact side ----

func timesUnit(e ast.Expr) ast.Expr {
	return ast.NewMul(ast.NewComplex(new(big.Float), big.NewFloat(1)), e)
}

// partIsZero decides whether an expression with re, im, arg or conj is 0. ok is false for one without them.
func (d *digitsRun) partIsZero(e ast.Expr) (zero, ok bool) {
	switch partOf(e) {
	case "re":
		return d.isReal(timesUnit(e.(*ast.CallExpr).Args[0])), true
	case "im":
		return d.isReal(e.(*ast.CallExpr).Args[0]), true
	case "conj":
		return d.isZero(e.(*ast.CallExpr).Args[0]), true
	}
	if !holdsParts(e) {
		return false, false
	}
	plain := d.withoutParts(e)
	return plain != nil && d.isZero(plain), true
}

func (d *digitsRun) withPartsIsReal(e ast.Expr) bool {
	switch partOf(e) {
	case "re", "im", "arg":
		return true
	case "conj":
		return d.isReal(e.(*ast.CallExpr).Args[0])
	}
	plain := d.withoutParts(e)
	return plain != nil && d.isReal(plain)
}

// withoutParts is e, an expression without symbols, written without re, im, arg and conj, or nil where that is not known to be
// possible.
func (d *digitsRun) withoutParts(e ast.Expr) ast.Expr {
	if !holdsParts(e) {
		return e
	}
	failed := false
	out := mapExprAST(e, func(n ast.Expr) ast.Expr {
		name := partOf(n)
		if name == "" || failed {
			return n
		}
		u := n.(*ast.CallExpr).Args[0]
		var plain ast.Expr
		if name == "arg" {
			plain = d.plainArgument(u)
		} else if conj := d.conjugated(u); conj != nil {
			switch name {
			case "re":
				plain = ast.NewDiv(ast.NewAdd(u, conj), ast.NewNumberLiteral(big.NewRat(2, 1)))
			case "im":
				plain = ast.NewDiv(ast.NewSub(u, conj), timesUnit(ast.NewNumberLiteral(big.NewRat(2, 1))))
			default:
				plain = conj
			}
		}
		if plain == nil {
			failed = true
			return n
		}
		return plain
	})
	if failed {
		return nil
	}
	return out
}

// plainArgument is arg u without arg, or nil.
func (d *digitsRun) plainArgument(u ast.Expr) ast.Expr {
	var v digitsNumber
	if ball.Catch(func() { v = d.value(d.build(u)) }) != nil || v.b.HasZero() {
		return nil
	}
	if v.b.IsReal() || d.isReal(u) {
		if s, known := v.b.Re.Sign(); known && s > 0 {
			return ast.NewNumberLiteral(new(big.Rat))
		}
		return &ast.Symbol{Name: "pi"}
	}
	conj := d.conjugated(u)
	if s, known := v.b.Im.Sign(); !known || s == 0 || conj == nil {
		return nil
	}
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	return ast.NewDiv(ast.NewSub(callOf("log", u), callOf("log", conj)), timesUnit(two))
}

// conjugated is conj(e) for an expression without symbols, with conj carried down to the numbers; nil where a
// function stands in the way.
func (d *digitsRun) conjugated(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n
	case *ast.ComplexLiteral:
		if n.Imag == nil {
			return n
		}
		re := n.Real
		if re == nil {
			re = new(big.Float)
		}
		return ast.NewComplex(re, new(big.Float).Neg(n.Imag))
	case *ast.Symbol:
		if strings.EqualFold(n.Name, "i") {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: n}
		}
		if digitsConstant(n.Name) {
			return n
		}
		return nil
	case *ast.UnaryExpr:
		if u := d.conjugated(n.Expr); u != nil {
			return &ast.UnaryExpr{Op: n.Op, Expr: u}
		}
		return nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if k, ok := n.Right.(*ast.NumberLiteral); (!ok || !k.Value.IsInt()) && !d.offCut(n.Left, "log") {
				return nil
			}
		}
		l, r := d.conjugated(n.Left), d.conjugated(n.Right)
		if l == nil || r == nil {
			return nil
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if (&digitsNode{op: digitsCall, name: name, kids: make([]*digitsNode, 1)}).realCall() {
			return n
		}
		if !digitsEntire[name] && !d.offCut(n.Args[0], name) {
			return nil
		}
		if u := d.conjugated(n.Args[0]); u != nil {
			return &ast.CallExpr{Callee: n.Callee, Args: []ast.Expr{u}}
		}
	}
	return nil
}

// offCut reports that u is off the branch cut of a function: neither real, unless positive for sqrt and log, nor
// imaginary for one with a cut on that axis.
func (d *digitsRun) offCut(u ast.Expr, name string) bool {
	var v digitsNumber
	if ball.Catch(func() { v = d.value(d.build(u)) }) != nil {
		return false
	}
	re, reKnown := v.b.Re.Sign()
	switch name {
	case "sqrt", "cbrt", "log", "ln":
		if reKnown && re > 0 {
			return true
		}
	}
	if im, known := v.b.Im.Sign(); !known || im == 0 {
		return false
	}
	return !digitsImaginaryCuts[name] || reKnown && re != 0
}
