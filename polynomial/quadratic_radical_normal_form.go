package polynomial

import (
	"ferratica/ast"
)

// The display of an answer pushed forward by Euler's substitution (unlike_radical_base_change.go).
//
// u ↦ r·x + sqrt(Q), or u ↦ (sqrt(Q) − g)/(x − p), writes every rational function of u as a function of x and
// sqrt(Q), but not in the form a reader expects: the derivative of x*sqrt(tan(x)^2 + 3) came back as
// ((1/2)*(tan(x) + sqrt(tan(x)^2 + 3))^2 + 3/2)*x/(tan(x) + sqrt(tan(x)^2 + 3)). The field Q(x, sqrt(Q)) has
// the basis {1, sqrt(Q)} over Q(x), so each such function is A + B·sqrt(Q) for unique A, B in Q(x). They are
// computed with s^2 = Q, and division by the conjugate: 1/(a + b·s) = (a − b·s)/(a^2 − b^2·Q). The identity
// holds for the functions themselves, with the same principal square root on both sides (s(x)^2 = Q(x) at every
// point), so it changes no value. Other symbols of the answer, such as a primitive standing in for a
// transcendental generator, are rational symbols of A and B. A subexpression is rewritten only when that
// shortens it.

// quadraticRadicalElement is a + b·s with s^2 = q.
type quadraticRadicalElement struct{ a, b *RationalFunc }

// quadraticRadicalMaxPower bounds the integer powers that are multiplied out.
const quadraticRadicalMaxPower = 32

// normalForm rewrites the subexpressions of e, written in variable and the square root of c's radicand, that
// are rational in both, as A + B·sqrt(Q) wherever that is shorter. c must be a quadratic base change.
func (c *radicalBaseChange) normalForm(e ast.Expr, variable string) ast.Expr {
	if c == nil || c.rootOfU == nil || c.info == nil {
		return e
	}
	q, ok := pwcRationalFunc(c.info.radicand)
	if !ok || q.IsZero() {
		return e
	}
	n := &quadraticRadicalNormalizer{q: q.Simplify(), variable: variable, root: c.info.display}
	return n.rewrite(e)
}

type quadraticRadicalNormalizer struct {
	q        *RationalFunc
	variable string
	root     ast.Expr
}

func (n *quadraticRadicalNormalizer) rewrite(e ast.Expr) ast.Expr {
	if v, ok := n.value(e); ok {
		if r := n.render(v); r != nil && len(formatExpr(r)) <= len(formatExpr(e)) {
			return r
		}
	}
	switch t := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = n.rewrite(a)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: n.rewrite(t.Left), Right: n.rewrite(t.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: n.rewrite(t.Expr)}
	}
	return e
}

// value reads e as an element of Q(symbols)(s), or false: a call other than the square root of Q, another
// radical, a symbolic or too large power, or a division by zero.
func (n *quadraticRadicalNormalizer) value(e ast.Expr) (quadraticRadicalElement, bool) {
	if rad, k, den, _, isRad := radicalOfVariable(e, n.variable); isRad {
		r, ok := pwcRationalFunc(rad)
		if !ok || den != 2 || !r.Sub(n.q).Simplify().IsZero() {
			return quadraticRadicalElement{}, false
		}
		return n.power(quadraticRadicalElement{a: NewRationalZero(), b: NewRationalOne()}, k)
	}
	switch t := e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		v, ok := pwcRationalFunc(t)
		if !ok {
			return quadraticRadicalElement{}, false
		}
		return quadraticRadicalElement{a: v, b: NewRationalZero()}, true
	case *ast.UnaryExpr:
		v, ok := n.value(t.Expr)
		if !ok {
			return quadraticRadicalElement{}, false
		}
		switch t.Op {
		case ast.UnaryMinus:
			return quadraticRadicalElement{a: v.a.Neg(), b: v.b.Neg()}, true
		case ast.UnaryPlus:
			return v, true
		}
	case *ast.BinaryExpr:
		l, ok := n.value(t.Left)
		if !ok {
			return quadraticRadicalElement{}, false
		}
		if t.Op == ast.BinaryPow {
			k, isInt := sfbpSmallInteger(t.Right)
			if !isInt {
				return quadraticRadicalElement{}, false
			}
			return n.power(l, k)
		}
		r, ok := n.value(t.Right)
		if !ok {
			return quadraticRadicalElement{}, false
		}
		switch t.Op {
		case ast.BinaryAdd:
			return quadraticRadicalElement{a: l.a.Add(r.a).Simplify(), b: l.b.Add(r.b).Simplify()}, true
		case ast.BinarySub:
			return quadraticRadicalElement{a: l.a.Sub(r.a).Simplify(), b: l.b.Sub(r.b).Simplify()}, true
		case ast.BinaryMul:
			return n.mul(l, r), true
		case ast.BinaryDiv:
			inv, ok := n.inverse(r)
			if !ok {
				return quadraticRadicalElement{}, false
			}
			return n.mul(l, inv), true
		}
	}
	return quadraticRadicalElement{}, false
}

func (n *quadraticRadicalNormalizer) mul(x, y quadraticRadicalElement) quadraticRadicalElement {
	return quadraticRadicalElement{
		a: x.a.Mul(y.a).Add(x.b.Mul(y.b).Mul(n.q)).Simplify(),
		b: x.a.Mul(y.b).Add(x.b.Mul(y.a)).Simplify(),
	}
}

// inverse is (a − b·s)/(a^2 − b^2·q). The norm a^2 − b^2·q is zero only for zero, since q is not a square in
// Q(x) (quadraticBaseChange rejects a square radicand).
func (n *quadraticRadicalNormalizer) inverse(x quadraticRadicalElement) (quadraticRadicalElement, bool) {
	norm := x.a.Mul(x.a).Sub(x.b.Mul(x.b).Mul(n.q)).Simplify()
	if norm.IsZero() {
		return quadraticRadicalElement{}, false
	}
	return quadraticRadicalElement{a: x.a.Div(norm).Simplify(), b: x.b.Neg().Div(norm).Simplify()}, true
}

func (n *quadraticRadicalNormalizer) power(x quadraticRadicalElement, k int64) (quadraticRadicalElement, bool) {
	if k < -quadraticRadicalMaxPower || k > quadraticRadicalMaxPower {
		return quadraticRadicalElement{}, false
	}
	if k < 0 {
		inv, ok := n.inverse(x)
		if !ok {
			return quadraticRadicalElement{}, false
		}
		x, k = inv, -k
	}
	out := quadraticRadicalElement{a: NewRationalOne(), b: NewRationalZero()}
	for ; k > 0; k-- {
		out = n.mul(out, x)
	}
	return out, true
}

// render writes A + B·sqrt(Q), or nil when a coefficient does not print as a parseable expression.
func (n *quadraticRadicalNormalizer) render(v quadraticRadicalElement) ast.Expr {
	var terms []ast.Expr
	if !v.a.IsZero() {
		a := rationalFuncAST(v.a)
		if a == nil {
			return nil
		}
		terms = append(terms, a)
	}
	if !v.b.IsZero() {
		root := cloneExprAST(n.root)
		if !v.b.Sub(NewRationalOne()).Simplify().IsZero() {
			b := rationalFuncAST(v.b)
			if b == nil {
				return nil
			}
			root = ast.NewMul(b, root)
		}
		terms = append(terms, root)
	}
	switch len(terms) {
	case 0:
		return rationalFuncAST(NewRationalZero())
	case 1:
		return terms[0]
	}
	return ast.NewAdd(terms[0], terms[1])
}
