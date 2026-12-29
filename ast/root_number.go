package ast

import (
	"math/big"
	"strings"
)

// Algebraic numbers: RootOf(P, k), the root with the index k of a polynomial P in one symbol with rational
// coefficients. Package polynomial defines the order of the roots (root_number.go there).
//
// The symbol of P is bound: RootOf(t^5 - t - 1, 0) is one number, whatever t is outside of it. So that no walk over a tree can
// differentiate by it, substitute into it or count it among the symbols, the tree does not hold it as a Symbol. The number is a
// call whose arguments are the index and the coefficients of P from the constant one up, and whose head is
// rootNumberPrefix followed by the name with which P was written. No identifier has a colon, so no function of the input can be
// taken for one. The printers write the number as RootOf(P, k), and the parser reads that back.
//
// RootOf(P, y) and RootOf(P, y, x0, a, b), whose second argument is a symbol, are the algebraic functions of the
// integrator and stay calls of RootOf.

const (
	// RootOfHead is the name of the function in the input.
	RootOfHead       = "RootOf"
	rootNumberPrefix = "RootOf:"
	// RootNumberMaxDegree bounds the degree of a polynomial that is read as one of an algebraic number.
	RootNumberMaxDegree = 200
)

// rootNumberConstants are the names that are numbers, so that they cannot be the symbol of P.
var rootNumberConstants = map[string]bool{"pi": true, "π": true, "e": true, "i": true, "I": true, "oo": true}

// IsRootNumber reports an algebraic number RootOf(P, k).
func IsRootNumber(e Expr) bool {
	c, ok := e.(*CallExpr)
	return ok && c != nil && c.Callee != nil && len(c.Args) >= 3 && strings.HasPrefix(c.Callee.Name, rootNumberPrefix)
}

// NewRootNumber is RootOf(P, index) with the coefficients of P from the constant one up. The name is that of the symbol with which
// P is printed.
func NewRootNumber(name string, coefficients []*big.Rat, index int) *CallExpr {
	args := make([]Expr, 0, len(coefficients)+1)
	args = append(args, NewNumberLiteral(big.NewRat(int64(index), 1)))
	for _, c := range coefficients {
		args = append(args, NewNumberLiteral(new(big.Rat).Set(c)))
	}
	return &CallExpr{Callee: &Symbol{Name: rootNumberPrefix + name}, Args: args}
}

// RootNumberParts is the name of the symbol, the coefficients of P and the index. ok is false when an argument is not a number,
// which no reader of this package makes.
func RootNumberParts(e Expr) (name string, coefficients []*big.Rat, index int, ok bool) {
	if !IsRootNumber(e) {
		return "", nil, 0, false
	}
	c := e.(*CallExpr)
	for i, a := range c.Args {
		value, isNumber := literalRat(a)
		if !isNumber {
			return "", nil, 0, false
		}
		if i > 0 {
			coefficients = append(coefficients, value)
			continue
		}
		if !value.IsInt() || value.Sign() < 0 || !value.Num().IsInt64() || value.Num().Int64() > RootNumberMaxDegree {
			return "", nil, 0, false
		}
		index = int(value.Num().Int64())
	}
	return strings.TrimPrefix(c.Callee.Name, rootNumberPrefix), coefficients, index, true
}

// literalRat reads a number as the passes over a tree may leave it: a literal, one with a sign, or a quotient of two.
func literalRat(e Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *NumberLiteral:
		if n == nil {
			return nil, false
		}
		if n.Value == nil {
			return new(big.Rat), true
		}
		return new(big.Rat).Set(n.Value), true
	case *UnaryExpr:
		v, ok := literalRat(n.Expr)
		if ok && n.Op == UnaryMinus {
			v.Neg(v)
		}
		return v, ok
	case *BinaryExpr:
		if n.Op != BinaryDiv {
			return nil, false
		}
		a, okA := literalRat(n.Left)
		b, okB := literalRat(n.Right)
		if !okA || !okB || b.Sign() == 0 {
			return nil, false
		}
		return a.Quo(a, b), true
	}
	return nil, false
}

// ReadRootNumber turns a call RootOf(P, k) into the form of an algebraic number. ok is false for any other call, and for one whose
// P is not a polynomial of a degree above 0 in exactly one symbol with rational coefficients, or whose k is not one of 0, ..., n-1
// for the degree n of P.
func ReadRootNumber(c *CallExpr) (*CallExpr, bool) {
	if c == nil || c.Callee == nil || !strings.EqualFold(c.Callee.Name, RootOfHead) || len(c.Args) != 2 {
		return nil, false
	}
	k, isNumber := c.Args[1].(*NumberLiteral)
	if !isNumber || k == nil || k.Value != nil && (!k.Value.IsInt() || k.Value.Sign() < 0 || !k.Value.Num().IsInt64()) {
		return nil, false
	}
	index := int64(0)
	if k.Value != nil {
		index = k.Value.Num().Int64()
	}
	name := ""
	p, ok := readRationalPolynomial(c.Args[0], &name)
	if !ok || name == "" || len(p) < 2 || index >= int64(len(p)-1) {
		return nil, false
	}
	return NewRootNumber(name, p, int(index)), true
}

// readRationalPolynomial reads e as a polynomial in one symbol, whose name it sets, with trailing zeros removed.
func readRationalPolynomial(e Expr, name *string) ([]*big.Rat, bool) {
	trim := func(p []*big.Rat) []*big.Rat {
		for len(p) > 0 && p[len(p)-1].Sign() == 0 {
			p = p[:len(p)-1]
		}
		return p
	}
	combine := func(a, b []*big.Rat, minus bool) []*big.Rat {
		out := make([]*big.Rat, max(len(a), len(b)))
		for i := range out {
			out[i] = new(big.Rat)
			if i < len(a) {
				out[i].Set(a[i])
			}
			if i < len(b) && minus {
				out[i].Sub(out[i], b[i])
			} else if i < len(b) {
				out[i].Add(out[i], b[i])
			}
		}
		return trim(out)
	}
	product := func(a, b []*big.Rat) ([]*big.Rat, bool) {
		if len(a) == 0 || len(b) == 0 {
			return nil, true
		}
		if len(a)+len(b)-2 > RootNumberMaxDegree {
			return nil, false
		}
		out := make([]*big.Rat, len(a)+len(b)-1)
		for i := range out {
			out[i] = new(big.Rat)
		}
		term := new(big.Rat)
		for i, x := range a {
			for j, y := range b {
				out[i+j].Add(out[i+j], term.Mul(x, y))
			}
		}
		return trim(out), true
	}
	switch n := e.(type) {
	case *NumberLiteral:
		v, ok := literalRat(n)
		if !ok {
			return nil, false
		}
		return trim([]*big.Rat{v}), true
	case *Symbol:
		if n == nil || n.Name == "" || rootNumberConstants[n.Name] || *name != "" && *name != n.Name {
			return nil, false
		}
		*name = n.Name
		return []*big.Rat{new(big.Rat), big.NewRat(1, 1)}, true
	case *UnaryExpr:
		p, ok := readRationalPolynomial(n.Expr, name)
		if ok && n.Op == UnaryMinus {
			p = combine(nil, p, true)
		}
		return p, ok
	case *BinaryExpr:
		a, ok := readRationalPolynomial(n.Left, name)
		if !ok {
			return nil, false
		}
		if n.Op == BinaryPow {
			k, isNumber := literalRat(n.Right)
			if !isNumber || !k.IsInt() || k.Sign() < 0 || k.Cmp(big.NewRat(RootNumberMaxDegree, 1)) > 0 {
				return nil, false
			}
			out := []*big.Rat{big.NewRat(1, 1)}
			for range k.Num().Int64() {
				if out, ok = product(out, a); !ok {
					return nil, false
				}
			}
			return out, true
		}
		b, ok := readRationalPolynomial(n.Right, name)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case BinaryAdd:
			return combine(a, b, false), true
		case BinarySub:
			return combine(a, b, true), true
		case BinaryMul:
			return product(a, b)
		case BinaryDiv:
			if len(b) != 1 {
				return nil, false
			}
			return product(a, []*big.Rat{new(big.Rat).Inv(b[0])})
		}
	}
	return nil, false
}

// RootNumberCall is the call RootOf(P, k) that the printers write for an algebraic number, with P in falling powers. It is e itself
// for any other call.
func RootNumberCall(e *CallExpr) *CallExpr {
	name, coefficients, index, ok := RootNumberParts(e)
	if !ok {
		return e
	}
	var p Expr
	for k := len(coefficients) - 1; k >= 0; k-- {
		c := coefficients[k]
		if c.Sign() == 0 {
			continue
		}
		size := new(big.Rat).Abs(c)
		var term Expr = NewNumberLiteral(size)
		if k > 0 {
			var power Expr = NewVariable(name)
			if k > 1 {
				power = NewPower(power, NewNumberLiteral(big.NewRat(int64(k), 1)))
			}
			if size.Cmp(big.NewRat(1, 1)) == 0 {
				term = power
			} else {
				term = NewMul(term, power)
			}
		}
		switch {
		case p == nil && c.Sign() < 0 && k > 0:
			if size.Cmp(big.NewRat(1, 1)) == 0 {
				p = &UnaryExpr{Op: UnaryMinus, Expr: term}
			} else {
				p = NewMul(NewNumberLiteral(new(big.Rat).Set(c)), term.(*BinaryExpr).Right)
			}
		case p == nil:
			p = NewNumberLiteral(new(big.Rat).Set(c))
			if k > 0 {
				p = term
			}
		case c.Sign() < 0:
			p = NewSub(p, term)
		default:
			p = NewAdd(p, term)
		}
	}
	return NewCall(RootOfHead, p, NewNumberLiteral(big.NewRat(int64(index), 1)))
}
