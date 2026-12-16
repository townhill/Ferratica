package polynomial

// Symbolic derivative orders and symbolic exponents of unspecified functions (RUBI 8.10, bead
// Ferratica-at9jm.4).
//
// RUBI writes F^(m)(u) for a symbolic order m as Derivative(m)(F)(u), and D(F^(m)(u)) = F^(1+m)(u)*D(u): the
// definition f^(n) = d/dx f^(n-1) (NIST 1.4.9) with the chain rule h' = f'(g)*g' (NIST 1.4.10), read for a
// formal order. So the orders of one function and argument that differ by an integer form one chain, and
// orders in different chains (m and n, m and 2, m and m+1/2) are independent indeterminates: a generic m is no
// integer, and an identity of independent indeterminates stays one when m is given a value, so an answer
// certified this way is right for every m.
//
// An order is read as a linear form c_0 + sum_i c_i*p_i with rational c_i in parameters p_i and split as
// base + k: k is the integer floor(c_0) and the base keeps the rest, its constant in [0, 1). Then -1+m, m-1 and
// m+(-1) are one order, the base m with k = -1, and the base names the chain. A numeric order keeps its integer
// reading, with a zero base; a non-integer numeric order (a fractional derivative) is not read.
//
// The same linear forms are the exponents of the power products of integrate_abstract_function_monomial.go.

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// afMaxOrderOffset bounds the integer part of an order, as sfbpSmallInteger bounds a numeric one.
const afMaxOrderOffset = 32

// afLinear is constant + sum coeffs[p]*p over parameter symbols p. A value is never changed after it is built:
// every operation returns a new one.
type afLinear struct {
	constant *big.Rat
	coeffs   map[string]*big.Rat // nonzero entries only
}

func afLinearConstant(r *big.Rat) afLinear {
	return afLinear{constant: new(big.Rat).Set(r), coeffs: map[string]*big.Rat{}}
}

func afLinearInt(k int64) afLinear { return afLinearConstant(big.NewRat(k, 1)) }

func afLinearSymbol(name string) afLinear {
	return afLinear{constant: new(big.Rat), coeffs: map[string]*big.Rat{name: big.NewRat(1, 1)}}
}

func (a afLinear) constantPart() *big.Rat {
	if a.constant == nil {
		return new(big.Rat)
	}
	return a.constant
}

func (a afLinear) isZero() bool { return a.constantPart().Sign() == 0 && len(a.coeffs) == 0 }

// isConstant reports a form with no parameter.
func (a afLinear) isConstant() bool { return len(a.coeffs) == 0 }

func (a afLinear) names() []string {
	out := make([]string, 0, len(a.coeffs))
	for name := range a.coeffs {
		out = append(out, name)
	}
	sort.Strings(out)
	return out
}

func (a afLinear) add(b afLinear) afLinear {
	out := afLinear{constant: new(big.Rat).Add(a.constantPart(), b.constantPart()), coeffs: map[string]*big.Rat{}}
	for name, c := range a.coeffs {
		out.coeffs[name] = new(big.Rat).Set(c)
	}
	for name, c := range b.coeffs {
		sum := new(big.Rat).Set(c)
		if prev, ok := out.coeffs[name]; ok {
			sum.Add(sum, prev)
		}
		if sum.Sign() == 0 {
			delete(out.coeffs, name)
			continue
		}
		out.coeffs[name] = sum
	}
	return out
}

func (a afLinear) scale(r *big.Rat) afLinear {
	out := afLinear{constant: new(big.Rat).Mul(a.constantPart(), r), coeffs: map[string]*big.Rat{}}
	if r.Sign() == 0 {
		return out
	}
	for name, c := range a.coeffs {
		out.coeffs[name] = new(big.Rat).Mul(c, r)
	}
	return out
}

func (a afLinear) sub(b afLinear) afLinear { return a.add(b.scale(big.NewRat(-1, 1))) }

func (a afLinear) equal(b afLinear) bool { return a.sub(b).isZero() }

// ratioTo returns the rational r with a = r*b; ok=false when there is none (b = 0, or a not proportional to b).
func (a afLinear) ratioTo(b afLinear) (*big.Rat, bool) {
	if b.isZero() {
		return nil, false
	}
	var r *big.Rat
	if b.constantPart().Sign() != 0 {
		r = new(big.Rat).Quo(a.constantPart(), b.constantPart())
	} else {
		name := b.names()[0]
		c, ok := a.coeffs[name]
		if !ok {
			c = new(big.Rat)
		}
		r = new(big.Rat).Quo(c, b.coeffs[name])
	}
	if !a.equal(b.scale(r)) {
		return nil, false
	}
	return r, true
}

// text prints the form as RUBI does: the constant first, then the parameters in order, so that -1+m reads back
// as itself. A coefficient other than +-1 is written c*p.
func (a afLinear) text() string {
	var b strings.Builder
	if c := a.constantPart(); c.Sign() != 0 || len(a.coeffs) == 0 {
		b.WriteString(c.RatString())
	}
	for _, name := range a.names() {
		c := a.coeffs[name]
		abs := new(big.Rat).Abs(c)
		switch {
		case c.Sign() < 0:
			b.WriteString("-")
		case b.Len() > 0:
			b.WriteString("+")
		}
		if abs.Cmp(big.NewRat(1, 1)) != 0 {
			b.WriteString(abs.RatString() + "*")
		}
		b.WriteString(name)
	}
	return b.String()
}

// ast parses the form's text back; text is always parseable.
func (a afLinear) ast() ast.Expr {
	parsed, ok := sfbpParse(a.text())
	if !ok {
		return ast.NewNumberLiteral(a.constantPart())
	}
	return parsed
}

// afReservedOrderSymbol reports the names that read as constants rather than parameters.
func afReservedOrderSymbol(name string) bool {
	switch strings.ToLower(name) {
	case "e", "i", "pi":
		return true
	}
	return false
}

// afLinearOf reads e as a linear form. A symbol for which forbidden is true, a constant symbol, a call and a
// product of two parameters are not read.
func afLinearOf(e ast.Expr, forbidden func(string) bool) (afLinear, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return afLinear{}, false
		}
		return afLinearConstant(n.Value), true
	case *ast.Symbol:
		if n == nil || afReservedOrderSymbol(n.Name) || (forbidden != nil && forbidden(n.Name)) {
			return afLinear{}, false
		}
		return afLinearSymbol(n.Name), true
	case *ast.UnaryExpr:
		inner, ok := afLinearOf(n.Expr, forbidden)
		if !ok {
			return afLinear{}, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, true
		case ast.UnaryMinus:
			return inner.scale(big.NewRat(-1, 1)), true
		}
		return afLinear{}, false
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			r, ok := evalNumericRationalConstant(n)
			if !ok {
				return afLinear{}, false
			}
			return afLinearConstant(r), true
		}
		left, ok1 := afLinearOf(n.Left, forbidden)
		right, ok2 := afLinearOf(n.Right, forbidden)
		if !ok1 || !ok2 {
			return afLinear{}, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return left.add(right), true
		case ast.BinarySub:
			return left.sub(right), true
		case ast.BinaryMul:
			if left.isConstant() {
				return right.scale(left.constantPart()), true
			}
			if right.isConstant() {
				return left.scale(right.constantPart()), true
			}
		case ast.BinaryDiv:
			if right.isConstant() && right.constantPart().Sign() != 0 {
				return left.scale(new(big.Rat).Inv(right.constantPart())), true
			}
		}
	}
	return afLinear{}, false
}

// afSplitOrder splits an order into its base and integer offset (see the file comment). ok=false for a
// non-integer numeric order and for an offset beyond afMaxOrderOffset.
func afSplitOrder(order afLinear) (afLinear, int64, bool) {
	c := order.constantPart()
	floor := new(big.Int).Div(c.Num(), c.Denom()) // Euclidean: the floor for a positive denominator
	if !floor.IsInt64() || floor.Int64() > afMaxOrderOffset || floor.Int64() < -afMaxOrderOffset {
		return afLinear{}, 0, false
	}
	k := floor.Int64()
	base := order.sub(afLinearInt(k))
	if base.isConstant() && !base.isZero() {
		return afLinear{}, 0, false
	}
	return base, k, true
}

// afReadOrder reads the order of Derivative(order)(F)(u). variable may not occur in it: an order is a constant.
func afReadOrder(e ast.Expr, variable string) (afLinear, int64, bool) {
	if k, ok := sfbpSmallInteger(e); ok {
		return afLinear{constant: new(big.Rat), coeffs: map[string]*big.Rat{}}, k, true
	}
	order, ok := afLinearOf(e, func(name string) bool { return name == variable || strings.HasPrefix(name, "Zab") })
	if !ok {
		return afLinear{}, 0, false
	}
	return afSplitOrder(order)
}

// afReadOrderText reads an order from its text, as instantiateAbstractFunctions meets it.
func afReadOrderText(text, variable string) (afLinear, int64, bool) {
	parsed, ok := sfbpParse(strings.TrimSpace(text))
	if !ok {
		return afLinear{}, 0, false
	}
	return afReadOrder(parsed, variable)
}

// afOrderText prints base + offset.
func afOrderText(base afLinear, offset int64) string {
	return base.add(afLinearInt(offset)).text()
}
