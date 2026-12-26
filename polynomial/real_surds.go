package polynomial

import (
	"errors"
	"math/big"
	"math/bits"
	"slices"
	"strings"

	"ferratica/ast"
)

// Exact arithmetic with nested real square roots, such as sqrt((sqrt(5) + 1)/2).
//
// A surdField is a tower Q(r1)(r2)...: each rk is the positive square root of a positive element of the field
// below that is no square there. So every level is a quadratic extension with the basis 1, rk, an element is zero
// exactly when its coordinates are, and its inverse comes from the conjugate. Whether an element is a square is
// decided exactly, level by level: for a + b*r with r^2 = d and b != 0,
//
//	(x + y*r)^2 = a + b*r  =>  x^2 + y^2*d = a, 2*x*y = b  =>  x^2 = (a +- n)/2 with n^2 = a^2 - b^2*d,
//
// so it is a square exactly when n is in the field below and one of the two values of x^2 is a square there. All
// elements are real, and the sign of a root is that of its numeric value.

// surdMaxLevels bounds the number of square roots: an element has 2^levels coordinates.
const surdMaxLevels = 6

// surdPrecision is the precision, in bits, at which signs are read. An element whose value is below
// 2^-surdZeroBits at that precision has no sign.
const (
	surdPrecision = 512
	surdZeroBits  = 256
)

var errNotSurd = errors.New("not a number made of rational numbers and real square roots")

// surd holds the coordinates of an element: that of the product of the roots rk with bit k of the index set.
// Its length is a power of 2, and the levels above are zero.
type surd []*big.Rat

type surdField struct {
	squares []surd // rk^2
	names   []string
	values  []*big.Float
}

func surdRat(r *big.Rat) surd { return surd{r} }

func surdInt(n int64) surd { return surd{big.NewRat(n, 1)} }

func (a surd) isZero() bool {
	return !slices.ContainsFunc(a, func(c *big.Rat) bool { return c.Sign() != 0 })
}

// rational is the value of an element that has no root in it.
func (a surd) rational() (*big.Rat, bool) {
	for _, c := range a[1:] {
		if c.Sign() != 0 {
			return nil, false
		}
	}
	return a[0], true
}

// halves are the coordinates a0 and a1 of a = a0 + a1*r for the root r of the level below size.
func (a surd) halves(size int) (surd, surd) {
	a = a.pad(size)
	return a[:size/2], a[size/2 : size]
}

func (a surd) pad(size int) surd {
	for len(a) < size {
		a = append(slices.Clip(a), new(big.Rat))
	}
	return a
}

func surdAdd(a, b surd) surd {
	n := max(len(a), len(b))
	a, b = a.pad(n), b.pad(n)
	out := make(surd, n)
	for i := range out {
		out[i] = new(big.Rat).Add(a[i], b[i])
	}
	return out
}

func surdNeg(a surd) surd {
	out := make(surd, len(a))
	for i := range out {
		out[i] = new(big.Rat).Neg(a[i])
	}
	return out
}

func surdSub(a, b surd) surd { return surdAdd(a, surdNeg(b)) }

func (f *surdField) mul(a, b surd) surd {
	n := max(len(a), len(b))
	if n == 1 {
		return surd{new(big.Rat).Mul(a[0], b[0])}
	}
	a0, a1 := a.halves(n)
	b0, b1 := b.halves(n)
	low := f.mul(a0, b0)
	if !a1.isZero() && !b1.isZero() {
		low = surdAdd(low, f.mul(f.mul(a1, b1), f.squares[bits.Len(uint(n))-2]))
	}
	high := surdAdd(f.mul(a0, b1), f.mul(a1, b0))
	return append(slices.Clip(low.pad(n/2)), high.pad(n/2)...)
}

// inv is 1/a. ok is false for 0.
func (f *surdField) inv(a surd) (surd, bool) {
	if r, isRational := a.rational(); isRational {
		if r.Sign() == 0 {
			return nil, false
		}
		return surd{new(big.Rat).Inv(r)}, true
	}
	n := len(a)
	a0, a1 := a.halves(n)
	if a1.isZero() {
		return f.inv(a0)
	}
	norm := surdSub(f.mul(a0, a0), f.mul(f.mul(a1, a1), f.squares[bits.Len(uint(n))-2]))
	below, ok := f.inv(norm)
	if !ok {
		return nil, false
	}
	return f.mul(append(slices.Clip(a0.pad(n/2)), surdNeg(a1)...), below), true
}

func (f *surdField) value(a surd) *big.Float {
	number := func() *big.Float { return new(big.Float).SetPrec(surdPrecision) }
	sum := number()
	for i, c := range a {
		if c.Sign() == 0 {
			continue
		}
		term := number().SetRat(c)
		for k, v := range f.values {
			if i>>k&1 == 1 {
				term.Mul(term, v)
			}
		}
		sum.Add(sum, term)
	}
	return sum
}

// sign is that of a, 0 for zero. ok is false when the value is too small to tell.
func (f *surdField) sign(a surd) (sign int, ok bool) {
	if a.isZero() {
		return 0, true
	}
	v := f.value(a)
	if v.Sign() == 0 || v.MantExp(nil) < -surdZeroBits {
		return 0, false
	}
	return v.Sign(), true
}

// rootOf is a square root of a in the field, of either sign.
func (f *surdField) rootOf(a surd) (surd, bool) {
	if r, isRational := a.rational(); isRational && len(a) == 1 {
		if r.Sign() < 0 {
			return nil, false
		}
		num, den := new(big.Int).Sqrt(r.Num()), new(big.Int).Sqrt(r.Denom())
		root := new(big.Rat).SetFrac(num, den)
		return surd{root}, new(big.Rat).Mul(root, root).Cmp(r) == 0
	}
	n := len(a)
	level := bits.Len(uint(n)) - 2
	d := f.squares[level]
	a0, a1 := a.halves(n)
	withRoot := func(low, high surd) surd { return append(slices.Clip(low.pad(n/2)), high.pad(n/2)...) }
	if a1.isZero() {
		if root, ok := f.rootOf(a0); ok {
			return root, true
		}
		below, _ := f.inv(d)
		root, ok := f.rootOf(f.mul(a0, below).pad(n / 2))
		return withRoot(surdInt(0), root), ok
	}
	norm, ok := f.rootOf(surdSub(f.mul(a0, a0), f.mul(f.mul(a1, a1), d)).pad(n / 2))
	if !ok {
		return nil, false
	}
	half := surdRat(big.NewRat(1, 2))
	for _, n2 := range []surd{norm, surdNeg(norm)} {
		x, ok := f.rootOf(f.mul(half, surdAdd(a0, n2)).pad(n / 2))
		if !ok || x.isZero() {
			continue
		}
		below, _ := f.inv(x)
		return withRoot(x, f.mul(f.mul(half, a1), below)), true
	}
	return nil, false
}

// sqrt is the positive square root of a. The field grows when it has none.
func (f *surdField) sqrt(a surd) (surd, error) {
	sign, ok := f.sign(a)
	if !ok || sign < 0 {
		return nil, errNotSurd
	}
	if sign == 0 {
		return surdInt(0), nil
	}
	if root, ok := f.rootOf(a.pad(1 << len(f.squares))); ok {
		if sign, ok = f.sign(root); !ok {
			return nil, errNotSurd
		}
		if sign < 0 {
			root = surdNeg(root)
		}
		return root, nil
	}
	if len(f.squares) == surdMaxLevels {
		return nil, errNotSurd
	}
	// The squares in the common factor of the coordinates are taken out: sqrt(12) is 2*sqrt(3), and
	// sqrt(8 + 4*sqrt(3)) is 2*sqrt(2 + sqrt(3)).
	outside := surdOutside(a)
	inverse := new(big.Rat).Inv(outside)
	inside := f.mul(a, surdRat(new(big.Rat).Mul(inverse, inverse)))
	name := "sqrt(" + f.text(inside) + ")"
	value := new(big.Float).SetPrec(surdPrecision).Sqrt(f.value(inside))
	size := 1 << len(f.squares)
	f.squares, f.names, f.values = append(f.squares, inside.pad(size)), append(f.names, name), append(f.values, value)
	root := surdInt(0).pad(2 * size)
	root[size] = outside
	return root, nil
}

// surdOutside is a rational number whose square divides the coordinates of a: for a rational a the one that leaves
// an integer without small square factors, else the one that takes the squares out of their common factor.
func surdOutside(a surd) *big.Rat {
	num, den := new(big.Int), big.NewInt(1)
	for _, c := range a {
		if c.Sign() != 0 {
			num.GCD(nil, nil, num, new(big.Int).Abs(c.Num()))
			den.Mul(den, new(big.Int).Quo(c.Denom(), new(big.Int).GCD(nil, nil, den, c.Denom())))
		}
	}
	if _, isRational := a.rational(); isRational {
		num.Mul(num, den) // sqrt(p/q) = sqrt(p*q)/q
	} else {
		k := surdSquarePart(den)
		return new(big.Rat).SetFrac(surdSquarePart(num), k)
	}
	return new(big.Rat).SetFrac(surdSquarePart(num), den)
}

// surdSquarePart is a number whose square divides n > 0, with all prime factors below 1000 that it can have.
func surdSquarePart(n *big.Int) *big.Int {
	out, rest := big.NewInt(1), new(big.Int).Set(n)
	if root := new(big.Int).Sqrt(n); new(big.Int).Mul(root, root).Cmp(n) == 0 {
		return root
	}
	for p := int64(2); p < 1000; p++ {
		square := big.NewInt(p * p)
		for {
			q, r := new(big.Int).QuoRem(rest, square, new(big.Int))
			if r.Sign() != 0 {
				break
			}
			rest = q
			out.Mul(out, big.NewInt(p))
		}
	}
	return out
}

// nested reports whether a root of a sum with a root in it is in the field.
func (f *surdField) nested() bool {
	return slices.ContainsFunc(f.squares, func(d surd) bool { _, isRational := d.rational(); return !isRational })
}

// text writes a over one denominator: (2 + sqrt(2))/8, sqrt(3)/6, -1/2.
func (f *surdField) text(a surd) string {
	den := big.NewInt(1)
	for _, c := range a {
		den.Mul(den, new(big.Int).Quo(c.Denom(), new(big.Int).GCD(nil, nil, den, c.Denom())))
	}
	var out strings.Builder
	terms := 0
	for i, c := range a {
		if c.Sign() == 0 {
			continue
		}
		var factors []string
		for k, name := range f.names {
			if i>>k&1 == 1 {
				factors = append(factors, name)
			}
		}
		n := new(big.Rat).Mul(c, new(big.Rat).SetInt(den)).Num()
		size := new(big.Int).Abs(n)
		if len(factors) == 0 || size.Cmp(big.NewInt(1)) != 0 {
			factors = append([]string{size.String()}, factors...)
		}
		switch {
		case terms > 0 && n.Sign() < 0:
			out.WriteString(" - ")
		case terms > 0:
			out.WriteString(" + ")
		case n.Sign() < 0:
			out.WriteString("-")
		}
		out.WriteString(strings.Join(factors, "*"))
		terms++
	}
	switch {
	case terms == 0:
		return "0"
	case den.Cmp(big.NewInt(1)) == 0:
		return out.String()
	case terms == 1:
		return out.String() + "/" + den.String()
	}
	return "(" + out.String() + ")/" + den.String()
}

// read reads a number: rational numbers, + - * /, sqrt, and powers whose exponent has a denominator that is a
// power of 2, with real values throughout.
func (f *surdField) read(e ast.Expr) (surd, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value != nil {
			return surdRat(n.Value), nil
		}
	case *ast.UnaryExpr:
		inner, err := f.read(n.Expr)
		if err != nil || n.Op == ast.UnaryPlus {
			return inner, err
		}
		if n.Op == ast.UnaryMinus {
			return surdNeg(inner), nil
		}
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			inner, err := f.read(n.Args[0])
			if err != nil {
				return nil, err
			}
			return f.sqrt(inner)
		}
	case *ast.BinaryExpr:
		left, err := f.read(n.Left)
		if err != nil {
			return nil, err
		}
		right, err := f.read(n.Right)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return surdAdd(left, right), nil
		case ast.BinarySub:
			return surdSub(left, right), nil
		case ast.BinaryMul:
			return f.mul(left, right), nil
		case ast.BinaryDiv:
			if below, ok := f.inv(right); ok {
				return f.mul(left, below), nil
			}
		case ast.BinaryPow:
			if exponent, isRational := right.rational(); isRational {
				return f.pow(left, exponent)
			}
		}
	}
	return nil, errNotSurd
}

// surdMaxExponent bounds the numerator of an exponent.
const surdMaxExponent = 64

func (f *surdField) pow(a surd, exponent *big.Rat) (surd, error) {
	k := exponent.Num()
	if !k.IsInt64() || k.CmpAbs(big.NewInt(surdMaxExponent)) > 0 {
		return nil, errNotSurd
	}
	for den := new(big.Int).Set(exponent.Denom()); den.Cmp(big.NewInt(1)) != 0; den.Rsh(den, 1) {
		if den.Bit(0) == 1 {
			return nil, errNotSurd
		}
		var err error
		if a, err = f.sqrt(a); err != nil {
			return nil, err
		}
	}
	count := k.Int64()
	if count < 0 {
		var ok bool
		if a, ok = f.inv(a); !ok {
			return nil, errNotSurd
		}
		count = -count
	}
	out := surdInt(1)
	for range count {
		out = f.mul(out, a)
	}
	return out, nil
}

// surdTerm is one term of a surdSum: a number times a product of factors, which are written as they were read.
type surdTerm struct {
	coefficient surd
	factors     []string
}

// surdSum multiplies e out into terms with coefficients in the field. The factors are the symbols in e and
// the calls with one in them. ok is false for anything that is no polynomial in these.
func (f *surdField) surdSum(e ast.Expr) (terms []surdTerm, ok bool) {
	if len(freeSymbols(e)) == 0 {
		number, err := f.read(e)
		if err != nil {
			return nil, false
		}
		return []surdTerm{{coefficient: number}}, true
	}
	switch n := e.(type) {
	case *ast.Symbol, *ast.CallExpr:
		return []surdTerm{{surdInt(1), []string{ast.Format(e)}}}, true
	case *ast.UnaryExpr:
		if terms, ok = f.surdSum(n.Expr); ok && n.Op == ast.UnaryMinus {
			return f.times(terms, []surdTerm{{coefficient: surdInt(-1)}}), true
		}
		return terms, ok && n.Op == ast.UnaryPlus
	case *ast.BinaryExpr:
		left, okLeft := f.surdSum(n.Left)
		right, okRight := f.surdSum(n.Right)
		if !okLeft || !okRight {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return f.collect(append(slices.Clip(left), right...)), true
		case ast.BinarySub:
			return f.collect(append(slices.Clip(left), f.times(right, []surdTerm{{coefficient: surdInt(-1)}})...)), true
		case ast.BinaryMul:
			return f.times(left, right), true
		case ast.BinaryDiv:
			if len(right) == 1 && len(right[0].factors) == 0 {
				if below, ok := f.inv(right[0].coefficient); ok {
					return f.times(left, []surdTerm{{coefficient: below}}), true
				}
			}
		}
	}
	return nil, false
}

func (f *surdField) times(a, b []surdTerm) []surdTerm {
	var out []surdTerm
	for _, x := range a {
		for _, y := range b {
			factors := append(slices.Clip(x.factors), y.factors...)
			out = append(out, surdTerm{f.mul(x.coefficient, y.coefficient), factors})
		}
	}
	return f.collect(out)
}

// collect adds the terms with equal factors and drops those that are zero.
func (f *surdField) collect(terms []surdTerm) []surdTerm {
	index := map[string]int{}
	var out []surdTerm
	for _, t := range terms {
		sorted := slices.Clone(t.factors)
		slices.Sort(sorted)
		key := strings.Join(sorted, "\x00")
		if at, seen := index[key]; seen {
			out[at].coefficient = surdAdd(out[at].coefficient, t.coefficient)
			continue
		}
		index[key] = len(out)
		out = append(out, t)
	}
	return slices.DeleteFunc(out, func(t surdTerm) bool { return t.coefficient.isZero() })
}

// sumText writes the terms.
func (f *surdField) sumText(terms []surdTerm) string {
	if len(terms) == 0 {
		return "0"
	}
	var out strings.Builder
	for i, t := range terms {
		coefficient := f.text(t.coefficient)
		negative := strings.HasPrefix(coefficient, "-")
		if negative {
			coefficient = f.text(surdNeg(t.coefficient))
		}
		switch {
		case i > 0 && negative:
			out.WriteString(" - ")
		case i > 0:
			out.WriteString(" + ")
		case negative:
			out.WriteString("-")
		}
		_, isRational := t.coefficient.rational()
		product := strings.Join(t.factors, "*")
		switch {
		case product == "":
			if !isRational && negative {
				coefficient = "(" + coefficient + ")"
			}
			out.WriteString(coefficient)
		case coefficient == "1":
			out.WriteString(product)
		case strings.ContainsAny(coefficient, "+-") && !strings.HasPrefix(coefficient, "("):
			out.WriteString("(" + coefficient + ")*" + product)
		default:
			out.WriteString(coefficient + "*" + product)
		}
	}
	return out.String()
}
