package polynomial

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// The evaluated tree of answer_digits.go: sums and products with all their operands, equal parts shared.
//
// CONJUGATES. The integrator writes real antiderivatives with conjugate terms, i*log(1-i*x) - i*log(1+i*x), whose
// imaginary parts cancel. A ball around 0 is all that arithmetic can show of that. Every node therefore carries the key of its
// conjugate expression. Where a node and its conjugate have the same key, and no function inside was evaluated on its
// branch cut (where f(conj z) is not conj f(z)), the value is its own conjugate: its imaginary part is 0 exactly.
//
// The functions re, im, arg and conj (answer_digits_parts.go) hold on a cut too: z*conj(z) is real for z = sqrt(-2). For them a
// node carries a third key, of conj(node), in which conj is only carried through sums, products and integer powers.

const rootSumCall = rsRootSumPlaceholder

func hashKey(tag string, parts ...[]byte) digitsKey {
	h := sha256.New()
	h.Write([]byte(tag))
	for _, p := range parts {
		h.Write([]byte{byte(len(p))})
		h.Write(p)
	}
	var k digitsKey
	copy(k[:], h.Sum(nil))
	return k
}

func (s digitsSigned) bytes() []byte {
	b := append([]byte{}, s.key[:]...)
	if s.minus {
		return append(b, 1)
	}
	return append(b, 0)
}

func (s digitsSigned) times(minus bool) digitsSigned { return digitsSigned{s.key, s.minus != minus} }

// finish shares the node with an equal one that exists.
func (d *digitsRun) finish(n *digitsNode) *digitsNode {
	key := hashKey("node", n.self.bytes(), []byte{byte(n.op)})
	if known := d.shared[key]; known != nil && known.inRoot == n.inRoot {
		return known
	}
	if d.shared != nil {
		d.shared[key] = n
	}
	return n
}

func (d *digitsRun) build(e ast.Expr) *digitsNode { return d.buildIn(e, "") }

// buildIn builds the tree of e. root is the variable of the enclosing sum over roots, "" for none.
func (d *digitsRun) buildIn(e ast.Expr, root string) *digitsNode {
	n := d.shape(e, root)
	for _, k := range n.kids {
		n.inRoot = n.inRoot || k.inRoot
	}
	if !n.inRoot {
		n.e = e
	}
	n.setKeys()
	return d.finish(n)
}

func (d *digitsRun) shape(e ast.Expr, root string) *digitsNode {
	kids := func(args ...ast.Expr) []*digitsNode {
		out := make([]*digitsNode, len(args))
		for i, a := range args {
			out[i] = d.buildIn(a, root)
		}
		return out
	}
	number := func(z gaussianRat) *digitsNode {
		return &digitsNode{op: digitsNumberOp, value: digitsLinear{z, gaussianInt(0, 0)}}
	}
	switch x := e.(type) {
	case *ast.NumberLiteral:
		return number(gaussianRat{x.Value, new(big.Rat)})
	case *ast.ComplexLiteral:
		z := gaussianInt(0, 0)
		if x.Real != nil {
			z.re, _ = x.Real.Rat(nil)
		}
		if x.Imag != nil {
			z.im, _ = x.Imag.Rat(nil)
		}
		return number(z)
	case *ast.Symbol:
		if root != "" && x.Name == root {
			return &digitsNode{op: digitsRoot, inRoot: true}
		}
		switch strings.ToLower(x.Name) {
		case "pi":
			return &digitsNode{op: digitsPi}
		case "e":
			return &digitsNode{op: digitsE}
		case "eulergamma":
			return &digitsNode{op: digitsGamma}
		case "catalan":
			return &digitsNode{op: digitsCatalan}
		case "i":
			return number(gaussianInt(0, 1))
		}
		fail(ball.Unsupported, "unbound symbol %s", x.Name)
	case *ast.UnaryExpr:
		return &digitsNode{op: digitsSum, kids: kids(x.Expr), minus: []bool{x.Op == ast.UnaryMinus}}
	case *ast.BinaryExpr:
		switch x.Op {
		case ast.BinaryPow:
			return &digitsNode{op: digitsPower, kids: kids(x.Left, x.Right)}
		case ast.BinaryAdd, ast.BinarySub:
			n := &digitsNode{op: digitsSum}
			d.operands(n, e, false, root, ast.BinaryAdd, ast.BinarySub)
			return n
		default:
			n := &digitsNode{op: digitsProduct}
			d.operands(n, e, false, root, ast.BinaryMul, ast.BinaryDiv)
			return n
		}
	case *ast.CallExpr:
		if ast.IsListCall(x) {
			return &digitsNode{op: digitsList, kids: kids(x.Args...)}
		}
		if x.Callee == nil {
			break
		}
		if ast.IsRootNumber(x) {
			number, err := readRootNumber(x)
			if err != nil {
				fail(ball.Unsupported, "%s: %s", shortText(x), err)
			}
			if q, ok := number.rational(); ok {
				return &digitsNode{op: digitsNumberOp, value: digitsLinear{gaussianRat{q, new(big.Rat)}, gaussianInt(0, 0)}}
			}
			return &digitsNode{op: digitsRootNumber, number: number}
		}
		if x.Callee.Name == rootSumCall && len(x.Args) == 1 {
			if at, ok := omegaIntegerLiteral(x.Args[0]); ok && at >= 0 && int(at) < len(d.blocks) {
				return &digitsNode{op: digitsRootSum, block: int(at)}
			}
		}
		return &digitsNode{op: digitsCall, name: x.Callee.Name, kids: kids(x.Args...)}
	}
	fail(ball.Unsupported, "%s has no numeric value", shortText(e))
	return nil
}

// operands appends the operands of a chain of sums or products, from the left; it does not recurse along the chain.
func (d *digitsRun) operands(n *digitsNode, e ast.Expr, inverse bool, root string, op, inverseOp ast.BinaryOp) {
	type operand struct {
		e       ast.Expr
		inverse bool
	}
	var rest []operand // from the right
	stack := []operand{{e, inverse}}
	for len(stack) > 0 {
		top := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if b, ok := top.e.(*ast.BinaryExpr); ok && (b.Op == op || b.Op == inverseOp) {
			stack = append(stack, operand{b.Left, top.inverse}, operand{b.Right, top.inverse != (b.Op == inverseOp)})
			continue
		}
		rest = append(rest, top)
	}
	for _, o := range slices.Backward(rest) {
		n.kids = append(n.kids, d.buildIn(o.e, root))
		n.minus = append(n.minus, o.inverse)
	}
}

// The keys of a node.
const (
	keySelf      = iota
	keyConjugate // of its conjugate expression
	keyConj      // of conj(node)
)

// setKeys sets the keys of a node, from those of its operands.
func (n *digitsNode) setKeys() {
	n.partCall = partFunction(n) // answer_digits_parts.go
	n.parts = n.partCall != ""
	for _, k := range n.kids {
		n.parts = n.parts || k.parts
	}
	switch n.partCall {
	case "re", "im", "arg": // real
		n.self = n.key(keySelf)
		n.conjugate, n.conj = n.self, n.self
	case "conj":
		// conj(u) is u where u is replaced by its conjugate, on a cut too
		u := n.kids[0]
		n.self, n.conjugate, n.conj = u.conj, u.self, u.self
	default:
		n.self = n.key(keySelf) // first: the key of conj(node) may be made from it
		n.conjugate, n.conj = n.key(keyConjugate), n.key(keyConj)
	}
}

func (n *digitsNode) key(kind int) digitsSigned {
	pick := func(k *digitsNode, kind int) digitsSigned {
		switch kind {
		case keyConjugate:
			return k.conjugate
		case keyConj:
			return k.conj
		}
		return k.self
	}
	of := func(kind int) digitsSigned {
		switch n.op {
		case digitsNumberOp:
			z := n.value.one
			if kind != keySelf {
				z = gaussianRat{z.re, new(big.Rat).Neg(z.im)}
			}
			minus := z.re.Sign() < 0 || z.re.Sign() == 0 && z.im.Sign() < 0
			if minus {
				z = gaussianRat{new(big.Rat).Neg(z.re), new(big.Rat).Neg(z.im)}
			}
			h := sha256.Sum256([]byte(z.re.RatString() + " " + z.im.RatString()))
			return digitsSigned{hashKey("number", h[:]), minus}
		case digitsSum:
			terms := make([]digitsSigned, len(n.kids))
			for i, k := range n.kids {
				terms[i] = pick(k, kind).times(n.minus[i])
			}
			if len(terms) == 1 {
				return terms[0]
			}
			order := func(minus bool) []byte {
				parts := make([][]byte, len(terms))
				for i, t := range terms {
					parts[i] = t.times(minus).bytes()
				}
				slices.SortFunc(parts, bytes.Compare)
				return bytes.Join(parts, nil)
			}
			plus, minus := order(false), order(true)
			negative := bytes.Compare(minus, plus) < 0
			if negative {
				plus = minus
			}
			h := sha256.Sum256(plus)
			return digitsSigned{hashKey("sum", h[:]), negative}
		case digitsProduct:
			parts := make([][]byte, len(n.kids))
			negative := false
			for i, k := range n.kids {
				s := pick(k, kind)
				negative = negative != s.minus
				role := byte(0)
				if n.minus[i] {
					role = 1
				}
				parts[i] = append(append([]byte{}, s.key[:]...), role)
			}
			slices.SortFunc(parts, bytes.Compare)
			h := sha256.Sum256(bytes.Join(parts, nil))
			return digitsSigned{hashKey("product", h[:]), negative}
		case digitsPower:
			base, exponent := pick(n.kids[0], kind), pick(n.kids[1], kind)
			negative := false
			if k := n.kids[1]; n.integerPower() {
				negative = base.minus && k.value.one.re.Num().Bit(0) == 1
				base.minus = false
			}
			return digitsSigned{hashKey("power", base.bytes(), exponent.bytes()), negative}
		case digitsRootNumber:
			index := n.number.index
			if kind != keySelf {
				index = n.number.conj
			}
			h := sha256.Sum256([]byte(rootNumber{poly: n.number.poly, index: index}.key()))
			return digitsSigned{hashKey("root number", h[:]), false}
		case digitsRoot:
			return digitsSigned{hashKey("root"), false} // read as real: see rootSum
		case digitsRootSum:
			return digitsSigned{hashKey("roots", []byte(fmt.Sprint(n.block))), false}
		case digitsCall, digitsList:
			var all []byte
			for _, k := range n.kids {
				all = append(all, pick(k, kind).bytes()...)
			}
			h := sha256.Sum256(all)
			return digitsSigned{hashKey("call "+n.name, h[:]), false}
		}
		return digitsSigned{hashKey(fmt.Sprint("constant ", int(n.op))), false}
	}
	if n.op == digitsRootSum && kind == keyConjugate {
		return digitsSigned{hashKey("conjugate roots", []byte(fmt.Sprint(n.block))), false}
	}
	if kind == keyConj {
		switch {
		case n.op == digitsPi, n.op == digitsE, n.op == digitsGamma, n.op == digitsCatalan, n.realCall():
			return n.self
		case n.op == digitsPower && !n.integerPower(), n.op == digitsRoot, n.op == digitsRootSum, n.op == digitsCall, n.op == digitsList:
			return digitsSigned{hashKey("conj", n.self.bytes()), false}
		}
	}
	return of(kind)
}

// integerPower reports a power whose exponent is written as an integer.
func (n *digitsNode) integerPower() bool {
	k := n.kids[1]
	return k.op == digitsNumberOp && k.value.one.im.Sign() == 0 && k.value.one.re.IsInt()
}

// value evaluates a node.
func (d *digitsRun) value(n *digitsNode) digitsNumber {
	if n.round == d.round && !n.inRoot {
		return n.v
	}
	n.v, n.safe = d.compute(n)
	n.round = d.round
	if n.safe && (!n.inRoot || d.rootValue.b.IsReal()) && n.self.key == n.conjugate.key && n.v.lin == nil {
		if n.self.minus == n.conjugate.minus {
			n.v.b.Im = ball.Int(0)
		} else {
			n.v.b.Re = ball.Int(0)
		}
	}
	if n.parts && !n.inRoot && n.self.key == n.conj.key && n.v.lin == nil {
		if n.self.minus == n.conj.minus {
			n.v.b.Im = ball.Int(0)
		} else {
			n.v.b.Re = ball.Int(0)
		}
	}
	return n.v
}

func (d *digitsRun) compute(n *digitsNode) (v digitsNumber, safe bool) {
	safe = true
	switch n.op {
	case digitsNumberOp:
		return d.exact(n.value), true
	case digitsPi:
		return d.exact(digitsLinear{gaussianInt(0, 0), gaussianInt(1, 0)}), true
	case digitsE:
		return inexact(ball.FromReal(d.c.E())), true
	case digitsGamma:
		return inexact(ball.FromReal(d.c.EulerGamma())), true
	case digitsCatalan:
		return inexact(ball.FromReal(d.c.Catalan())), true
	case digitsRoot:
		return d.rootValue, true
	case digitsRootNumber:
		return inexact(n.number.at(d.c)), true
	case digitsRootSum:
		return d.rootSum(d.blocks[n.block])
	case digitsList:
		fail(ball.Unsupported, "a list has no numeric value here")
	case digitsSum:
		v = d.integer(0)
		for i, k := range n.kids {
			if term := d.value(k); i == 0 && !n.minus[0] {
				v = term
			} else {
				v = d.add(v, term, n.minus[i])
			}
			safe = safe && k.safe
		}
		return v, safe
	case digitsProduct:
		v = d.integer(1)
		for i, k := range n.kids {
			factor := d.value(k)
			safe = safe && k.safe
			switch {
			case n.minus[i]:
				d.checkDivisor(k.e, factor.b)
				v = d.div(v, factor)
			case i == 0:
				v = factor
			default:
				v = d.mul(v, factor)
			}
		}
		return v, safe
	case digitsPower:
		return d.power(n)
	case digitsCall:
		return d.call(n)
	}
	fail(ball.Unsupported, "an expression without a numeric value")
	return v, false
}

// checkDivisor ends the evaluation where a divisor is 0 or may be 0.
func (d *digitsRun) checkDivisor(e ast.Expr, b ball.Complex) {
	if !b.HasZero() {
		return
	}
	text := "the divisor"
	if e != nil {
		text = shortText(e)
	}
	if b.IsZero() || d.isZero(e) {
		fail(ball.Undefined, "undefined: division by zero, %s is 0", text)
	}
	d.openDivisor = d.last
	fail(ball.Precision, "whether the divisor %s is 0 is not decided", text)
}

// ---- sums over roots ----

type digitsBlock struct {
	polynomial, coefficient, argument *digitsNode
	variable                          string
	poly                              ast.Expr
	round                             int
	roots                             []ball.Complex
	real                              bool // the polynomial has real coefficients
}

func (d *digitsRun) buildBlock(b numericRootSumBlock, put func(ast.Expr) ast.Expr) *digitsBlock {
	return &digitsBlock{
		variable:    b.zVar,
		poly:        put(b.rootPoly),
		coefficient: d.buildIn(put(b.coeff), b.zVar),
		argument:    d.buildIn(put(b.arg), b.zVar),
	}
}

// rootSum is the sum of coefficient*log(argument) over the roots. For a polynomial with real coefficients and a term
// that is real where the root is, the terms of two conjugate roots are conjugate, and their sum is real.
func (d *digitsRun) rootSum(b *digitsBlock) (digitsNumber, bool) {
	if b.round != d.round {
		coefficients := d.polynomial(b.poly, b.variable)
		for len(coefficients) > 1 {
			lead := coefficients[len(coefficients)-1]
			if !lead.b.HasZero() {
				break
			}
			if !lead.b.IsZero() && !d.isZero(lead.e) {
				fail(ball.Precision, "whether a leading coefficient of the polynomial of a sum over roots is 0 is not decided")
			}
			coefficients = coefficients[:len(coefficients)-1]
		}
		balls := make([]ball.Complex, len(coefficients))
		b.real = true
		for i, a := range coefficients {
			balls[i] = a.b
			b.real = b.real && a.b.IsReal()
		}
		if len(balls) < 2 {
			fail(ball.Undefined, "a sum over the roots of a constant")
		}
		b.roots, b.round = d.c.Roots(balls), d.round
	}
	paired := b.real && b.coefficient.self == b.coefficient.conjugate && b.argument.self == b.argument.conjugate
	outer := d.rootValue
	defer func() { d.rootValue = outer }()
	sum, safe := d.integer(0), true
	for i := 0; i < len(b.roots); i++ {
		d.rootValue = inexact(b.roots[i])
		coefficient := d.value(b.coefficient)
		argument := d.value(b.argument)
		if argument.b.IsZero() {
			fail(ball.Undefined, "log at zero")
		}
		term := inexact(d.c.Mul(coefficient.b, d.c.Log(argument.b)))
		onCut := argument.b.IsReal()
		if s, known := argument.b.Re.Sign(); known && s > 0 {
			onCut = false
		}
		termSafe := b.coefficient.safe && b.argument.safe && !onCut
		safe = safe && termSafe
		if s, _ := b.roots[i].Im.Sign(); paired && termSafe && s > 0 {
			term.b = d.c.Add(term.b, term.b)
			term.b.Im = ball.Int(0)
			i++ // the conjugate root
		}
		sum = d.add(sum, term, false)
	}
	return sum, safe && b.real
}

type digitsCoefficient struct {
	e ast.Expr
	b ball.Complex
}

// polynomial reads the coefficients of a polynomial in the variable.
func (d *digitsRun) polynomial(e ast.Expr, variable string) []digitsCoefficient {
	const maxDegree = 200
	constant := func(e ast.Expr) digitsCoefficient { return digitsCoefficient{e, d.value(d.build(e)).b} }
	product := func(a, b []digitsCoefficient) []digitsCoefficient {
		if len(a)+len(b) > maxDegree+2 {
			fail(ball.Unsupported, "the polynomial of a sum over roots has a degree above %d", maxDegree)
		}
		out := make([]digitsCoefficient, len(a)+len(b)-1)
		for i, x := range a {
			for j, y := range b {
				t := digitsCoefficient{ast.NewMul(x.e, y.e), d.c.Mul(x.b, y.b)}
				if o := &out[i+j]; o.e == nil {
					*o = t
				} else {
					*o = digitsCoefficient{ast.NewAdd(o.e, t.e), d.c.Add(o.b, t.b)}
				}
			}
		}
		return out
	}
	zero := digitsCoefficient{ast.NewNumberLiteral(nil), ball.FromInt(0)}
	one := digitsCoefficient{ast.NewNumberLiteral(big.NewRat(1, 1)), ball.FromInt(1)}
	var read func(e ast.Expr) []digitsCoefficient
	read = func(e ast.Expr) []digitsCoefficient {
		if !exprMentionsSymbol(e, variable) {
			return []digitsCoefficient{constant(e)}
		}
		switch x := e.(type) {
		case *ast.Symbol:
			return []digitsCoefficient{zero, one}
		case *ast.UnaryExpr:
			u := read(x.Expr)
			if x.Op == ast.UnaryMinus {
				return product(u, []digitsCoefficient{constant(ast.NewNumberLiteral(big.NewRat(-1, 1)))})
			}
			return u
		case *ast.BinaryExpr:
			switch x.Op {
			case ast.BinaryAdd, ast.BinarySub:
				l, r := read(x.Left), read(x.Right)
				out := make([]digitsCoefficient, max(len(l), len(r)))
				for i := range out {
					a, b := zero, zero
					if i < len(l) {
						a = l[i]
					}
					if i < len(r) {
						b = r[i]
					}
					if x.Op == ast.BinaryAdd {
						out[i] = digitsCoefficient{ast.NewAdd(a.e, b.e), d.c.Add(a.b, b.b)}
					} else {
						out[i] = digitsCoefficient{ast.NewSub(a.e, b.e), d.c.Sub(a.b, b.b)}
					}
				}
				return out
			case ast.BinaryMul:
				return product(read(x.Left), read(x.Right))
			case ast.BinaryDiv:
				if !exprMentionsSymbol(x.Right, variable) {
					by := constant(x.Right)
					d.checkDivisor(by.e, by.b)
					l := read(x.Left)
					for i := range l {
						l[i] = digitsCoefficient{&ast.BinaryExpr{Op: ast.BinaryDiv, Left: l[i].e, Right: by.e}, d.c.Div(l[i].b, by.b)}
					}
					return l
				}
			case ast.BinaryPow:
				if n, ok := omegaIntegerLiteral(x.Right); ok && n >= 0 && n <= maxDegree {
					base, out := read(x.Left), []digitsCoefficient{one}
					for range n {
						out = product(out, base)
					}
					return out
				}
			}
		}
		fail(ball.Unsupported, "the condition of a sum over roots is not a polynomial")
		return nil
	}
	return read(e)
}
