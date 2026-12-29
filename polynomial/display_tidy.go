package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Display form of the answers that the command-line subcommands and the REPL print
// (Ferratica-3s89r). Some string APIs assemble their text from pieces, so diff printed
// 2*x^1*sin(x)+x^2*cos(x), ilaplace printed sin(1*t) and apart printed 1/(2*(x - 1)) + -1/(2*(x + 1)).
// TidyDisplayString reprints such text in the form that expand, simplify and integrate print: sums
// spaced, products, quotients and powers not, and a rational coefficient first.
//
// It is for terminal output only. The string APIs keep their text, because the integrator, dsolve
// and the Z-transform read it back (ApartString, DiffExprString, InverseLaplaceString).
//
// formatExpr, the integrator's printer, cannot be used for this: it prints -3*x as (-3)*x and
// -(3*x) as -((3*x)), and changing it would change the text of every integration answer.

// Precedence contexts of the display printer, from loosest to tightest. A node is parenthesised
// when its context binds at least as tightly as its own operator.
const (
	tidyCtxLowest   = iota // top level and function arguments
	tidyCtxAdd             // the left operand of + or -
	tidyCtxSubRight        // the right operand of + or -: sums and negations need parentheses
	tidyCtxMul             // the left operand of * or /, and a negated term
	tidyCtxDivRight        // the right operand of * or /: products and quotients need parentheses too
	tidyCtxPow             // the base or the exponent of ^
)

// TidyDisplayString returns text reprinted in display form. It returns text unchanged when text
// does not parse, holds a power of a number past the display bounds (tidyMaxNumericExponent), holds
// a node the printer does not know, or the reprinted text does not read back to the same display
// tree.
//
// Every rewrite is an exact identity of the integrator's field arithmetic, so the result has the
// value of text wherever text is defined:
//   - the neutral elements and exact power identities of tidyExactDisplayAST (1*u, u^1, 0 + u, ...);
//   - the numeric factors of a product or quotient multiplied into one rational coefficient,
//     written first (-a*3*x^2 becomes -3*a*x^2, 2*(1/2)*t^2 becomes t^2);
//   - the factors of a product of quotients put over one denominator (exp(2*x)*(1/x) becomes
//     exp(2*x)/x, a/b/c becomes a/(b*c));
//   - a negative term folded into the sum it stands in (a + -b becomes a - b, a - -b becomes a + b),
//     and a + (b + c) written a + b + c.
//
// No factor cancels (x/x stays), no sum is reordered and no function is rewritten.
func TidyDisplayString(text string) string {
	if isNonElementaryOutputString(text) {
		return text // "Non-elementary integral" parses as a difference of symbols
	}
	parsed, errs := parser.Parse(strings.TrimSpace(text))
	if len(errs) > 0 || parsed == nil {
		return text
	}
	if _, kind := tidyNumericValue(parsed); kind == tidyNumericLarge {
		return text // a number past the display bounds (tidyMaxNumericExponent)
	}
	tidy := tidyDisplayAST(parsed)
	var b strings.Builder
	if !writeTidyDisplay(&b, tidy, tidyCtxLowest) {
		return text
	}
	out := b.String()
	// The rewrites are exact by construction; reading the text back checks the printer, which must
	// write the tree it was given (up to the parser's own forms, such as -3 for a literal -3).
	back, errs := parser.Parse(out)
	if len(errs) > 0 || back == nil || !tidyDisplayEqual(tidyDisplayAST(back), tidy) {
		return text
	}
	return out
}

// Bounds on the numbers the display pass evaluates. evalNumericRationalConstant, which
// tidyExactDisplayAST calls on power exponents, sqrt arguments and divisors, multiplies an integer
// power out one factor at a time and evaluates both operands of a node before it looks at either,
// so the derivative of x/(1^1000000000), which holds 1^1000000000, took a billion multiplications
// to display (Codex review of PR 486). They bound display work only: text holding a larger power of
// a number is printed as computed.
const (
	tidyMaxNumericExponent = 1 << 12 // largest |n| in a power of a number
	tidyMaxNumericBits     = 1 << 14 // largest numerator or denominator such a power may have
)

// tidyNumericKind is what tidyNumericValue found.
type tidyNumericKind int

const (
	tidyNotNumeric   tidyNumericKind = iota // a symbol, a call, a complex literal or a division by 0
	tidyNumericSmall                        // a rational number, every power in it within the bounds
	tidyNumericLarge                        // a power of a number past the bounds somewhere inside
)

// tidyNumericValue evaluates e as evalNumericRationalConstant does, with the power bounds above.
// It visits every node once, call arguments included, and reports tidyNumericLarge when a power
// anywhere in e is past the bounds, since the shared evaluator may be called on any subtree.
func tidyNumericValue(e ast.Expr) (*big.Rat, tidyNumericKind) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil {
			return n.Value, tidyNumericSmall
		}
	case *ast.CallExpr:
		if n == nil {
			break
		}
		for _, a := range n.Args {
			if _, kind := tidyNumericValue(a); kind == tidyNumericLarge {
				return nil, tidyNumericLarge
			}
		}
	case *ast.UnaryExpr:
		if n == nil {
			break
		}
		v, kind := tidyNumericValue(n.Expr)
		if kind != tidyNumericSmall {
			return nil, kind
		}
		switch n.Op {
		case ast.UnaryPlus:
			return v, kind
		case ast.UnaryMinus:
			return new(big.Rat).Neg(v), kind
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		l, lk := tidyNumericValue(n.Left)
		r, rk := tidyNumericValue(n.Right)
		if lk == tidyNumericLarge || rk == tidyNumericLarge {
			return nil, tidyNumericLarge
		}
		if lk == tidyNumericSmall && rk == tidyNumericSmall {
			return tidyNumericBinary(n.Op, l, r)
		}
	}
	return nil, tidyNotNumeric
}

func tidyNumericBinary(op ast.BinaryOp, l, r *big.Rat) (*big.Rat, tidyNumericKind) {
	switch op {
	case ast.BinaryAdd:
		return new(big.Rat).Add(l, r), tidyNumericSmall
	case ast.BinarySub:
		return new(big.Rat).Sub(l, r), tidyNumericSmall
	case ast.BinaryMul:
		return new(big.Rat).Mul(l, r), tidyNumericSmall
	case ast.BinaryDiv:
		if r.Sign() != 0 {
			return new(big.Rat).Quo(l, r), tidyNumericSmall
		}
	case ast.BinaryPow:
		return tidyNumericPower(l, r)
	}
	return nil, tidyNotNumeric
}

// tidyNumericPower is base^exp for an integer exp, the only powers evalNumericRationalConstant
// evaluates; it declines the others at once, and so does this.
func tidyNumericPower(base, exp *big.Rat) (*big.Rat, tidyNumericKind) {
	if !exp.IsInt() || !exp.Num().IsInt64() {
		return nil, tidyNotNumeric
	}
	n := exp.Num().Int64()
	if n < 0 && base.Sign() == 0 {
		return nil, tidyNotNumeric
	}
	if n > tidyMaxNumericExponent || n < -tidyMaxNumericExponent {
		return nil, tidyNumericLarge
	}
	abs := n
	if abs < 0 {
		abs = -abs
	}
	size := max(base.Num().BitLen(), base.Denom().BitLen())
	if int64(size)*abs > tidyMaxNumericBits {
		return nil, tidyNumericLarge
	}
	e := big.NewInt(abs)
	out := new(big.Rat).SetFrac(new(big.Int).Exp(base.Num(), e, nil), new(big.Int).Exp(base.Denom(), e, nil))
	if n < 0 {
		out.Inv(out)
	}
	return out, tidyNumericSmall
}

// tidyDisplayAST is the tree that TidyDisplayString prints for e.
func tidyDisplayAST(e ast.Expr) ast.Expr {
	return tidyDisplayNode(tidyExactDisplayAST(e))
}

func tidyDisplayNode(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil && n.Value.Sign() < 0 {
			return negateExpr(ast.NewNumberLiteral(new(big.Rat).Neg(n.Value)))
		}
	case *ast.UnaryExpr:
		if n == nil {
			return e
		}
		switch n.Op {
		case ast.UnaryMinus:
			return tidyDisplayProduct(e)
		case ast.UnaryPlus:
			return tidyDisplayNode(n.Expr)
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: tidyDisplayNode(n.Expr)}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return e
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = tidyDisplayNode(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n == nil {
			return e
		}
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			return tidyDisplayProduct(e)
		case ast.BinaryAdd, ast.BinarySub:
			return tidySum(n.Op, tidyDisplayNode(n.Left), tidyDisplayNode(n.Right))
		}
		return &ast.BinaryExpr{Op: n.Op, Left: tidyDisplayNode(n.Left), Right: tidyDisplayNode(n.Right)}
	}
	return e
}

// tidySum builds left op right from tidied operands: a + -b becomes a - b and a - -b becomes a + b,
// and a + (b ± c) becomes (a + b) ± c, so that the sum prints without parentheses. A subtracted
// sum, a - (b + c), stays as written.
func tidySum(op ast.BinaryOp, left, right ast.Expr) ast.Expr {
	if neg, ok := right.(*ast.UnaryExpr); ok && neg.Op == ast.UnaryMinus {
		flipped := ast.BinarySub
		if op == ast.BinarySub {
			flipped = ast.BinaryAdd
		}
		return tidySum(flipped, left, neg.Expr)
	}
	if r, ok := right.(*ast.BinaryExpr); ok && op == ast.BinaryAdd && (r.Op == ast.BinaryAdd || r.Op == ast.BinarySub) {
		return tidySum(r.Op, tidySum(ast.BinaryAdd, left, r.Left), r.Right)
	}
	return &ast.BinaryExpr{Op: op, Left: left, Right: right}
}

// tidyProduct is a product written coef * num[0] * num[1] * ... / (den[0] * den[1] * ...).
type tidyProduct struct {
	coef     *big.Rat
	num, den []ast.Expr
}

// tidyDisplayProduct gathers the product, quotient or negation e into one tidyProduct and builds
// it back. A literal 0 in a denominator leaves e as written, children tidied.
func tidyDisplayProduct(e ast.Expr) ast.Expr {
	p := &tidyProduct{coef: big.NewRat(1, 1)}
	if !p.collect(e, false) {
		return tidyDisplayChildren(e)
	}
	return p.build()
}

// collect multiplies e into p, or divides p by it when inDen. It reports false for a division by a
// literal zero.
func (p *tidyProduct) collect(e ast.Expr, inDen bool) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil {
			return p.scale(n.Value, inDen)
		}
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			p.coef.Neg(p.coef)
			return p.collect(n.Expr, inDen)
		}
		if n != nil && n.Op == ast.UnaryPlus {
			return p.collect(n.Expr, inDen)
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryMul {
			return p.collect(n.Left, inDen) && p.collect(n.Right, inDen)
		}
		if n != nil && n.Op == ast.BinaryDiv {
			// a/(b/c) = a*c/b, as tidyExactDisplayAST rewrites it; with c = 0 it stays as written.
			if c, kind := tidyNumericValue(n.Right); kind == tidyNumericSmall && c.Sign() == 0 {
				return false
			}
			return p.collect(n.Left, inDen) && p.collect(n.Right, !inDen)
		}
	}
	f := tidyDisplayNode(e)
	if inDen {
		p.den = append(p.den, f)
	} else {
		p.num = append(p.num, f)
	}
	return true
}

func (p *tidyProduct) scale(v *big.Rat, inDen bool) bool {
	if !inDen {
		p.coef.Mul(p.coef, v)
		return true
	}
	if v.Sign() == 0 {
		return false
	}
	p.coef.Quo(p.coef, v)
	return true
}

// build writes the product as [-](c*num...) with c = |coef| when there is no denominator, and as
// [-](p*num...)/(q*den...) with |coef| = p/q otherwise; a coefficient 1 is left out.
func (p *tidyProduct) build() ast.Expr {
	if p.coef.Sign() == 0 {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	mag := new(big.Rat).Abs(p.coef)
	var out ast.Expr
	if len(p.den) == 0 {
		factors := p.num
		if mag.Cmp(big.NewRat(1, 1)) != 0 || len(factors) == 0 {
			factors = append([]ast.Expr{ast.NewNumberLiteral(mag)}, factors...)
		}
		out = tidyMulAll(factors)
	} else {
		num, den := p.num, p.den
		if !mag.Num().IsInt64() || mag.Num().Int64() != 1 || len(num) == 0 {
			num = append([]ast.Expr{ast.NewNumberLiteral(new(big.Rat).SetInt(mag.Num()))}, num...)
		}
		if !mag.IsInt() {
			den = append([]ast.Expr{ast.NewNumberLiteral(new(big.Rat).SetInt(mag.Denom()))}, den...)
		}
		out = &ast.BinaryExpr{Op: ast.BinaryDiv, Left: tidyMulAll(num), Right: tidyMulAll(den)}
	}
	if p.coef.Sign() < 0 {
		return negateExpr(out)
	}
	return out
}

func tidyMulAll(factors []ast.Expr) ast.Expr {
	out := factors[0]
	for _, f := range factors[1:] {
		out = &ast.BinaryExpr{Op: ast.BinaryMul, Left: out, Right: f}
	}
	return out
}

// tidyDisplayChildren tidies the children of e and keeps e's own node.
func tidyDisplayChildren(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: tidyDisplayNode(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: tidyDisplayNode(n.Left), Right: tidyDisplayNode(n.Right)}
	}
	return e
}

func negateExpr(e ast.Expr) ast.Expr {
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
}

// writeTidyDisplay prints e in context ctx. It reports false for a node it does not know.
func writeTidyDisplay(b *strings.Builder, e ast.Expr, ctx int) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return false
		}
		text := n.Value.RatString()
		// A negative number reads as a negation and a fraction as a quotient; the coefficient of a
		// product is parenthesised, as the integrator prints it: (1/2)*x.
		wrap := (n.Value.Sign() < 0 && ctx >= tidyCtxSubRight) || (!n.Value.IsInt() && ctx >= tidyCtxMul)
		tidyWriteWrapped(b, wrap, func() bool { b.WriteString(text); return true })
		return true
	case *ast.Symbol:
		if n == nil || n.Name == "" {
			return false
		}
		b.WriteString(n.Name)
		return true
	case *ast.ComplexLiteral:
		if n == nil {
			return false
		}
		b.WriteString(formatComplexLiteralP(n, tidyCtxFormatPrec(ctx)))
		return true
	case *ast.UnaryExpr:
		if n == nil || n.Op != ast.UnaryMinus {
			return false
		}
		return tidyWriteWrapped(b, ctx >= tidyCtxSubRight, func() bool {
			b.WriteByte('-')
			// -1/2, not -(1/2): the parser reads both as the number.
			if lit, ok := n.Expr.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil && lit.Value.Sign() > 0 {
				b.WriteString(lit.Value.RatString())
				return true
			}
			return writeTidyDisplay(b, n.Expr, tidyCtxMul)
		})
	case *ast.CallExpr:
		return writeTidyCall(b, n)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		return writeTidyBinary(b, n, ctx)
	}
	return false
}

func writeTidyBinary(b *strings.Builder, n *ast.BinaryExpr, ctx int) bool {
	// The parser groups +, -, * and / to the left, so a right operand with the same precedence is
	// parenthesised; tidySum and tidyProduct build their trees left-deep, so that is rare.
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		op := " + "
		if n.Op == ast.BinarySub {
			op = " - "
		}
		return tidyWriteWrapped(b, ctx >= tidyCtxSubRight, func() bool {
			if !writeTidyDisplay(b, n.Left, tidyCtxAdd) {
				return false
			}
			b.WriteString(op)
			return writeTidyDisplay(b, n.Right, tidyCtxSubRight)
		})
	case ast.BinaryMul, ast.BinaryDiv:
		op := "*"
		if n.Op == ast.BinaryDiv {
			op = "/"
		}
		return tidyWriteWrapped(b, ctx >= tidyCtxDivRight, func() bool {
			if !writeTidyDisplay(b, n.Left, tidyCtxMul) {
				return false
			}
			b.WriteString(op)
			return writeTidyDisplay(b, n.Right, tidyCtxDivRight)
		})
	case ast.BinaryPow:
		// As formatExprP: a compound base, and an exponent other than a symbol, a call or a
		// nonnegative integer, are parenthesised. The parser reads a^b^c as a^(b^c).
		_, baseCompound := n.Left.(*ast.BinaryExpr)
		if _, neg := n.Left.(*ast.UnaryExpr); neg {
			baseCompound = true
		}
		if !tidyWriteWrapped(b, baseCompound, func() bool {
			return writeTidyDisplay(b, n.Left, tidyBaseCtx(baseCompound))
		}) {
			return false
		}
		b.WriteByte('^')
		bare := false
		switch v := n.Right.(type) {
		case *ast.Symbol, *ast.CallExpr:
			bare = true
		case *ast.NumberLiteral:
			bare = v.Value != nil && v.Value.IsInt() && v.Value.Sign() >= 0
		case *ast.ComplexLiteral:
			bare = v != nil && formatComplexLiteralP(v, fmtPrecAtom) == "i"
		}
		return tidyWriteWrapped(b, !bare, func() bool {
			return writeTidyDisplay(b, n.Right, tidyBaseCtx(!bare))
		})
	}
	return false
}

// tidyBaseCtx is the context of a base or an exponent: inside its own parentheses it is printed as
// at the top level.
func tidyBaseCtx(wrapped bool) int {
	if wrapped {
		return tidyCtxLowest
	}
	return tidyCtxPow
}

func writeTidyCall(b *strings.Builder, n *ast.CallExpr) bool {
	if n == nil || n.Callee == nil {
		return false
	}
	if ast.IsRootNumber(n) {
		b.WriteString(ast.Format(n)) // RootOf(x^5-x-1, 0), written in one way everywhere
		return true
	}
	writeArgs := func(args []ast.Expr) bool {
		for i, a := range args {
			if i > 0 {
				b.WriteString(", ")
			}
			if !writeTidyDisplay(b, a, tidyCtxLowest) {
				return false
			}
		}
		return true
	}
	if ast.IsDerivativeCall(n) {
		// Derivative(1, 0)(f)(x, y): the orders, the function and its arguments.
		orders, f, at := ast.DerivativeParts(n)
		b.WriteString(ast.DerivativeHead)
		for _, group := range [][]ast.Expr{orders, {f}, at} {
			b.WriteByte('(')
			if !writeArgs(group) {
				return false
			}
			b.WriteByte(')')
		}
		return true
	}
	if ast.IsListCall(n) {
		b.WriteByte('[')
		ok := writeArgs(n.Args)
		b.WriteByte(']')
		return ok
	}
	b.WriteString(n.Callee.Name)
	b.WriteByte('(')
	ok := writeArgs(n.Args)
	b.WriteByte(')')
	return ok
}

func tidyWriteWrapped(b *strings.Builder, wrap bool, write func() bool) bool {
	if wrap {
		b.WriteByte('(')
	}
	ok := write()
	if wrap {
		b.WriteByte(')')
	}
	return ok
}

// tidyCtxFormatPrec maps a display context to the formatExprP precedence that
// formatComplexLiteralP expects.
func tidyCtxFormatPrec(ctx int) int {
	switch ctx {
	case tidyCtxLowest:
		return fmtPrecLowest
	case tidyCtxAdd:
		return fmtPrecAdd
	case tidyCtxSubRight, tidyCtxMul:
		return fmtPrecMul
	case tidyCtxDivRight:
		return fmtPrecPow
	}
	return fmtPrecAtom
}

// tidyDisplayEqual reports whether a and b are the same tree.
func tidyDisplayEqual(a, b ast.Expr) bool {
	switch x := a.(type) {
	case *ast.ComplexLiteral:
		y, ok := b.(*ast.ComplexLiteral)
		return ok && x != nil && y != nil && x.Real != nil && y.Real != nil && x.Imag != nil && y.Imag != nil &&
			x.Real.Cmp(y.Real) == 0 && x.Imag.Cmp(y.Imag) == 0
	case *ast.UnaryExpr:
		y, ok := b.(*ast.UnaryExpr)
		return ok && x != nil && y != nil && x.Op == y.Op && tidyDisplayEqual(x.Expr, y.Expr)
	case *ast.BinaryExpr:
		y, ok := b.(*ast.BinaryExpr)
		return ok && x != nil && y != nil && x.Op == y.Op &&
			tidyDisplayEqual(x.Left, y.Left) && tidyDisplayEqual(x.Right, y.Right)
	case *ast.CallExpr:
		y, ok := b.(*ast.CallExpr)
		if !ok || x == nil || y == nil || x.Callee == nil || y.Callee == nil ||
			x.Callee.Name != y.Callee.Name || len(x.Args) != len(y.Args) {
			return false
		}
		for i := range x.Args {
			if !tidyDisplayEqual(x.Args[i], y.Args[i]) {
				return false
			}
		}
		return true
	}
	return standaloneExprEqual(a, b)
}
