package parser

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/lexer"
)

const (
	precLowest = iota
	precSum
	precProduct
	precPrefix
	precPower
	precCall
)

var precedences = map[lexer.Type]int{
	lexer.Plus:   precSum,
	lexer.Minus:  precSum,
	lexer.Star:   precProduct,
	lexer.Slash:  precProduct,
	lexer.Caret:  precPower,
	lexer.LParen: precCall,
}

const complexFloatPrec = 128

// ParseError captures a parser failure at a specific span.
type ParseError struct {
	Message string
	Span    lexer.Span
}

func (e ParseError) Error() string {
	return e.Message
}

// Parser implements a Pratt parser producing AST expressions.
type Parser struct {
	scan *lexer.Scanner
	cur  lexer.Token
	peek lexer.Token
	errs []ParseError
	// inCondition: a condition is being read (conditions.go), where the words and and or join its
	// parts and are not symbols.
	inCondition bool
	// program: an expression of the shell's language is being read (program.go).
	program bool
}

// New creates a parser for the provided source text.
func New(src string) *Parser {
	return start(&Parser{scan: lexer.NewScanner(src)})
}

func start(p *Parser) *Parser {
	scan := p.scan
	p.peek = scan.Next()
	p.nextToken()
	return p
}

// Parse consumes the entire input and returns the resulting expression and any errors.
func Parse(src string) (ast.Expr, []ParseError) {
	return New(src).parseAll((*Parser).parseLowest)
}

func (p *Parser) parseLowest() ast.Expr { return p.parseExpr(precLowest) }

// parseAll reads the entire input.
func (p *Parser) parseAll(read func(*Parser) ast.Expr) (ast.Expr, []ParseError) {
	expr := read(p)
	if expr == nil {
		return nil, p.errs
	}
	if p.peek.Type != lexer.EOF {
		p.addUnexpected(fmt.Sprintf("unexpected token %s after expression", p.peek.Type))
	}
	if len(p.errs) > 0 {
		return nil, p.errs
	}
	return expr, nil
}

func (p *Parser) parseExpr(precedence int) ast.Expr {
	if p.cur.Type == lexer.EOF {
		p.addError(p.cur.Span, "unexpected EOF")
		return nil
	}

	left := p.parsePrefix()
	if left == nil {
		return nil
	}

	for p.peek.Type != lexer.EOF && !p.peekConnective() {
		// n! binds like a call: -3! is -(3!), 2^3! is 2^(3!) and 2x! is 2*(x!).
		if p.peek.Type == lexer.Bang {
			p.nextToken()
			if p.peek.Type == lexer.Bang {
				p.addError(p.peek.Span, "n!! is read neither as a double factorial nor as (n!)!: write the one that is meant")
				return nil
			}
			left = ast.NewCall("factorial", left)
			continue
		}

		// list[n] is an entry of a list. The brackets follow a list, a call or parentheses.
		if p.peek.Type == lexer.LBracket && p.mayHaveEntries(left) {
			if left = p.parseEntry(left); left == nil {
				return nil
			}
			continue
		}

		if sym, ok := left.(*ast.Symbol); ok && p.peek.Type == lexer.LParen && precedence < precCall {
			p.nextToken()
			call := p.parseCallExpression(sym)
			if call == nil {
				return nil
			}
			left = call
			continue
		}

		// Derivative(n)(f)(u), Mathematica's f^(n)(u) as RUBI prints it, is one call with three arguments
		// (ast.IsDerivativeCall), and so is Derivative(1, 0)(f)(u, v).
		if call, ok := left.(*ast.CallExpr); ok && ast.IsDerivativeHead(call) && p.peek.Type == lexer.LParen && precedence < precCall {
			chained := p.parseDerivativeChain(call)
			if chained == nil {
				return nil
			}
			left = chained
			continue
		}

		if precedence < precProduct && shouldImplicitMultiply(left, p.peek.Type) {
			p.nextToken()
			right := p.parseExpr(precProduct)
			if right == nil {
				return nil
			}
			left = &ast.BinaryExpr{Op: ast.BinaryMul, Left: left, Right: right}
			continue
		}

		nextPrec := p.peekPrecedence()
		if precedence >= nextPrec {
			break
		}

		p.nextToken()
		infix := p.parseInfixExpression(left)
		if infix == nil {
			return nil
		}
		left = infix
	}

	return left
}

func (p *Parser) parsePrefix() ast.Expr {
	switch p.cur.Type {
	case lexer.Ident:
		if p.inCondition && connectiveHead(p.cur) != "" {
			p.addError(p.cur.Span, fmt.Sprintf("expected an expression, got the word %s", p.cur.Lexeme))
			return nil
		}
		if strings.EqualFold(p.cur.Lexeme, "i") {
			return newComplexFromFloats(newFloatZero(), newFloatOne())
		}
		return &ast.Symbol{Name: p.cur.Lexeme}
	case lexer.Number:
		return p.parseNumberLiteral()
	case lexer.Imag:
		return p.parseImagLiteral()
	case lexer.Minus, lexer.Plus:
		return p.parsePrefixExpression()
	case lexer.LParen:
		return p.parseGroupedExpression()
	case lexer.LBracket:
		return p.parseListLiteral()
	case lexer.Percent:
		if p.peek.Type == lexer.Ident || p.peek.Type == lexer.Number {
			p.addError(p.peek.Span, "% stands for the last result: write % * "+p.peek.Lexeme+" for a product")
			return nil
		}
		return &ast.Symbol{Name: LastResult}
	default:
		p.addError(p.cur.Span, fmt.Sprintf("unexpected token %s", p.cur.Type))
		return nil
	}
}

func (p *Parser) parseNumberLiteral() ast.Expr {
	lit := p.cur.Lexeme
	if strings.HasPrefix(lit, ".") {
		lit = "0" + lit
	}

	rat, ok := p.exactDecimal(lit)
	if !ok {
		return nil
	}
	return ast.NewNumberLiteral(rat)
}

// maxExponent bounds the exponent of a number such as 1e-7: it is kept as an exact fraction, with all its digits.
const maxExponent = 1000000

// exactDecimal reads a decimal number exactly, and records the error when it is none.
func (p *Parser) exactDecimal(lit string) (*big.Rat, bool) {
	if _, exponent, ok := strings.Cut(lit, "e"); ok {
		if n, err := strconv.Atoi(exponent); err != nil || n > maxExponent || n < -maxExponent {
			p.addError(p.cur.Span, fmt.Sprintf("the exponent of %s is beyond %d", p.cur.Lexeme, maxExponent))
			return nil, false
		}
	}
	rat, ok := new(big.Rat).SetString(lit)
	if !ok {
		p.addError(p.cur.Span, fmt.Sprintf("invalid number literal %q", p.cur.Lexeme))
	}
	return rat, ok
}

// parseImagLiteral builds the AST for a number followed by the imaginary unit.
//
// The mantissa is parsed EXACTLY as a big.Rat, the same way parseNumberLiteral
// parses a real, so that "0.1i" means exactly (1/10)*i. Parsing it as a binary
// float made 0.1i the nearest 128-bit float to 1/10, and the field builder then
// read that float back as the rational 272225893536750770770699685945414569165/
// 5444517870735015415413993718908291383296 (Ferratica-qxe4a).
//
// An ast.ComplexLiteral can only hold big.Float components, so it is used only
// when the mantissa is exactly representable there (3i, 2.5i, 0.5i: dyadic
// rationals of at most complexFloatPrec bits). Otherwise the result is the same
// tree the user would get by writing "0.1*i": the exact NumberLiteral times the
// ComplexLiteral i, which every downstream consumer already handles.
func (p *Parser) parseImagLiteral() ast.Expr {
	lex := strings.TrimSuffix(strings.ToLower(p.cur.Lexeme), "i")
	switch lex {
	case "", "+":
		lex = "1"
	case "-":
		lex = "-1"
	}
	if strings.HasPrefix(lex, ".") {
		lex = "0" + lex
	}
	rat, ok := p.exactDecimal(lex)
	if !ok {
		return nil
	}
	if imag, exact := exactComplexFloat(rat); exact {
		return newComplexFromFloats(newFloatZero(), imag)
	}
	return &ast.BinaryExpr{
		Op:    ast.BinaryMul,
		Left:  ast.NewNumberLiteral(rat),
		Right: newComplexFromFloats(newFloatZero(), newFloatOne()),
	}
}

// exactComplexFloat converts r to a complexFloatPrec-bit big.Float and reports
// whether that float equals r exactly. A false result means the float would
// silently stand for a nearby but different rational (e.g. 1/10).
func exactComplexFloat(r *big.Rat) (*big.Float, bool) {
	f := newFloatZero()
	f.SetRat(r)
	back, _ := f.Rat(nil)
	return f, back != nil && back.Cmp(r) == 0
}

func (p *Parser) parsePrefixExpression() ast.Expr {
	op := ast.UnaryPlus
	if p.cur.Type == lexer.Minus {
		op = ast.UnaryMinus
	}

	p.nextToken()
	right := p.parseExpr(precPrefix)
	if right == nil {
		return nil
	}

	return &ast.UnaryExpr{Op: op, Expr: right}
}

func (p *Parser) parseGroupedExpression() ast.Expr {
	p.nextToken()
	expr := p.parseExpr(precLowest)
	if expr == nil {
		return nil
	}
	if !p.expectPeek(lexer.RParen) {
		return nil
	}
	return expr
}

// mayHaveEntries reports whether [n] after left is an entry of it: left ends with a bracket. A name with square brackets, sin[x],
// stays an error.
func (p *Parser) mayHaveEntries(left ast.Expr) bool {
	if _, name := left.(*ast.Symbol); name && p.program {
		return true // the name of a list
	}
	return p.cur.Type == lexer.RBracket || p.cur.Type == lexer.RParen
}

// parseEntry reads [n] after a list.
func (p *Parser) parseEntry(list ast.Expr) ast.Expr {
	p.nextToken()
	p.nextToken()
	index := p.parseExpr(precLowest)
	if index == nil || !p.expectPeek(lexer.RBracket) {
		return nil
	}
	return ast.NewCall(ast.ItemHead, list, index)
}

// parseListLiteral reads [a, b, ...] as the call List(a, b, ...) (ast.ListHead): the parameter lists of
// HypergeometricPFQ([a...], [b...], z). An empty list is List().
func (p *Parser) parseListLiteral() ast.Expr {
	head := &ast.Symbol{Name: ast.ListHead}
	if p.peek.Type == lexer.RBracket {
		p.nextToken()
		return &ast.CallExpr{Callee: head}
	}
	args := []ast.Expr{}
	for {
		p.nextToken()
		arg := p.parseExpr(precLowest)
		if arg == nil {
			return nil
		}
		args = append(args, arg)
		if p.peek.Type != lexer.Comma {
			break
		}
		p.nextToken()
	}
	if !p.expectPeek(lexer.RBracket) {
		return nil
	}
	return &ast.CallExpr{Callee: head, Args: args}
}

func (p *Parser) parseCallExpression(callee *ast.Symbol) ast.Expr {
	if strings.EqualFold(callee.Name, ast.PiecewiseHead) {
		return p.parsePiecewise()
	}
	if strings.EqualFold(callee.Name, "if") && (p.program || p.firstArgumentCompares()) {
		return p.parseIf()
	}
	if p.peek.Type == lexer.RParen {
		p.nextToken()
		return &ast.CallExpr{Callee: callee}
	}

	args := []ast.Expr{}
	p.nextToken()
	arg := p.parseArgument()
	if arg == nil {
		return nil
	}
	args = append(args, arg)

	for p.peek.Type == lexer.Comma {
		p.nextToken()
		p.nextToken()
		arg := p.parseArgument()
		if arg == nil {
			return nil
		}
		args = append(args, arg)
	}

	if !p.expectPeek(lexer.RParen) {
		return nil
	}

	call := &ast.CallExpr{Callee: callee, Args: args}
	if number, ok := ast.ReadRootNumber(call); ok {
		return number // RootOf(x^5-x-1, 0): the symbol of the polynomial is bound
	}
	return call
}

// parseDerivativeChain reads (f)(u) after Derivative(n), and (f)(u1, ..., uk) after
// Derivative(n1, ..., nk): one argument for each order.
func (p *Parser) parseDerivativeChain(head *ast.CallExpr) ast.Expr {
	f := p.parseDerivativeGroup(1)
	if f == nil {
		return nil
	}
	at := p.parseDerivativeGroup(len(head.Args))
	if at == nil {
		return nil
	}
	return ast.NewDerivativeCall(head.Args, f[0], at)
}

// parseDerivativeGroup reads a parenthesised group of n expressions.
func (p *Parser) parseDerivativeGroup(n int) []ast.Expr {
	if !p.expectPeek(lexer.LParen) {
		return nil
	}
	group := make([]ast.Expr, 0, n)
	for i := 0; i < n; i++ {
		if i > 0 && !p.expectPeek(lexer.Comma) {
			return nil
		}
		p.nextToken()
		arg := p.parseExpr(precLowest)
		if arg == nil {
			return nil
		}
		group = append(group, arg)
	}
	if !p.expectPeek(lexer.RParen) {
		return nil
	}
	return group
}

func (p *Parser) parseInfixExpression(left ast.Expr) ast.Expr {
	opToken := p.cur
	precedence := p.curPrecedence()

	p.nextToken()

	var right ast.Expr
	if opToken.Type == lexer.Caret {
		right = p.parseExpr(precedence - 1)
	} else {
		right = p.parseExpr(precedence)
	}
	if right == nil {
		return nil
	}

	if opToken.Type == lexer.Plus || opToken.Type == lexer.Minus {
		if combined, ok := combineComplex(left, opToken.Type, right); ok {
			return combined
		}
	}

	binOp, ok := tokenToBinaryOp(opToken.Type)
	if !ok {
		p.addError(opToken.Span, fmt.Sprintf("unsupported operator %s", opToken.Type))
		return nil
	}

	return &ast.BinaryExpr{Op: binOp, Left: left, Right: right}
}

func tokenToBinaryOp(typ lexer.Type) (ast.BinaryOp, bool) {
	switch typ {
	case lexer.Plus:
		return ast.BinaryAdd, true
	case lexer.Minus:
		return ast.BinarySub, true
	case lexer.Star:
		return ast.BinaryMul, true
	case lexer.Slash:
		return ast.BinaryDiv, true
	case lexer.Caret:
		return ast.BinaryPow, true
	default:
		return 0, false
	}
}

func combineComplex(left ast.Expr, op lexer.Type, right ast.Expr) (ast.Expr, bool) {
	lr, li, leftIsComplex, ok := extractComplex(left)
	if !ok {
		return nil, false
	}
	rr, ri, rightIsComplex, ok := extractComplex(right)
	if !ok {
		return nil, false
	}
	if !leftIsComplex && !rightIsComplex && li.Sign() == 0 && ri.Sign() == 0 {
		return nil, false
	}
	if op == lexer.Minus {
		rr.Neg(rr)
		ri.Neg(ri)
	}
	resultReal := newFloatZero()
	resultReal.Add(lr, rr)
	resultImag := newFloatZero()
	resultImag.Add(li, ri)
	return newComplexFromFloats(resultReal, resultImag), true
}

func extractComplex(expr ast.Expr) (*big.Float, *big.Float, bool, bool) {
	switch v := expr.(type) {
	case *ast.NumberLiteral:
		real := newFloatZero()
		if v.Value != nil {
			// A real part that is not exactly a 128-bit float (0.1, 1/3, ...)
			// must not be folded into a ComplexLiteral: that would round it.
			// Declining leaves the sum as a BinaryExpr over the exact rational.
			var exact bool
			real, exact = exactComplexFloat(v.Value)
			if !exact {
				return nil, nil, false, false
			}
		}
		imag := newFloatZero()
		return real, imag, false, true
	case *ast.ComplexLiteral:
		real := newFloatZero()
		if v.Real != nil {
			real.Copy(v.Real)
		}
		imag := newFloatZero()
		if v.Imag != nil {
			imag.Copy(v.Imag)
		}
		return real, imag, true, true
	default:
		return nil, nil, false, false
	}
}

func newComplexFromFloats(real, imag *big.Float) ast.Expr {
	return ast.NewComplex(real, imag)
}

func newFloatZero() *big.Float {
	return new(big.Float).SetPrec(uint(complexFloatPrec)).SetFloat64(0)
}

func newFloatOne() *big.Float {
	return new(big.Float).SetPrec(uint(complexFloatPrec)).SetFloat64(1)
}

func (p *Parser) nextToken() {
	p.cur = p.peek
	p.peek = p.scan.Next()
}

func (p *Parser) expectPeek(t lexer.Type) bool {
	if p.peek.Type == t {
		p.nextToken()
		return true
	}
	p.addUnexpected(fmt.Sprintf("expected %s, got %s", t, p.peek.Type))
	return false
}

func (p *Parser) peekPrecedence() int {
	if prec, ok := precedences[p.peek.Type]; ok {
		return prec
	}
	return precLowest
}

func (p *Parser) curPrecedence() int {
	if prec, ok := precedences[p.cur.Type]; ok {
		return prec
	}
	return precLowest
}

func (p *Parser) addError(span lexer.Span, msg string) {
	p.errs = append(p.errs, ParseError{Message: msg, Span: span})
}

func shouldImplicitMultiply(left ast.Expr, next lexer.Type) bool {
	switch next {
	case lexer.Ident, lexer.Number, lexer.Imag:
		return true
	case lexer.LParen:
		_, isSymbol := left.(*ast.Symbol)
		return !isSymbol
	default:
		return false
	}
}
