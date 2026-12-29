package parser

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/lexer"
)

// Functions by cases: piecewise(value, condition, value, condition, ..., otherwise), and
// if(condition, value, otherwise), which is another way to write piecewise(value, condition,
// otherwise) and becomes that call.
//
// A condition is read only where one of these calls has it, so no other text changes its meaning. It
// is a disjunction (or) of conjunctions (and) of comparisons, each of which may be in parentheses.
// A chain compares neighbours: 0 < x <= 3 is 0 < x and x <= 3. The words and and or are reserved
// inside a condition, and are ordinary names everywhere else.

// connectiveHead is the head of the word and or or, and "" for every other token.
func connectiveHead(tok lexer.Token) string {
	if tok.Type != lexer.Ident {
		return ""
	}
	switch strings.ToLower(tok.Lexeme) {
	case "and":
		return ast.AndHead
	case "or":
		return ast.OrHead
	}
	return ""
}

// peekConnective reports whether the next token is the word and or or of a condition.
func (p *Parser) peekConnective() bool {
	return p.inCondition && connectiveHead(p.peek) != ""
}

// addUnexpected reports the next token as unexpected. A comparison sign has the hint where one is read.
func (p *Parser) addUnexpected(msg string) {
	if p.peek.Type.IsComparison() {
		msg = fmt.Sprintf("a comparison (%s) is read only as a condition of piecewise(value, condition, ..., otherwise)", p.peek.Lexeme)
	}
	p.addError(p.peek.Span, msg)
}

// parsePiecewise reads the arguments of piecewise. The current token is the opening parenthesis.
func (p *Parser) parsePiecewise() ast.Expr {
	open := p.cur.Span
	outer := p.inCondition
	defer func() { p.inCondition = outer }()
	var cases []ast.Case
	for {
		p.nextToken()
		p.inCondition = false
		value := p.parseExpr(precLowest)
		if value == nil {
			return nil
		}
		if p.peek.Type != lexer.Comma {
			cases = append(cases, ast.Case{Value: value})
			break
		}
		p.nextToken()
		p.nextToken()
		condition := p.parseCondition()
		if condition == nil {
			return nil
		}
		cases = append(cases, ast.Case{Value: value, Condition: condition})
		if p.peek.Type != lexer.Comma {
			break
		}
		p.nextToken()
	}
	if !p.expectPeek(lexer.RParen) {
		return nil
	}
	if cases[0].Condition == nil {
		p.addError(open, "piecewise needs a condition: piecewise(value, condition, ..., otherwise)")
		return nil
	}
	return ast.NewPiecewise(cases)
}

// parseIf reads the arguments of if(condition, value) or if(condition, value, otherwise).
func (p *Parser) parseIf() ast.Expr {
	outer := p.inCondition
	defer func() { p.inCondition = outer }()
	p.nextToken()
	condition := p.parseCondition()
	if condition == nil {
		return nil
	}
	p.inCondition = false
	var values []ast.Expr
	for p.peek.Type == lexer.Comma && len(values) < 2 {
		p.nextToken()
		p.nextToken()
		value := p.parseExpr(precLowest)
		if value == nil {
			return nil
		}
		values = append(values, value)
	}
	if len(values) == 0 {
		p.addError(p.peek.Span, "if needs a value: if(condition, value, otherwise)")
		return nil
	}
	if !p.expectPeek(lexer.RParen) {
		return nil
	}
	cases := []ast.Case{{Value: values[0], Condition: condition}}
	if len(values) == 2 {
		cases = append(cases, ast.Case{Value: values[1]})
	}
	return ast.NewPiecewise(cases)
}

// firstArgumentCompares reports whether the first argument of the call whose opening parenthesis is
// the current token holds a comparison sign. Without one, if(a, b, c) is a function named if.
func (p *Parser) firstArgumentCompares() bool {
	scan, depth := *p.scan, 0
	for tok := p.peek; tok.Type != lexer.EOF; tok = scan.Next() {
		switch {
		case tok.Type.IsComparison():
			return true
		case tok.Type == lexer.LParen || tok.Type == lexer.LBracket:
			depth++
		case tok.Type == lexer.RParen || tok.Type == lexer.RBracket:
			if depth--; depth < 0 {
				return false
			}
		case tok.Type == lexer.Comma && depth == 0:
			return false
		}
	}
	return false
}

// parseCondition reads a condition, whose first token is the current one.
func (p *Parser) parseCondition() ast.Expr {
	p.inCondition = true
	return p.parseConnective(ast.OrHead, func() ast.Expr {
		return p.parseConnective(ast.AndHead, p.parseConditionPart)
	})
}

// parseConnective reads one or more parts joined by the word of head.
func (p *Parser) parseConnective(head string, part func() ast.Expr) ast.Expr {
	first := part()
	if first == nil {
		return nil
	}
	parts := []ast.Expr{first}
	for connectiveHead(p.peek) == head {
		p.nextToken()
		p.nextToken()
		next := part()
		if next == nil {
			return nil
		}
		parts = append(parts, next)
	}
	return ast.NewConnective(head, parts...)
}

// parseConditionPart reads a condition in parentheses, or a chain of comparisons.
func (p *Parser) parseConditionPart() ast.Expr {
	if p.cur.Type == lexer.LParen && p.groupIsCondition() {
		p.nextToken()
		inner := p.parseCondition()
		if inner == nil || !p.expectPeek(lexer.RParen) {
			return nil
		}
		return inner
	}
	return p.parseComparisonChain()
}

// groupIsCondition reports whether the parentheses that open at the current token hold a condition
// and not an expression: what follows them ends a part of a condition. An expression is followed by
// a comparison sign or an operator, as in (x+1)*2 > 0.
func (p *Parser) groupIsCondition() bool {
	scan, depth := *p.scan, 1
	tok := p.peek
	for ; tok.Type != lexer.EOF; tok = scan.Next() {
		switch tok.Type {
		case lexer.LParen, lexer.LBracket:
			depth++
		case lexer.RParen, lexer.RBracket:
			depth--
		}
		if depth == 0 {
			tok = scan.Next()
			break
		}
	}
	switch tok.Type {
	case lexer.EOF, lexer.Comma, lexer.RParen:
		return true
	}
	return connectiveHead(tok) != ""
}

// parseComparisonChain reads a < b, or a chain a < b <= c. A chain may not hold !=, since
// a != b != c does not compare a with c, which is how it would be read.
func (p *Parser) parseComparisonChain() ast.Expr {
	left := p.parseExpr(precLowest)
	if left == nil {
		return nil
	}
	if p.program && !p.peek.Type.IsComparison() {
		return left // a test, isprime(n), or a name that stands for a condition
	}
	if !p.peek.Type.IsComparison() {
		p.addError(p.peek.Span, fmt.Sprintf("expected a comparison (<, <=, >, >=, = or !=) in a condition, got %s", p.peek.Type))
		return nil
	}
	var links []ast.Expr
	notEqual := false
	for p.peek.Type.IsComparison() {
		sign := p.peek
		notEqual = notEqual || sign.Type == lexer.NotEqual
		if len(links) > 0 && notEqual {
			p.addError(sign.Span, "a chain of comparisons may not hold !=: join two comparisons with and")
			return nil
		}
		p.nextToken()
		p.nextToken()
		right := p.parseExpr(precLowest)
		if right == nil {
			return nil
		}
		links = append(links, ast.NewCall(sign.Type.String(), left, right))
		left = right
	}
	return ast.NewConnective(ast.AndHead, links...)
}
