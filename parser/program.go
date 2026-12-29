package parser

import (
	"ferratica/ast"
	"ferratica/lexer"
)

// Expressions of the shell's language (internal/program). They are those of Parse, and four forms that have a meaning only there:
// name[n], where a name may be that of a list; the sign % for the last result; an equation or another comparison as a value or as
// the argument of a call, solve(x^2 = 4, x); and a condition that is no comparison, if(isprime(n), 1, 0). Everything else reads
// the same.

// LastResult is the name of the symbol for %.
const LastResult = "%"

// ParseProgramExpr is Parse for an expression of the shell's language.
func ParseProgramExpr(src string) (ast.Expr, []ParseError) {
	return newProgram(src).parseAll((*Parser).parseArgument)
}

// ParseProgramCondition reads the condition of an if or a while: comparisons joined by and and or, or the call of a test.
func ParseProgramCondition(src string) (ast.Expr, []ParseError) {
	return newProgram(src).parseAll(func(p *Parser) ast.Expr {
		if p.cur.Type == lexer.EOF {
			p.addError(p.cur.Span, "a condition is missing")
			return nil
		}
		return p.parseCondition()
	})
}

func newProgram(src string) *Parser {
	return start(&Parser{scan: lexer.NewProgramScanner(src), program: true})
}

// parseArgument reads an argument of a call.
func (p *Parser) parseArgument() ast.Expr {
	left := p.parseExpr(precLowest)
	if left == nil || !p.program || !p.peek.Type.IsComparison() {
		return left
	}
	sign := p.peek.Type
	p.nextToken()
	p.nextToken()
	right := p.parseExpr(precLowest)
	if right == nil {
		return nil
	}
	return ast.NewCall(sign.String(), left, right)
}
