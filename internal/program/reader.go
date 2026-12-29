package program

import (
	"errors"
	"fmt"
	"strings"

	"ferratica/lexer"
)

// A statement is one of
//
//	name := expression                      f(x, y) := expression
//	f(x) := do statements end               do statements end
//	for k from a to b [by s] do statements end
//	for k in list do statements end
//	while condition do statements end
//	if condition then statements [elif condition then statements] [else statements] end
//	local a, b                              local a := expression
//	expression
//
// Statements are separated by ; or by the end of the line. An expression goes on after the end of a line while a bracket is open or
// when the line ends with an operator. The words for, while, if, do and local begin a statement only in these forms, so that a line
// such as for*x is the expression it always was; elif, else and end are words of the language inside a block.
type (
	statement interface{ place() Pos }

	assignment struct {
		pos      Pos
		name     string
		params   []string
		function bool
		value    piece
		body     []statement // of do ... end; then value is empty
	}
	block struct {
		pos  Pos
		body []statement
	}
	forLoop struct {
		pos              Pos
		variable         string
		from, to, by, in piece // by may be empty; in is set for a list, and then from and to are empty
		body             []statement
	}
	whileLoop struct {
		pos       Pos
		condition piece
		body      []statement
	}
	branches struct {
		pos        Pos
		conditions []piece
		bodies     [][]statement // one more than conditions when there is an else
	}
	locals struct {
		pos   Pos
		names []string
		value piece // of the one name, or empty
	}
	expression struct{ value piece }
)

func (s *assignment) place() Pos { return s.pos }
func (s *block) place() Pos      { return s.pos }
func (s *forLoop) place() Pos    { return s.pos }
func (s *whileLoop) place() Pos  { return s.pos }
func (s *branches) place() Pos   { return s.pos }
func (s *locals) place() Pos     { return s.pos }
func (s *expression) place() Pos { return s.value.pos }

// ErrIncomplete is the error of a source that ends inside a block: the shell reads on.
var ErrIncomplete = errors.New("the block has no end")

type reader struct {
	src   *source
	at    int
	depth int      // of open blocks
	texts []string // of the statements outside blocks
}

// maxBlockDepth bounds blocks inside blocks.
const maxBlockDepth = 200

// readProgram reads the statements of a source, and the text of each.
func readProgram(file, text string) ([]statement, []string, error) {
	r := &reader{src: newSource(file, text)}
	body, err := r.statements()
	if err != nil {
		return nil, nil, err
	}
	return body, r.texts, nil
}

func (r *reader) tok() lexer.Token { return r.src.tokens[r.at] }

func (r *reader) tokAt(i int) lexer.Token {
	return r.src.tokens[min(r.at+i, len(r.src.tokens)-1)]
}

func (r *reader) pos(tok lexer.Token) Pos {
	return Pos{File: r.src.file, Line: tok.Span.Start.Line, Column: tok.Span.Start.Column}
}

func (r *reader) fail(tok lexer.Token, format string, a ...any) error {
	return &Error{Pos: r.pos(tok), Err: fmt.Errorf(format, a...), Input: true}
}

func isWord(tok lexer.Token, words ...string) bool {
	if tok.Type != lexer.Ident {
		return false
	}
	for _, w := range words {
		if tok.Lexeme == w {
			return true
		}
	}
	return false
}

// statements reads up to the end of the source, or inside a block up to a word that ends its part.
func (r *reader) statements() ([]statement, error) {
	var out []statement
	for {
		for r.tok().Type == lexer.Semicolon {
			r.at++
		}
		if r.tok().Type == lexer.EOF {
			if r.depth > 0 {
				return nil, &Error{Pos: r.pos(r.tok()), Err: ErrIncomplete, Input: true}
			}
			return out, nil
		}
		if r.depth > 0 && isWord(r.tok(), "end", "else", "elif") {
			return out, nil
		}
		first := r.at
		s, err := r.statement()
		if err != nil {
			return nil, err
		}
		if r.depth == 0 {
			r.texts = append(r.texts, r.src.text[r.src.tokens[first].Span.Start.Offset:r.src.tokens[r.at-1].Span.End.Offset])
		}
		out = append(out, s)
		// One statement ends before the next begins.
		next, last := r.tok(), r.src.tokens[r.at-1]
		if next.Type != lexer.Semicolon && next.Type != lexer.EOF && next.Span.Start.Line == last.Span.End.Line &&
			!(r.depth > 0 && isWord(next, "end", "else", "elif")) {
			return nil, r.fail(next, "unexpected %q: statements are separated by ; or by a new line", next.Lexeme)
		}
	}
}

// wordAhead reports whether word stands in the rest of the line, outside brackets.
func (r *reader) wordAhead(word string) bool {
	open := 0
	for i := r.at + 1; i < len(r.src.tokens); i++ {
		tok := r.src.tokens[i]
		switch tok.Type {
		case lexer.LParen, lexer.LBracket:
			open++
		case lexer.RParen, lexer.RBracket:
			open--
		case lexer.EOF, lexer.Semicolon:
			return false
		}
		if open <= 0 && tok.Span.Start.Line != r.src.tokens[i-1].Span.End.Line && !continues(r.src.tokens[i-1]) {
			return false
		}
		if open <= 0 && isWord(tok, word) {
			return true
		}
	}
	return false
}

func (r *reader) statement() (statement, error) {
	first := r.tok()
	pos := r.pos(first)
	if first.Type == lexer.Ident {
		second := r.tokAt(1)
		switch first.Lexeme {
		case "for":
			if second.Type == lexer.Ident && isWord(r.tokAt(2), "from", "in") {
				return r.forLoop(pos)
			}
		case "while":
			if r.wordAhead("do") {
				r.at++
				condition, err := r.piece("do")
				if err != nil {
					return nil, err
				}
				body, err := r.block()
				return &whileLoop{pos, condition, body}, err
			}
		case "if":
			if r.wordAhead("then") {
				return r.branches(pos)
			}
		case "do":
			// A line such as do*x is an expression, and so is the one word do.
			if second.Type == lexer.EOF && r.at > 0 || second.Type == lexer.Semicolon || second.Span.Start.Line > first.Span.Start.Line ||
				r.tokAt(2).Type == lexer.Assign || isWord(second, "local", "for", "while", "if") || r.wordAhead("end") {
				body, err := r.block()
				return &block{pos, body}, err
			}
		case "local":
			if second.Type == lexer.Ident {
				return r.locals(pos)
			}
		}
		if second.Type == lexer.Assign {
			r.at += 2
			return r.assigned(&assignment{pos: pos, name: first.Lexeme})
		}
		if params, n, ok := r.parameters(); ok {
			for i, p := range params {
				for _, q := range params[:i] {
					if p == q {
						return nil, r.fail(first, "%s has the parameter %s twice", first.Lexeme, p)
					}
				}
			}
			r.at += n
			return r.assigned(&assignment{pos: pos, name: first.Lexeme, params: params, function: true})
		}
	}
	if isWord(first, "end", "else", "elif", "then") && (r.src.file != "" || r.at > 0) {
		return nil, r.fail(first, "%q belongs to no block", first.Lexeme) // the one word is a symbol in the shell, as it always was
	}
	value, err := r.piece("")
	if err != nil {
		return nil, err
	}
	return &expression{value}, nil
}

// parameters reads the head f(x, y) := of the definition of a function; n is the number of its tokens.
func (r *reader) parameters() (params []string, n int, ok bool) {
	if r.tokAt(1).Type != lexer.LParen {
		return nil, 0, false
	}
	i := 2
	if r.tokAt(i).Type != lexer.RParen {
		for {
			if r.tokAt(i).Type != lexer.Ident {
				return nil, 0, false
			}
			params = append(params, r.tokAt(i).Lexeme)
			i++
			if r.tokAt(i).Type != lexer.Comma {
				break
			}
			i++
		}
	}
	if r.tokAt(i).Type != lexer.RParen || r.tokAt(i+1).Type != lexer.Assign {
		return nil, 0, false
	}
	return params, i + 2, true
}

func (r *reader) assigned(a *assignment) (statement, error) {
	if isWord(r.tok(), "do") {
		body, err := r.block()
		a.body = body
		if a.body == nil {
			a.body = []statement{}
		}
		return a, err
	}
	var err error
	a.value, err = r.piece("")
	return a, err
}

// block reads from do or then to end, and the end.
func (r *reader) block() ([]statement, error) {
	body, err := r.part()
	if err != nil {
		return nil, err
	}
	if !isWord(r.tok(), "end") {
		return nil, r.fail(r.tok(), "unexpected %q: this block ends with end", r.tok().Lexeme)
	}
	r.at++
	return body, nil
}

// part reads the statements after do, then or else.
func (r *reader) part() ([]statement, error) {
	if r.depth++; r.depth > maxBlockDepth {
		return nil, r.fail(r.tok(), "there are more than %d blocks inside each other", maxBlockDepth)
	}
	r.at++
	body, err := r.statements()
	r.depth--
	return body, err
}

func (r *reader) forLoop(pos Pos) (statement, error) {
	loop := &forLoop{pos: pos, variable: r.tokAt(1).Lexeme}
	list := isWord(r.tokAt(2), "in")
	r.at += 3
	var err error
	if list {
		if loop.in, err = r.piece("do"); err != nil {
			return nil, err
		}
	} else {
		if loop.from, err = r.piece("to"); err != nil {
			return nil, err
		}
		r.at++
		if loop.to, err = r.piece("by", "do"); err != nil {
			return nil, err
		}
		if isWord(r.tok(), "by") {
			r.at++
			if loop.by, err = r.piece("do"); err != nil {
				return nil, err
			}
		}
	}
	loop.body, err = r.block()
	return loop, err
}

func (r *reader) branches(pos Pos) (statement, error) {
	out := &branches{pos: pos}
	for {
		r.at++ // if or elif
		condition, err := r.piece("then")
		if err != nil {
			return nil, err
		}
		body, err := r.part()
		if err != nil {
			return nil, err
		}
		out.conditions, out.bodies = append(out.conditions, condition), append(out.bodies, body)
		if !isWord(r.tok(), "elif") {
			break
		}
	}
	if isWord(r.tok(), "else") {
		body, err := r.part()
		if err != nil {
			return nil, err
		}
		out.bodies = append(out.bodies, body)
	}
	if !isWord(r.tok(), "end") {
		return nil, r.fail(r.tok(), "unexpected %q: this if ends with end", r.tok().Lexeme)
	}
	r.at++
	return out, nil
}

func (r *reader) locals(pos Pos) (statement, error) {
	out := &locals{pos: pos}
	r.at++
	for {
		if r.tok().Type != lexer.Ident {
			return nil, r.fail(r.tok(), "local takes names: local a, b")
		}
		out.names = append(out.names, r.tok().Lexeme)
		r.at++
		if r.tok().Type != lexer.Comma {
			break
		}
		r.at++
	}
	if r.tok().Type == lexer.Assign && len(out.names) == 1 {
		r.at++
		var err error
		out.value, err = r.piece("")
		return out, err
	}
	return out, nil
}

// continues reports a token after which a line is not complete.
func continues(tok lexer.Token) bool {
	switch tok.Type {
	case lexer.Plus, lexer.Minus, lexer.Star, lexer.Slash, lexer.Caret, lexer.Comma, lexer.LParen, lexer.LBracket, lexer.Assign:
		return true
	}
	return tok.Type.IsComparison() || isWord(tok, "and", "or")
}

// piece reads an expression up to one of the words, or without words up to the end of the statement.
func (r *reader) piece(words ...string) (piece, error) {
	start := r.at
	needsWord := words[0] != ""
	open := 0
	for ; ; r.at++ {
		tok := r.tok()
		if tok.Type == lexer.EOF {
			if r.depth > 0 && open > 0 {
				return piece{}, &Error{Pos: r.pos(tok), Err: ErrIncomplete, Input: true}
			}
			break
		}
		if tok.Type == lexer.Assign {
			return piece{}, r.fail(tok, "unexpected :=: on its left is a name, a, or a function, f(x)")
		}
		if open <= 0 {
			if tok.Type == lexer.Semicolon || needsWord && isWord(tok, words...) || r.depth > 0 && isWord(tok, "end", "else", "elif") {
				break
			}
			if r.at > start && tok.Span.Start.Line != r.src.tokens[r.at-1].Span.End.Line && !continues(r.src.tokens[r.at-1]) {
				break
			}
		}
		switch tok.Type {
		case lexer.LParen, lexer.LBracket:
			open++
		case lexer.RParen, lexer.RBracket:
			open--
		}
	}
	if needsWord && !isWord(r.tok(), words...) {
		return piece{}, r.fail(r.tok(), "%s is missing here", strings.Join(words, " or "))
	}
	if r.at == start {
		return piece{}, r.fail(r.tok(), "an expression is missing here")
	}
	from, to := r.src.tokens[start].Span.Start, r.src.tokens[r.at-1].Span.End
	return piece{text: r.src.text[from.Offset:to.Offset], pos: r.pos(r.src.tokens[start])}, nil
}
