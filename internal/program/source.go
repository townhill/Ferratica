// Package program is the language of the shell: definitions, functions, lists, conditions and loops around the expressions of the
// engine. It has no parser and no arithmetic of its own. Expressions are read by package parser, and an Engine, which package cmd
// supplies, simplifies them and runs the commands. What is here is the statements (source.go, reader.go), the names and their scopes
// (scope.go) and the evaluation of a tree (eval.go, statements.go).
package program

import (
	"fmt"
	"strings"

	"ferratica/lexer"
)

// Pos is a place in a source. File is empty for a line of the shell.
type Pos struct {
	File         string
	Line, Column int
}

func (p Pos) String() string {
	if p.File == "" {
		return fmt.Sprintf("line %d, column %d", p.Line, p.Column)
	}
	return fmt.Sprintf("%s:%d:%d", p.File, p.Line, p.Column)
}

// Error is an error of a program with the place of the statement or the token that has it. Input is set when the program could not be
// read, as opposed to a problem that has no answer.
type Error struct {
	Pos   Pos
	Err   error
	Input bool
}

func (e *Error) Error() string { return e.Err.Error() }
func (e *Error) Unwrap() error { return e.Err }

// source is a text with its tokens. Comments, from # to the end of the line, are blanked, and so is what stands in quotes, for the
// tokens only: text keeps it.
type source struct {
	file   string
	text   string
	tokens []lexer.Token
}

func newSource(file, text string) *source {
	bare, tokens := blank(text)
	s := &source{file: file, text: bare}
	scan := lexer.NewProgramScanner(tokens)
	for {
		tok := scan.Next()
		s.tokens = append(s.tokens, tok)
		if tok.Type == lexer.EOF {
			return s
		}
	}
}

// blank returns text without its comments, and the same without what stands in quotes. Every byte keeps its place.
func blank(text string) (withoutComments, forTokens string) {
	bare, tokens := []byte(text), []byte(text)
	quoted, comment := false, false
	for i := 0; i < len(text); i++ {
		switch c := text[i]; {
		case c == '\n':
			quoted, comment = false, false
		case comment:
			bare[i], tokens[i] = ' ', ' '
		case c == '"':
			quoted = !quoted
			tokens[i] = '0'
		case quoted:
			tokens[i] = '0'
		case c == '#':
			comment = true
			bare[i], tokens[i] = ' ', ' '
		}
	}
	return string(bare), string(tokens)
}

// piece is the text of an expression with its place.
type piece struct {
	text string
	pos  Pos
}

// at is the place of a token of the piece.
func (p piece) at(in lexer.Position) Pos {
	if in.Line <= 1 {
		return Pos{File: p.pos.File, Line: p.pos.Line, Column: p.pos.Column + max(in.Column, 1) - 1}
	}
	return Pos{File: p.pos.File, Line: p.pos.Line + in.Line - 1, Column: in.Column}
}

// line is the text on one line, as a command takes it.
func (p piece) line() string {
	return strings.TrimSpace(strings.NewReplacer("\r", " ", "\n", " ").Replace(p.text))
}
