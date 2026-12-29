package program

import (
	"context"
	"errors"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/lexer"
	"ferratica/parser"
	"ferratica/polynomial"
)

// Line evaluates one line of the shell, or the lines of one block. A line that has nothing of the language is handed back in pass as
// it is, for the shell to read as it always did. So is a single expression in symbols and a command, with the definitions put in;
// with evaluate they are carried out here. A line of several statements is a small program, in which an expression is its value.
//
// The error is ErrIncomplete, inside an Error, while a block has no end.
func (s *Session) Line(ctx context.Context, text string, evaluate bool) (outcomes []Outcome, pass string, err error) {
	body, texts, err := readProgram("", text)
	speaks := s.speaks(text)
	if err != nil {
		if !speaks && !evaluate && !errors.Is(err, ErrIncomplete) {
			return nil, text, nil
		}
		return nil, "", err
	}
	if len(body) == 0 {
		return nil, "", nil
	}
	v := s.newEvaluation(ctx)
	if single, ok := body[0].(*expression); ok && len(body) == 1 && !evaluate {
		if _, _, word := v.word(single.value); !word {
			_, _, command := v.commandCall(single.value.line())
			if !speaks && (command || !onlyHere(single.value.text)) {
				return nil, text, nil
			}
			outcome, pass, err := v.single(single.value)
			if err != nil || pass != "" {
				return nil, pass, positioned(err, single.value.pos)
			}
			return []Outcome{outcome}, "", nil
		}
	}
	err = v.each(body, texts, func(o Outcome) { outcomes = append(outcomes, o) })
	return outcomes, "", err
}

// speaks reports whether a line has a sign of the language or the name of a definition.
func (s *Session) speaks(text string) bool {
	return slices.ContainsFunc(newSource("", text).tokens, func(tok lexer.Token) bool {
		switch tok.Type {
		case lexer.Assign, lexer.Semicolon, lexer.Percent:
			return true
		case lexer.Ident:
			return s.defs[tok.Lexeme] != nil
		}
		return false
	})
}

// onlyHere reports an expression that only the language reads, such as if(isprime(7), 1, 0), and one whose value is a list or comes
// from lists, which has no integral. An equation is none, nor is sin[x]: the shell has a message for them.
func onlyHere(text string) bool {
	if plain, errs := parser.Parse(text); len(errs) == 0 {
		if call, ok := plain.(*ast.CallExpr); ok && ast.IsListCall(call) {
			return true
		}
		if holdsCallOf(plain, "if", "product") {
			return true
		}
		calculated, err := polynomial.CalculateListsString(text)
		return calculated != nil || err != nil
	}
	e, err := parseExpr(text)
	return err == nil && !ast.IsCondition(e) && !holdsEntryOfName(e)
}

func holdsCallOf(e ast.Expr, functions ...string) bool {
	names := namesOf(e)
	return slices.ContainsFunc(functions, func(f string) bool { return names[f] })
}

func holdsEntryOfName(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return holdsEntryOfName(n.Expr)
	case *ast.BinaryExpr:
		return holdsEntryOfName(n.Left) || holdsEntryOfName(n.Right)
	case *ast.CallExpr:
		if ast.IsItemCall(n) {
			if _, name := n.Args[0].(*ast.Symbol); name {
				return true
			}
		}
		return slices.ContainsFunc(n.Args, holdsEntryOfName)
	}
	return false
}

// single evaluates a line that is one expression for the shell as it is by default.
func (v *evaluation) single(p piece) (Outcome, string, error) {
	if name, args, ok := v.commandCall(p.line()); ok && name != "sum" && name != "product" {
		args, err := v.expand(name, args, nil)
		return Outcome{}, name + "(" + strings.Join(args, ", ") + ")", err
	}
	e, err := v.parse(p)
	if err != nil {
		return Outcome{}, "", err
	}
	if e, err = v.eval(e, nil); err != nil {
		return Outcome{}, "", err
	}
	call, ok := e.(*ast.CallExpr)
	if ast.IsCondition(e) || !isConstant(e) && !(ok && ast.IsListCall(call)) {
		return Outcome{}, ast.Format(e), nil
	}
	if e, err = v.simplified(e); err != nil {
		return Outcome{}, "", err
	}
	v.last, v.noLast, v.lastGiven = e, "", ""
	return Outcome{Pos: p.pos, Value: e, Result: ast.Format(e), Conditions: v.conditions}, "", nil
}

// each runs statements and hands on the outcome of each. It stops at the first error.
func (v *evaluation) each(body []statement, texts []string, emit func(Outcome)) error {
	for i, s := range body {
		v.steps, v.conditions = 0, nil
		r, err := v.execute(s, nil)
		if err != nil {
			return positioned(err, s.place())
		}
		if err := v.stopped(); err != nil {
			return positioned(err, s.place())
		}
		if r.text != "" {
			v.last, v.noLast, v.lastGiven = r.value, "", ""
			if r.value == nil {
				v.noLast = "the last result is no expression"
			}
		}
		emit(Outcome{Pos: s.place(), Source: texts[i], Definition: r.defined, Listed: r.listed, Command: r.command, Arguments: r.arguments,
			Value: r.value, Result: r.text, Conditions: v.conditions, Detail: r.detail, Message: r.message})
	}
	return nil
}

// Run runs the program in a file and hands on the outcome of each statement. It stops at the first error, which has its place.
func (s *Session) Run(ctx context.Context, file, text string, emit func(Outcome)) error {
	body, texts, err := readProgram(file, text)
	if err != nil {
		return err
	}
	return s.newEvaluation(ctx).each(body, texts, emit)
}
