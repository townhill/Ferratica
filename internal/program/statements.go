package program

import (
	"errors"
	"fmt"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
	"ferratica/polynomial"
)

// result is the value of a statement, with what the engine said about it when the statement is a command.
type result struct {
	value     ast.Expr
	text      string
	command   string
	arguments []string
	detail    any
	defined   *Definition
	listed    []*Definition
	message   string
}

// positioned gives an error the place of its statement, unless it has one from further inside.
func positioned(err error, pos Pos) error {
	if err == nil {
		return nil
	}
	if at := new(Error); errors.As(err, &at) {
		return err
	}
	return &Error{Pos: pos, Err: err}
}

func (v *evaluation) parse(p piece) (ast.Expr, error) {
	e, errs := parser.ParseProgramExpr(p.text)
	return e, readError(p, errs)
}

func readError(p piece, errs []parser.ParseError) error {
	if len(errs) == 0 {
		return nil
	}
	return &Error{Pos: p.at(errs[0].Span.Start), Err: fmt.Errorf("cannot read %q: %s", p.line(), errs[0].Message), Input: true}
}

// valueOf evaluates and simplifies the text of an expression. A command may have arguments that are no expressions.
func (v *evaluation) valueOf(p piece, in *scope) (result, error) {
	if name, args, ok := v.commandCall(p.line()); ok {
		_, errs := parser.ParseProgramExpr(p.text)
		if in == nil && name != "sum" && name != "product" || len(errs) > 0 {
			return v.runCommand(name, args, in)
		}
	}
	e, err := v.parse(p)
	if err != nil {
		return result{}, err
	}
	call, ok := e.(*ast.CallExpr)
	command := ok && call.Callee != nil && v.defs[call.Callee.Name] == nil && v.runs(call.Callee.Name)
	if e, err = v.eval(e, in); err != nil {
		return result{}, err
	}
	// The form of the result of a command is what it was asked for: factor(x^2-1).
	if !v.defining && !command {
		if e, err = v.simplified(e); err != nil {
			return result{}, err
		}
	}
	return result{value: e, text: ast.Format(e)}, nil
}

// runCommand runs a statement that is one command.
func (v *evaluation) runCommand(name string, args []string, in *scope) (result, error) {
	if err := v.step(); err != nil {
		return result{}, err
	}
	args, err := v.expand(name, args, in)
	if err != nil {
		return result{}, err
	}
	out := result{command: name, arguments: args}
	answer, err := v.engine.Run(v.ctx, name, args)
	out.text, out.detail = answer.Result, answer.Detail
	if stopped := v.stopped(); stopped != nil {
		return result{}, stopped
	}
	if text := new(NoExpression); errors.As(err, &text) {
		out.text = text.Text
		return out, nil
	}
	if err != nil {
		return out, err
	}
	v.need(answer.Conditions)
	if e, err := parseResult(out.text); err == nil {
		out.value = e
	}
	return out, nil
}

// run evaluates the statements of a block; its value is that of the last one.
func (v *evaluation) run(body []statement, in *scope) (ast.Expr, error) {
	var value ast.Expr
	for _, s := range body {
		r, err := v.execute(s, in)
		if err != nil {
			return nil, positioned(err, s.place())
		}
		value = r.value
	}
	return value, nil
}

func (v *evaluation) execute(s statement, in *scope) (result, error) {
	if err := v.step(); err != nil {
		return result{}, err
	}
	switch s := s.(type) {
	case *expression:
		if name, args, ok := v.word(s.value); ok {
			return v.shellWord(name, args, s.value.pos)
		}
		return v.valueOf(s.value, in)
	case *block:
		value, err := v.run(s.body, &scope{parent: in, vars: map[string]ast.Expr{}})
		return result{value: value, text: formatted(value)}, err
	case *assignment:
		if s.function {
			d, err := v.defineFunction(s, in)
			if err != nil {
				return result{}, err
			}
			return result{defined: d}, v.write(func() { v.defs[d.Name] = d })
		}
		r, err := v.assign(s, in)
		if at, _ := in.find(s.name); err == nil && at == nil {
			r.defined = v.defs[s.name]
		}
		return r, err
	case *locals:
		return v.declare(s, in)
	case *forLoop:
		return v.loop(s, in)
	case *whileLoop:
		return v.while(s, in)
	case *branches:
		return v.branch(s, in)
	}
	return result{}, fmt.Errorf("unknown statement %T", s)
}

// variableName is an error for the name of a constant. Any other name may be that of a parameter, a local variable or a loop.
func variableName(name string) error {
	if name == "i" || name == "I" {
		return fmt.Errorf("%s is the imaginary unit and cannot be a variable; take k or n", name)
	}
	if polynomial.IsEngineConstant(name) {
		return fmt.Errorf("%s is a constant and cannot be a variable", name)
	}
	return nil
}

func formatted(e ast.Expr) string {
	if e == nil {
		return ""
	}
	return ast.Format(e)
}

func (v *evaluation) declare(s *locals, in *scope) (result, error) {
	if in == nil || in.vars == nil {
		return result{}, errors.New("local stands inside a function or a block, do ... end")
	}
	for _, name := range s.names {
		if err := variableName(name); err != nil {
			return result{}, err
		}
		in.vars[name] = nil
	}
	if s.value.text == "" {
		return result{}, nil
	}
	delete(in.vars, s.names[0]) // the right side has the name from outside
	r, err := v.valueOf(s.value, in)
	if err != nil {
		return r, err
	}
	in.vars[s.names[0]] = r.value
	return r, needsValue(r)
}

func needsValue(r result) error {
	if r.value == nil {
		return fmt.Errorf("the result is no expression, so a name cannot stand for it: %s", r.text)
	}
	return nil
}

// assign gives a name a value: a local variable or a parameter where there is one, and otherwise the name of the session.
func (v *evaluation) assign(s *assignment, in *scope) (result, error) {
	if s.body != nil {
		value, err := v.run(s.body, &scope{parent: in, vars: map[string]ast.Expr{}})
		if err != nil {
			return result{}, err
		}
		if value == nil {
			return result{}, errors.New("the block has no value: its last statement has none")
		}
		return result{value: value, text: ast.Format(value)}, v.bind(s.name, value, in, s.pos)
	}
	r, err := v.valueOf(s.value, in)
	if err != nil {
		return r, err
	}
	if err := needsValue(r); err != nil {
		return r, err
	}
	return r, v.bind(s.name, r.value, in, s.pos)
}

func (v *evaluation) bind(name string, value ast.Expr, in *scope, pos Pos) error {
	if at, _ := in.find(name); at != nil {
		at.vars[name] = value
		return nil
	}
	if reason := v.engine.Reserved(name); reason != "" {
		return &Error{Pos: pos, Err: fmt.Errorf("%s cannot be defined: %s", name, reason), Input: true}
	}
	free := namesOf(value)
	if free[name] {
		return fmt.Errorf("%s would be defined by itself: %s := %s, and %s has no value yet", name, name, ast.Format(value), name)
	}
	return v.write(func() {
		v.defs[name] = &Definition{Name: name, Value: value, Text: ast.Format(value), free: free}
	})
}

// defineFunction evaluates the right side of f(x) := e with the names that have values now. What depends on x waits: the calls in the
// branches of an if whose condition is not decided, and a function of several statements as a whole.
func (v *evaluation) defineFunction(s *assignment, in *scope) (*Definition, error) {
	if reason := v.engine.Reserved(s.name); reason != "" {
		return nil, &Error{Pos: s.pos, Err: fmt.Errorf("%s cannot be defined: %s", s.name, reason), Input: true}
	}
	for _, p := range s.params {
		if err := variableName(p); err != nil {
			return nil, err
		}
	}
	d := &Definition{Name: s.name, Function: true, Parameters: s.params}
	if s.body != nil {
		d.body, d.Text = s.body, "do ... end"
		return d, v.stopped()
	}
	outer := v.defining
	v.defining = true
	defer func() { v.defining = outer }()
	r, err := v.valueOf(s.value, in.hide(s.params...))
	if err != nil {
		return nil, err
	}
	if err := needsValue(r); err != nil {
		return nil, err
	}
	if v.callsAtOnce(r.value, s.name) {
		return nil, fmt.Errorf("%s would call itself without end: write the last case with if(condition, value, otherwise)", s.name)
	}
	d.Value, d.Text, d.free = r.value, ast.Format(r.value), namesOf(r.value)
	return d, v.stopped()
}

// callsAtOnce reports a call of name that no condition guards.
func (v *evaluation) callsAtOnce(e ast.Expr, name string) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return v.callsAtOnce(n.Expr, name)
	case *ast.BinaryExpr:
		return v.callsAtOnce(n.Left, name) || v.callsAtOnce(n.Right, name)
	case *ast.CallExpr:
		if isCases(n) {
			return v.callsAtOnce(ast.PiecewiseCases(n)[0].Condition, name)
		}
		return n.Callee != nil && n.Callee.Name == name ||
			slices.ContainsFunc(n.Args, func(a ast.Expr) bool { return v.callsAtOnce(a, name) })
	}
	return false
}

func (v *evaluation) loop(s *forLoop, in *scope) (result, error) {
	var bounds []ast.Expr
	for _, p := range []piece{s.in, s.from, s.to, s.by} {
		if p.text == "" {
			continue
		}
		e, err := v.parse(p)
		if err != nil {
			return result{}, err
		}
		if e, err = v.eval(e, in); err != nil {
			return result{}, positioned(err, p.pos)
		}
		bounds = append(bounds, e)
	}
	if err := variableName(s.variable); err != nil {
		return result{}, err
	}
	values, err := v.valuesOf(bounds, MaxSteps)
	if err != nil {
		return result{}, fmt.Errorf("for %s: %w", s.variable, err)
	}
	var last ast.Expr
	for _, value := range values {
		if err := v.step(); err != nil {
			return result{}, err
		}
		if last, err = v.run(s.body, in.with(s.variable, value)); err != nil {
			return result{}, err
		}
	}
	return result{value: last, text: formatted(last)}, nil
}

func (v *evaluation) test(p piece, in *scope) (bool, error) {
	c, errs := parser.ParseProgramCondition(p.text)
	if err := readError(p, errs); err != nil {
		return false, err
	}
	holds, err := v.decided(c, in)
	return holds, positioned(err, p.pos)
}

func (v *evaluation) while(s *whileLoop, in *scope) (result, error) {
	var last ast.Expr
	for {
		if err := v.step(); err != nil {
			return result{}, err
		}
		holds, err := v.test(s.condition, in)
		if err != nil || !holds {
			return result{value: last, text: formatted(last)}, err
		}
		if last, err = v.run(s.body, in); err != nil {
			return result{}, err
		}
	}
}

func (v *evaluation) branch(s *branches, in *scope) (result, error) {
	for i, condition := range s.conditions {
		holds, err := v.test(condition, in)
		if err != nil {
			return result{}, err
		}
		if holds {
			value, err := v.run(s.bodies[i], in)
			return result{value: value, text: formatted(value)}, err
		}
	}
	if len(s.bodies) > len(s.conditions) {
		value, err := v.run(s.bodies[len(s.conditions)], in)
		return result{value: value, text: formatted(value)}, err
	}
	return result{}, nil
}

// word is a statement of the shell itself: clear(a), definitions() and load("FILE").
func (v *evaluation) word(p piece) (name string, args []string, ok bool) {
	text := p.line()
	open := strings.IndexByte(text, '(')
	if open <= 0 || !strings.HasSuffix(text, ")") {
		return "", nil, false
	}
	switch name = strings.TrimSpace(text[:open]); name {
	case "clear", "definitions", "load":
		args, ok = splitArguments(text[open+1 : len(text)-1])
		return name, args, ok
	}
	return "", nil, false
}

func (v *evaluation) shellWord(name string, args []string, pos Pos) (result, error) {
	switch name {
	case "definitions":
		if len(args) > 0 {
			return result{}, errors.New("definitions() has no arguments")
		}
		listed := v.Definitions()
		r := result{listed: listed}
		if len(listed) == 0 {
			r.message = "There are no definitions."
		}
		return r, nil
	case "clear":
		for _, a := range args {
			if v.defs[a] == nil {
				return result{}, fmt.Errorf("%s has no definition to clear", a)
			}
		}
		if len(args) == 0 {
			return result{message: "Cleared all definitions."}, v.write(func() { clear(v.defs) })
		}
		return result{message: "Cleared " + strings.Join(args, ", ") + "."}, v.write(func() {
			for _, a := range args {
				delete(v.defs, a)
			}
		})
	}
	if len(args) != 1 || len(args[0]) < 2 || args[0][0] != '"' || args[0][len(args[0])-1] != '"' {
		return result{}, errors.New(`load takes the name of a file in quotes: load("FILE")`)
	}
	if v.loads >= maxLoads {
		return result{}, fmt.Errorf("there are more than %d files that load each other", maxLoads)
	}
	text, file, err := v.engine.ReadFile(args[0][1:len(args[0])-1], pos.File)
	if err != nil {
		return result{}, err
	}
	body, _, err := readProgram(file, text)
	if err != nil {
		return result{}, err
	}
	v.loads++
	defer func() { v.loads-- }()
	if _, err := v.run(body, nil); err != nil {
		return result{}, err
	}
	return result{message: fmt.Sprintf("Loaded %s: %s.", file, countOf(len(body), "statement"))}, nil
}
