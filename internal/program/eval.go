package program

import (
	"errors"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/lexer"
	"ferratica/parser"
	"ferratica/polynomial"
)

func parseExpr(text string) (ast.Expr, error) {
	e, errs := parser.ParseProgramExpr(text)
	if len(errs) > 0 {
		return nil, errs[0]
	}
	return e, nil
}

// parseResult reads the result of a command. Words that stand beside each other are a sentence, and no product.
func parseResult(text string) (ast.Expr, error) {
	tokens := newSource("", text).tokens
	for i := 1; i < len(tokens); i++ {
		if tokens[i-1].Type == lexer.Ident && (tokens[i].Type == lexer.Ident || tokens[i].Type == lexer.Number) {
			return nil, errors.New("it is no expression")
		}
	}
	return parseExpr(text)
}

// calculus are the commands that are also functions of the engine. Where an expression holds one, it is carried out.
var calculus = map[string]bool{"int": true, "integrate": true, "integral": true, "defint": true, "diff": true, "limit": true, "sum": true, "product": true}

// runs reports whether a call of name inside an expression is a command, and not a function of the engine.
func (v *evaluation) runs(name string) bool {
	lower := strings.ToLower(name)
	return calculus[lower] || v.engine.IsCommand(lower) && !polynomial.IsEngineFunction(lower)
}

// makers are the functions of the engine on lists: the calculator of lists carries them out (polynomial/list_items.go).
var makers = map[string]bool{"length": true, "listsum": true, "listproduct": true}

// eval puts the definitions into e and carries out its commands and the operations between its numbers.
func (v *evaluation) eval(e ast.Expr, in *scope) (ast.Expr, error) {
	switch n := e.(type) {
	case *ast.Symbol:
		return v.symbol(n, in)
	case *ast.UnaryExpr:
		x, err := v.eval(n.Expr, in)
		if err != nil {
			return nil, err
		}
		return polynomial.FoldNumbers(&ast.UnaryExpr{Op: n.Op, Expr: x}), nil
	case *ast.BinaryExpr:
		l, err := v.eval(n.Left, in)
		if err != nil {
			return nil, err
		}
		r, err := v.eval(n.Right, in)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.BinaryDiv && isZero(r) {
			return nil, fmt.Errorf("division by zero in %s", ast.Format(n))
		}
		return polynomial.FoldNumbers(&ast.BinaryExpr{Op: n.Op, Left: l, Right: r}), nil
	case *ast.CallExpr:
		return v.call(n, in)
	}
	return e, nil
}

func isZero(e ast.Expr) bool {
	n, ok := e.(*ast.NumberLiteral)
	return ok && n.Value.Sign() == 0
}

func (v *evaluation) symbol(n *ast.Symbol, in *scope) (ast.Expr, error) {
	if n.Name == parser.LastResult {
		if v.lastGiven != "" {
			e, err := parseExpr(v.lastGiven)
			if err != nil {
				return nil, err
			}
			if e, err = v.simplified(e); err != nil {
				return nil, err
			}
			v.last, v.lastGiven = e, ""
		}
		if v.last == nil {
			return nil, fmt.Errorf("%% has no value: %s", v.noLast)
		}
		return v.last, nil
	}
	at, hidden := in.find(n.Name)
	if hidden {
		return n, nil
	}
	if at != nil {
		if value := at.vars[n.Name]; value != nil {
			return value, nil
		}
		return nil, fmt.Errorf("the local variable %s has no value yet", n.Name)
	}
	d := v.defs[n.Name]
	if d == nil || d.Function {
		return n, nil
	}
	// Names in the value may have got values since.
	for name := range d.free {
		if v.defs[name] != nil {
			if err := v.step(); err != nil {
				return nil, err
			}
			return v.eval(d.Value, in.onlyHidden())
		}
	}
	return d.Value, nil
}

func (v *evaluation) evalAll(args []ast.Expr, in *scope) ([]ast.Expr, error) {
	out := make([]ast.Expr, len(args))
	for i, a := range args {
		var err error
		if out[i], err = v.eval(a, in); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// callee is the function that name stands for: a parameter may hold the name of one.
func (v *evaluation) callee(name string, in *scope) (string, error) {
	at, hidden := in.find(name)
	if hidden {
		return name, nil
	}
	if at != nil {
		if f, ok := at.vars[name].(*ast.Symbol); ok {
			return f.Name, nil
		}
		return "", fmt.Errorf("%s is a value here and no function; for a product write %s*(...)", name, name)
	}
	if d := v.defs[name]; d != nil && !d.Function {
		if f, ok := d.Value.(*ast.Symbol); ok {
			return f.Name, nil
		}
		return "", fmt.Errorf("%s is %s and no function; for a product write %s*(...)", name, d.Text, name)
	}
	return name, nil
}

// isCases reports a function by cases. Its conditions may be tests, which are no conditions for the engine: if(isprime(n), 1, 0).
func isCases(n *ast.CallExpr) bool {
	return n.Callee != nil && n.Callee.Name == ast.PiecewiseHead && len(n.Args) >= 2
}

func (v *evaluation) call(n *ast.CallExpr, in *scope) (ast.Expr, error) {
	switch {
	case n.Callee == nil:
		return n, nil
	case isCases(n):
		return v.cases(n, in)
	case ast.IsItemCall(n):
		return v.item(n, in)
	case ast.IsListCall(n), ast.IsCondition(n):
		args, err := v.evalAll(n.Args, in)
		return &ast.CallExpr{Callee: n.Callee, Args: args}, err
	case ast.IsDerivativeCall(n):
		// Derivative(n)(f)(u): f is the name of a function.
		_, f, at := ast.DerivativeParts(n)
		if s, ok := f.(*ast.Symbol); ok && v.defs[s.Name] != nil {
			return nil, fmt.Errorf("Derivative(...)(%s) takes a function without a definition; use diff", s.Name)
		}
		values, err := v.evalAll(at, in)
		if err != nil {
			return nil, err
		}
		args := slices.Clone(n.Args)
		if len(values) == 1 {
			args[2] = values[0]
		} else {
			args[2] = ast.NewCall(ast.ListHead, values...)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
	}
	if ast.IsRootNumber(n) {
		return n, nil
	}
	if strings.EqualFold(n.Callee.Name, ast.RootOfHead) && len(n.Args) >= 2 && v.defs[n.Callee.Name] == nil {
		return v.rootOf(n, in)
	}
	name, err := v.callee(n.Callee.Name, in)
	if err != nil {
		return nil, err
	}
	_, hidden := in.find(n.Callee.Name)
	if d := v.defs[name]; d != nil && d.Function && !hidden {
		args, err := v.evalAll(n.Args, in)
		if err != nil {
			return nil, err
		}
		return v.apply(d, args, in)
	}
	switch lower := strings.ToLower(name); {
	case lower == "table":
		if out, done, err := v.table(n, in); done || err != nil {
			return out, err
		}
	case lower == "map" && len(n.Args) == 2, lower == "select" && len(n.Args) == 2:
		return v.mapOrSelect(lower, n, in)
	case makers[lower] && len(n.Args) == 1:
		args, err := v.evalAll(n.Args, in)
		if err != nil {
			return nil, err
		}
		call := ast.NewCall(lower, args...)
		if list, ok := args[0].(*ast.CallExpr); ok && ast.IsListCall(list) {
			if lower == "length" {
				return ast.NewInteger(big.NewInt(int64(len(list.Args)))), nil
			}
			return v.simplified(call)
		}
		return call, nil
	case lower == "sum" || lower == "product":
		return v.series(lower, n, in)
	case v.runs(name):
		return v.command(lower, n.Args, in)
	}
	args, err := v.evalAll(n.Args, in)
	if err != nil {
		return nil, err
	}
	return ast.NewCall(name, args...), nil
}

// rootOf evaluates RootOf(P, k) and RootOf(P, y, ...), whose polynomial has a symbol of its own: y, or the only symbol of P. A
// value that the name has outside is not meant, so with t := 3 the number RootOf(t^5-t-1, 0) is what it was.
func (v *evaluation) rootOf(n *ast.CallExpr, in *scope) (ast.Expr, error) {
	names := namesOf(n.Args[0])
	maps.DeleteFunc(names, func(name string, _ bool) bool { return polynomial.IsEngineConstant(name) })
	bound := in
	if y, ok := n.Args[1].(*ast.Symbol); ok && names[y.Name] {
		bound = in.hide(y.Name)
	} else if len(names) == 1 {
		for name := range names {
			bound = in.hide(name)
		}
	}
	args := make([]ast.Expr, len(n.Args))
	for i, a := range n.Args {
		at := in
		if i < 2 {
			at = bound
		}
		var err error
		if args[i], err = v.eval(a, at); err != nil {
			return nil, err
		}
	}
	call := ast.NewCall(ast.RootOfHead, args...)
	if number, ok := ast.ReadRootNumber(call); ok {
		return number, nil
	}
	return call, nil
}

// waits reports whether a call waits for the values of the parameters: the branches of an undecided condition of a right side are
// evaluated when the function is called.
func (v *evaluation) waits() bool { return v.defining && len(v.open) > 0 }

// apply is the call of a function of the session.
func (v *evaluation) apply(d *Definition, args []ast.Expr, in *scope) (ast.Expr, error) {
	if len(args) != len(d.Parameters) {
		return nil, fmt.Errorf("%s takes %s, not %d", d.Head(), countOf(len(d.Parameters), "argument"), len(args))
	}
	written := ast.NewCall(d.Name, args...)
	if v.waits() {
		return written, nil
	}
	if err := v.step(); err != nil {
		return nil, err
	}
	if entered := v.running[d.Name]; len(entered) > 0 && len(v.open) > entered[len(entered)-1] {
		return nil, &undecided{v.open[len(v.open)-1]}
	}
	if v.depth++; v.depth > MaxDepth {
		v.depth--
		return nil, fmt.Errorf("%s calls itself more than %d times inside each other: the recursion does not end, or is too deep", d.Name, MaxDepth)
	}
	v.running[d.Name] = append(v.running[d.Name], len(v.open))
	defer func() { v.depth--; v.running[d.Name] = v.running[d.Name][:len(v.running[d.Name])-1] }()

	frame := &scope{parent: in.onlyHidden(), vars: map[string]ast.Expr{}}
	for i, p := range d.Parameters {
		frame.vars[p] = args[i]
	}
	var value ast.Expr
	var err error
	if d.body == nil {
		value, err = v.eval(d.Value, frame)
	} else {
		value, err = v.run(d.body, frame)
		if err == nil && value == nil {
			err = fmt.Errorf("%s gives no value: its last statement has none", d.Name)
		}
	}
	if open := new(undecided); v.defining && errors.As(err, &open) {
		return written, nil // it waits for the values of the parameters
	}
	return value, err
}

func countOf(n int, what string) string {
	switch n {
	case 0:
		return "no " + what + "s"
	case 1:
		return "1 " + what
	}
	return fmt.Sprintf("%d %ss", n, what)
}

// cases evaluates if and piecewise: the conditions in turn, and only the value of the first that is true. While one is open, the
// values are evaluated for all symbols.
func (v *evaluation) cases(n *ast.CallExpr, in *scope) (ast.Expr, error) {
	var kept []ast.Case
	depth := len(v.open)
	defer func() { v.open = v.open[:depth] }()
	for _, c := range ast.PiecewiseCases(n) {
		if c.Condition == nil {
			value, err := v.eval(c.Value, in)
			if err != nil {
				return nil, err
			}
			if len(kept) == 0 {
				return value, nil
			}
			return ast.NewPiecewise(append(kept, ast.Case{Value: value})), nil
		}
		condition, truth, err := v.condition(c.Condition, in)
		if err != nil {
			return nil, err
		}
		if truth == polynomial.TruthFalse {
			continue
		}
		if truth == polynomial.TruthTrue && len(kept) == 0 {
			return v.eval(c.Value, in)
		}
		if truth == polynomial.TruthTrue {
			value, err := v.eval(c.Value, in)
			if err != nil {
				return nil, err
			}
			return ast.NewPiecewise(append(kept, ast.Case{Value: value})), nil
		}
		if !ast.IsCondition(condition) && !v.defining {
			return nil, &undecided{condition}
		}
		v.open = append(v.open, condition)
		value, err := v.eval(c.Value, in)
		if err != nil {
			return nil, err
		}
		kept = append(kept, ast.Case{Value: value, Condition: condition})
	}
	if len(kept) == 0 {
		return nil, fmt.Errorf("no condition of %s holds, and it has no other value", ast.Format(n))
	}
	return ast.NewPiecewise(kept), nil
}

// condition evaluates a condition and decides it.
func (v *evaluation) condition(c ast.Expr, in *scope) (ast.Expr, polynomial.Truth, error) {
	if head, parts, ok := ast.ConnectiveParts(c); ok {
		final, all := polynomial.TruthFalse, polynomial.TruthTrue // a false part decides and, a true one or
		if head == ast.OrHead {
			final, all = all, final
		}
		var kept []ast.Expr
		for _, part := range parts {
			e, truth, err := v.condition(part, in)
			if err != nil {
				return nil, 0, err
			}
			if truth == final {
				return e, final, nil
			}
			if truth != all {
				kept = append(kept, e)
			}
		}
		if len(kept) == 0 {
			return c, all, nil
		}
		return ast.NewConnective(head, kept...), polynomial.TruthOpen, nil
	}
	if call, ok := c.(*ast.CallExpr); ok && !ast.IsCondition(call) && call.Callee != nil {
		// The test of an entry: isprime(n).
		if name, err := v.callee(call.Callee.Name, in); err == nil && (v.defs[name] == nil) && len(call.Args) == 1 {
			arg, err := v.eval(call.Args[0], in)
			if err != nil {
				return nil, 0, err
			}
			if holds, known, err := polynomial.ListPredicate(name, arg); known {
				if err != nil && v.defining {
					return ast.NewCall(name, arg), polynomial.TruthOpen, nil
				}
				return ast.NewCall(name, arg), truthOf(holds), err
			}
		}
	}
	e, err := v.eval(c, in)
	if err != nil {
		return nil, 0, err
	}
	if s, ok := e.(*ast.Symbol); ok && (s.Name == "true" || s.Name == "false") {
		return e, truthOf(s.Name == "true"), nil
	}
	if !ast.IsCondition(e) {
		if v.defining && len(namesOf(e)) > 0 {
			return e, polynomial.TruthOpen, nil
		}
		return nil, 0, fmt.Errorf("%s is no condition: write a comparison, such as x > 0", ast.Format(e))
	}
	truth := polynomial.DecideCondition(e)
	if truth == polynomial.TruthNone {
		return nil, 0, fmt.Errorf("a side of the condition %s has no value", ast.Format(e))
	}
	return e, truth, nil
}

func truthOf(holds bool) polynomial.Truth {
	if holds {
		return polynomial.TruthTrue
	}
	return polynomial.TruthFalse
}

// decided is a condition that has to be true or false.
func (v *evaluation) decided(c ast.Expr, in *scope) (bool, error) {
	e, truth, err := v.condition(c, in)
	if err != nil {
		return false, err
	}
	if truth == polynomial.TruthOpen {
		return false, &undecided{e}
	}
	return truth == polynomial.TruthTrue, nil
}

func (v *evaluation) item(n *ast.CallExpr, in *scope) (ast.Expr, error) {
	args, err := v.evalAll(n.Args, in)
	if err != nil {
		return nil, err
	}
	list, ok := args[0].(*ast.CallExpr)
	if v.defining && (!ok || !ast.IsListCall(list) || !polynomial.IsNumberForm(args[1])) {
		return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
	}
	for i := range args {
		if args[i], err = v.listOrNumber(args[i]); err != nil {
			return nil, err
		}
	}
	return polynomial.ListItem(args[0], args[1])
}

// listOrNumber simplifies what is neither yet, such as M^2 or n/2 + sqrt(4).
func (v *evaluation) listOrNumber(e ast.Expr) (ast.Expr, error) {
	if call, ok := e.(*ast.CallExpr); ok && ast.IsListCall(call) || polynomial.IsNumberForm(e) {
		return e, nil
	}
	return v.simplified(e)
}

// need notes conditions for the value of the statement.
func (v *evaluation) need(conditions []string) {
	for _, c := range conditions {
		if !slices.Contains(v.conditions, c) {
			v.conditions = append(v.conditions, c)
		}
	}
}

// simplified is e simplified by the engine. A condition is simplified on both sides.
func (v *evaluation) simplified(e ast.Expr) (ast.Expr, error) {
	switch n := e.(type) {
	case *ast.Symbol, *ast.NumberLiteral:
		return e, nil
	case *ast.CallExpr:
		if ast.IsCondition(n) {
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				var err error
				if args[i], err = v.simplified(a); err != nil {
					return nil, err
				}
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
		}
		if ast.IsListCall(n) && !slices.ContainsFunc(n.Args, func(a ast.Expr) bool { return !polynomial.IsNumberForm(a) }) {
			return e, nil
		}
	}
	if polynomial.IsNumberForm(e) {
		return e, nil
	}
	text, conditions, err := v.engine.Simplify(v.ctx, ast.Format(e))
	if stopped := v.stopped(); stopped != nil {
		return nil, stopped
	}
	if err != nil {
		return nil, err
	}
	v.need(conditions)
	out, err := parseExpr(text)
	if err != nil {
		return nil, fmt.Errorf("the result %s could not be read back: %w", text, err)
	}
	return out, nil
}

// table evaluates table(term, k, a, b[, step]) and table(term, k, list) entry by entry. done is false for a call of another form.
func (v *evaluation) table(n *ast.CallExpr, in *scope) (out ast.Expr, done bool, err error) {
	if len(n.Args) < 3 || len(n.Args) > 5 {
		return nil, false, nil
	}
	k, err := variable(n)
	if err != nil {
		return nil, true, err
	}
	bounds, err := v.evalAll(n.Args[2:], in)
	if err != nil {
		return nil, true, err
	}
	values, err := v.valuesOf(bounds, polynomial.ListMaxEntries)
	if err != nil {
		if v.defining {
			term, err := v.eval(n.Args[0], in.hide(k.Name))
			return ast.NewCall("table", append([]ast.Expr{term, k}, bounds...)...), true, err
		}
		return nil, true, fmt.Errorf("table: %w", err)
	}
	entries := make([]ast.Expr, len(values))
	for i, value := range values {
		if err := v.step(); err != nil {
			return nil, true, err
		}
		if entries[i], err = v.eval(n.Args[0], in.with(k.Name, value)); err != nil {
			return nil, true, err
		}
	}
	return ast.NewCall(ast.ListHead, entries...), true, nil
}

// variable is the name of the variable in the second place of a call.
func variable(n *ast.CallExpr) (*ast.Symbol, error) {
	k, ok := n.Args[1].(*ast.Symbol)
	if !ok || polynomial.IsEngineConstant(k.Name) {
		return nil, fmt.Errorf("the second argument of %s is the name of its variable, not %s", n.Callee.Name, ast.Format(n.Args[1]))
	}
	return k, nil
}

// termByTerm evaluates sum(term, k, a, b) or product(term, k, a, b) for numbers a and b. done is false for other limits.
func (v *evaluation) termByTerm(n *ast.CallExpr, in *scope) (out ast.Expr, done bool, err error) {
	if len(n.Args) != 4 {
		return nil, false, nil
	}
	k, err := variable(n)
	if err != nil {
		return nil, true, err
	}
	bounds, err := v.evalAll(n.Args[2:], in)
	if err != nil {
		return nil, true, err
	}
	for _, b := range bounds {
		if !polynomial.IsNumberForm(b) {
			return nil, false, nil
		}
	}
	values, err := v.valuesOf(bounds, polynomial.ListMaxEntries)
	if err != nil {
		return nil, true, err
	}
	op, total := ast.BinaryAdd, ast.Expr(ast.NewInteger(big.NewInt(0)))
	if strings.EqualFold(n.Callee.Name, "product") {
		op, total = ast.BinaryMul, ast.NewInteger(big.NewInt(1))
	}
	for i, value := range values {
		if err := v.step(); err != nil {
			return nil, true, err
		}
		term, err := v.eval(n.Args[0], in.with(k.Name, value))
		if err != nil {
			return nil, true, err
		}
		if i == 0 {
			total = term
			continue
		}
		total = polynomial.FoldNumbers(&ast.BinaryExpr{Op: op, Left: total, Right: term})
	}
	return total, true, nil
}

// series evaluates a sum by the command, which knows closed forms, and term by term where that has no answer. There is no command for
// a product: with limits that are no numbers it stays as it is.
func (v *evaluation) series(name string, n *ast.CallExpr, in *scope) (ast.Expr, error) {
	var failed error
	if name == "sum" {
		out, err := v.command(name, n.Args, in)
		if err == nil || v.stopped() != nil {
			return out, err
		}
		failed = err
	}
	if out, done, err := v.termByTerm(n, in); done {
		return out, err
	}
	if failed != nil {
		return nil, failed
	}
	values, _, err := v.arguments(name, n.Args, in)
	return ast.NewCall(name, values...), err
}

// valuesOf are the values of a variable with the bounds a, b and perhaps a step, or with a list.
func (v *evaluation) valuesOf(bounds []ast.Expr, most int64) ([]ast.Expr, error) {
	bounds = slices.Clone(bounds)
	for i := range bounds {
		if v.defining && holdsSymbol(bounds[i], polynomial.IsEngineConstant) {
			return nil, fmt.Errorf("%s is no number", ast.Format(bounds[i]))
		}
		var err error
		if bounds[i], err = v.listOrNumber(bounds[i]); err != nil {
			return nil, err
		}
	}
	if len(bounds) == 1 {
		list, ok := bounds[0].(*ast.CallExpr)
		if !ok || !ast.IsListCall(list) {
			return nil, fmt.Errorf("%s is no list", ast.Format(bounds[0]))
		}
		return list.Args, nil
	}
	var step ast.Expr
	if len(bounds) == 3 {
		step = bounds[2]
	}
	return polynomial.ListRange(bounds[0], bounds[1], step, most)
}

func (v *evaluation) mapOrSelect(which string, n *ast.CallExpr, in *scope) (ast.Expr, error) {
	f, ok := n.Args[0].(*ast.Symbol)
	if !ok {
		return nil, fmt.Errorf("the first argument of %s is the name of a function, not %s", which, ast.Format(n.Args[0]))
	}
	name, err := v.callee(f.Name, in)
	if err != nil {
		return nil, err
	}
	list, err := v.eval(n.Args[1], in)
	if err != nil {
		return nil, err
	}
	if v.defining && holdsSymbol(list, polynomial.IsEngineConstant) || v.waits() {
		return ast.NewCall(which, ast.NewVariable(name), list), nil
	}
	if list, err = v.listOrNumber(list); err != nil {
		return nil, err
	}
	call, ok := list.(*ast.CallExpr)
	if !ok || !ast.IsListCall(call) {
		return nil, fmt.Errorf("%s takes a list, not %s", which, ast.Format(list))
	}
	out := make([]ast.Expr, 0, len(call.Args))
	for _, entry := range call.Args {
		if err := v.step(); err != nil {
			return nil, err
		}
		// The entry is evaluated already: it is the value of a variable for the call.
		const x = "%entry"
		applied, at := ast.NewCall(name, ast.NewVariable(x)), in.onlyHidden().with(x, entry)
		if which == "map" {
			value, err := v.eval(applied, at)
			if err != nil {
				return nil, err
			}
			out = append(out, value)
			continue
		}
		holds, err := v.decided(applied, at)
		if err != nil {
			return nil, fmt.Errorf("select(%s, ...) at %s: %w", name, ast.Format(entry), err)
		}
		if holds {
			out = append(out, entry)
		}
	}
	return ast.NewCall(ast.ListHead, out...), nil
}
