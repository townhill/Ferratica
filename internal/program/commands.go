package program

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/polynomial"
)

// Calls of commands. The arguments get the definitions here, once for all commands, and the engine runs the command on the texts it
// has always had.

// closedForms are the commands whose variable stands for nothing outside: sum(k^2, k, a, b) has no k. Their limits are evaluated
// outside, where k may be a name of the session. The result of diff and of an indefinite integral holds its variable.
var closedForms = map[string]bool{"sum": true, "product": true, "limit": true, "defint": true, "int": true, "integrate": true, "integral": true}

// command evaluates a call of a command inside an expression.
func (v *evaluation) command(name string, args []ast.Expr, in *scope) (ast.Expr, error) {
	if name == "integrate" || name == "integral" {
		name = "int"
	}
	values, back, err := v.arguments(name, args, in)
	if err != nil {
		return nil, err
	}
	call := ast.NewCall(name, values...)
	if v.waits() || name == "diff" && v.holdsUnknownFunction(values[0], in) {
		return call, nil
	}
	if err := v.step(); err != nil {
		return nil, err
	}
	texts := make([]string, len(values))
	for i, value := range values {
		texts[i] = ast.Format(value)
	}
	answer, err := v.engine.Run(v.ctx, name, texts)
	if stopped := v.stopped(); stopped != nil {
		return nil, stopped
	}
	if err != nil && v.defining && holdsSymbol(call, polynomial.IsEngineConstant) {
		return call, nil // it may need the values of the parameters
	}
	if err != nil {
		return nil, fmt.Errorf("%s: %w", ast.Format(call), err)
	}
	v.need(answer.Conditions)
	out, err := parseResult(answer.Result)
	if err != nil {
		return nil, fmt.Errorf("%s is no expression: %s", ast.Format(call), answer.Result)
	}
	for from, to := range back {
		out = rename(out, from, to)
	}
	return out, nil
}

// holdsUnknownFunction reports the call of a function that nobody has defined. Its derivative is a part of a differential equation, as
// in dsolve(diff(y(x), x) = y(x), y, x), and stays as it is written.
func (v *evaluation) holdsUnknownFunction(e ast.Expr, in *scope) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return v.holdsUnknownFunction(n.Expr, in)
	case *ast.BinaryExpr:
		return v.holdsUnknownFunction(n.Left, in) || v.holdsUnknownFunction(n.Right, in)
	case *ast.CallExpr:
		if ast.IsRootNumber(n) || n.Callee != nil && strings.EqualFold(n.Callee.Name, ast.RootOfHead) {
			return false
		}
		if n.Callee != nil {
			name := n.Callee.Name
			_, hidden := in.find(name) // y in dsolve(..., y, x), whatever y is outside
			known := !hidden && (name == ast.ListHead || name == ast.ItemHead || isCases(n) || ast.IsCondition(n) || polynomial.IsEngineFunction(name) ||
				v.defs[name] != nil || v.engine.Reserved(name) != "")
			if !known {
				return true
			}
		}
		return slices.ContainsFunc(n.Args, func(a ast.Expr) bool { return v.holdsUnknownFunction(a, in) })
	}
	return false
}

// arguments evaluates the arguments of a command. Its variables stay names. Inside a function, a variable that the function wrote
// itself gets another name when the value of a parameter holds it: with g(t) := do int(t*x, x) end, g(x) is not the integral of x^2.
// back are the names to undo in the result.
func (v *evaluation) arguments(name string, args []ast.Expr, in *scope) (values []ast.Expr, back map[string]string, err error) {
	args = slices.Clone(args)
	places := v.engine.Variables(name, textsOf(args))
	hidden, first := []string{}, len(args)
	for _, at := range places {
		if at >= len(args) {
			continue
		}
		first = min(first, at)
		for from := range namesOf(args[at]) {
			if from == ast.ListHead {
				continue
			}
			to := from
			if frame, _ := in.find(from); frame != nil {
				if s, ok := frame.vars[from].(*ast.Symbol); ok {
					to = s.Name // the parameter holds the name of the variable
				}
			} else if used := in.localNames(); used[from] {
				for _, a := range args {
					addNames(a, used)
				}
				to = freshName(from, used)
				if back == nil {
					back = map[string]string{}
				}
				back[to] = from
			}
			if to != from {
				for i := range args {
					if i == at || i < first || !closedForms[name] {
						args[i] = rename(args[i], from, to)
					}
				}
			}
			hidden = append(hidden, to)
		}
	}
	inner := in
	if len(hidden) > 0 {
		inner = in.hide(hidden...)
	}
	values = make([]ast.Expr, len(args))
	for i, a := range args {
		at := inner
		if slices.Contains(places, i) {
			values[i] = a
			continue
		}
		if s, ok := a.(*ast.Symbol); ok && v.engine.IsOption(name, s.Name) {
			values[i] = a
			continue
		}
		if closedForms[name] && i > first {
			at = in
		}
		if values[i], err = v.eval(a, at); err != nil {
			return nil, nil, err
		}
	}
	return values, back, nil
}

func textsOf(args []ast.Expr) []string {
	texts := make([]string, len(args))
	for i, a := range args {
		texts[i] = ast.Format(a)
	}
	return texts
}

// Derivatives of an unknown function, y” and y'(0), are no expressions. They stand as names while an argument is evaluated.
var (
	primed   = regexp.MustCompile(`([A-Za-z_][A-Za-z_0-9]*)('+)`)
	unprimed = regexp.MustCompile(`([A-Za-z_][A-Za-z_0-9]*?)_prime([0-9]+)_`)
)

func hidePrimes(text string) string {
	return primed.ReplaceAllStringFunc(text, func(m string) string {
		name := strings.TrimRight(m, "'")
		return fmt.Sprintf("%s_prime%d_", name, len(m)-len(name))
	})
}

func showPrimes(text string) string {
	return unprimed.ReplaceAllStringFunc(text, func(m string) string {
		parts := unprimed.FindStringSubmatch(m)
		var n int
		fmt.Sscan(parts[2], &n)
		return parts[1] + strings.Repeat("'", n)
	})
}

// commandCall splits a text that is one call of a command into its name and the texts of its arguments.
func (v *evaluation) commandCall(text string) (name string, args []string, ok bool) {
	open := strings.IndexByte(text, '(')
	if open <= 0 || !strings.HasSuffix(text, ")") {
		return "", nil, false
	}
	name = strings.TrimSpace(text[:open])
	if v.defs[name] != nil || !v.engine.IsCommand(strings.ToLower(name)) && !calculus[strings.ToLower(name)] {
		return "", nil, false
	}
	args, ok = splitArguments(text[open+1 : len(text)-1])
	return strings.ToLower(name), args, ok
}

// splitArguments splits at the commas outside brackets and quotes. ok is false when a bracket closes that did not open.
func splitArguments(text string) (args []string, ok bool) {
	if strings.TrimSpace(text) == "" {
		return nil, true
	}
	depth, start, quoted := 0, 0, false
	for i := 0; i < len(text); i++ {
		switch c := text[i]; {
		case c == '"':
			quoted = !quoted
		case quoted:
		case c == '(' || c == '[' || c == '{':
			depth++
		case c == ')' || c == ']' || c == '}':
			if depth--; depth < 0 {
				return nil, false
			}
		case c == ',' && depth == 0:
			args = append(args, strings.TrimSpace(text[start:i]))
			start = i + 1
		}
	}
	return append(args, strings.TrimSpace(text[start:])), depth == 0
}

// expand puts the definitions into the texts of the arguments of a command. An argument that is no expression, and one that no
// definition changes, comes through as it was written.
func (v *evaluation) expand(name string, texts []string, in *scope) ([]string, error) {
	out := slices.Clone(texts)
	var at []int
	var parsed []ast.Expr
	for i, text := range texts {
		e, err := parseExpr(hidePrimes(text))
		if err != nil {
			e = &ast.Symbol{Name: fmt.Sprintf("%%raw%d", i)} // keeps the places of the others
		} else {
			at = append(at, i)
		}
		parsed = append(parsed, e)
	}
	before := textsOf(parsed)
	values, back, err := v.arguments(name, parsed, in)
	if err != nil {
		return nil, err
	}
	if len(back) > 0 {
		// A whole statement is a command, so that its variable is the one the reader wrote.
		return nil, fmt.Errorf("the variable of %s is also in the value of a parameter: give it another name", name)
	}
	for _, i := range at {
		if text := ast.Format(values[i]); text != before[i] {
			out[i] = showPrimes(text)
		}
	}
	return out, nil
}

// isConstant reports a value without symbols.
func isConstant(e ast.Expr) bool {
	return !holdsSymbol(e, polynomial.IsEngineConstant)
}
