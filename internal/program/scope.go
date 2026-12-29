package program

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"ferratica/ast"
)

// Definition is a name of the session with its value, or a function.
type Definition struct {
	Name       string
	Function   bool
	Parameters []string
	Value      ast.Expr // nil for a function of several statements
	Text       string   // the value, or do ... end as it was written
	body       []statement
	free       map[string]bool // the names in Value
}

// scope is where a name is looked up: the parameters and local variables of a function, the variable of a loop, and then the
// definitions of the session. A name in hidden stands for itself: it is the variable of an integral, a sum or another binding form,
// or the parameter of the function that is being defined.
type scope struct {
	parent *scope
	vars   map[string]ast.Expr // nil for a local variable without a value
	hidden map[string]bool
}

func (s *scope) find(name string) (in *scope, hidden bool) {
	for ; s != nil; s = s.parent {
		if s.hidden[name] {
			return nil, true
		}
		if _, ok := s.vars[name]; ok {
			return s, false
		}
	}
	return nil, false
}

// onlyHidden is the scope for the value of a name of the session, which knows nothing of local variables. The names that are hidden
// stay so: after p := x^2 and x := 3, the x in int(p, x) is the variable of the integral.
func (s *scope) onlyHidden() *scope {
	hidden := map[string]bool{}
	for at := s; at != nil; at = at.parent {
		for name := range at.hidden {
			hidden[name] = true
		}
	}
	if len(hidden) == 0 {
		return nil
	}
	return &scope{hidden: hidden}
}

func (s *scope) hide(names ...string) *scope {
	hidden := map[string]bool{}
	for _, name := range names {
		hidden[name] = true
	}
	return &scope{parent: s, hidden: hidden}
}

func (s *scope) with(name string, value ast.Expr) *scope {
	return &scope{parent: s, vars: map[string]ast.Expr{name: value}}
}

// localNames are the names in the values of parameters, local variables and loops: those that a binding form inside a function would
// capture.
func (s *scope) localNames() map[string]bool {
	names := map[string]bool{}
	for at := s; at != nil; at = at.parent {
		for _, value := range at.vars {
			if value != nil {
				addNames(value, names)
			}
		}
	}
	return names
}

// addNames collects the names of symbols and of called functions.
func addNames(e ast.Expr, into map[string]bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		into[n.Name] = true
	case *ast.UnaryExpr:
		addNames(n.Expr, into)
	case *ast.BinaryExpr:
		addNames(n.Left, into)
		addNames(n.Right, into)
	case *ast.CallExpr:
		if n.Callee != nil {
			into[n.Callee.Name] = true
		}
		for _, a := range n.Args {
			addNames(a, into)
		}
	}
}

func namesOf(e ast.Expr) map[string]bool {
	names := map[string]bool{}
	addNames(e, names)
	return names
}

// holdsSymbol reports a symbol that is no constant.
func holdsSymbol(e ast.Expr, constant func(string) bool) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return !constant(n.Name)
	case *ast.UnaryExpr:
		return holdsSymbol(n.Expr, constant)
	case *ast.BinaryExpr:
		return holdsSymbol(n.Left, constant) || holdsSymbol(n.Right, constant)
	case *ast.CallExpr:
		return slices.ContainsFunc(n.Args, func(a ast.Expr) bool { return holdsSymbol(a, constant) })
	}
	return false
}

// rename writes to for the symbol from.
func rename(e ast.Expr, from, to string) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == from {
			return &ast.Symbol{Name: to}
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: rename(n.Expr, from, to)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: rename(n.Left, from, to), Right: rename(n.Right, from, to)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = rename(a, from, to)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// freshName is name with a number behind it that nothing in used has.
func freshName(name string, used map[string]bool) string {
	for i := 1; ; i++ {
		if fresh := fmt.Sprintf("%s_%d", name, i); !used[fresh] {
			return fresh
		}
	}
}

// Definitions are the names of the session in alphabetical order.
func (s *Session) Definitions() []*Definition {
	out := slices.Collect(maps.Values(s.defs))
	slices.SortFunc(out, func(a, b *Definition) int { return strings.Compare(a.Name, b.Name) })
	return out
}

// Head is the left side of the definition: a, or f(x, y).
func (d *Definition) Head() string {
	if !d.Function {
		return d.Name
	}
	return d.Name + "(" + strings.Join(d.Parameters, ", ") + ")"
}
