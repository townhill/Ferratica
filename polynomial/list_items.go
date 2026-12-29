package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// The functions that make a list and those that take one apart, in the calculator of list_arithmetic.go:
//
//	table(term, k, a, b[, step])   the list of the values of term for k from a to b
//	table(term, k, list)           the list of the values of term for k in list
//	map(f, list)                   the list of f(x) for x in list
//	select(test, list)             the entries of list for which test(x) is true
//	length(list)                   the number of entries
//	listsum(list), listproduct(list)
//	list[n]                        the n-th entry, counted from 1
//
// k and f are not values: they are taken as they are written. A call of another form, table(x), is that of a function without a
// definition, and stays as it is. The language of the shell (internal/program) uses ListRange and ListItem for lists of its own functions.

// ListMaxEntries is the largest list that table makes.
const ListMaxEntries = 10000

// listPredicates are the tests of select. The error is the reason that a test has no answer.
var listPredicates = map[string]func(ast.Expr) (bool, error){
	"isprime": func(e ast.Expr) (bool, error) {
		n, ok := wholeNumber(e)
		if !ok {
			return false, fmt.Errorf("isprime(%s) is not decided: the argument is no whole number", briefText(e))
		}
		prime, _, _ := IsPrimeMCAWithMethod(n)
		return prime, nil
	},
	"iseven": func(e ast.Expr) (bool, error) { return parityOf("iseven", e, 0) },
	"isodd":  func(e ast.Expr) (bool, error) { return parityOf("isodd", e, 1) },
}

func parityOf(name string, e ast.Expr, bit uint) (bool, error) {
	n, ok := wholeNumber(e)
	if !ok {
		return false, fmt.Errorf("%s(%s) is not decided: the argument is no whole number", name, briefText(e))
	}
	return n.Bit(0) == bit, nil
}

// ListPredicate decides name(e) for a test of select. ok is false for any other name.
func ListPredicate(name string, e ast.Expr) (holds, ok bool, err error) {
	test, ok := listPredicates[strings.ToLower(name)]
	if !ok {
		return false, false, nil
	}
	holds, err = test(e)
	return holds, true, err
}

func wholeNumber(e ast.Expr) (*big.Int, bool) {
	z, _, ok := evalGaussianConstant(e)
	if !ok || z.im.Sign() != 0 || !z.re.IsInt() {
		return nil, false
	}
	return z.re.Num(), true
}

// listMaker names a call that makes a list or takes one apart, "" for any other expression.
func listMaker(e ast.Expr) string {
	n, ok := e.(*ast.CallExpr)
	if !ok || n.Callee == nil {
		return ""
	}
	if ast.IsItemCall(n) {
		return ast.ItemHead
	}
	symbolAt := func(i int) bool { _, ok := n.Args[i].(*ast.Symbol); return ok }
	switch name := strings.ToLower(n.Callee.Name); name {
	case "table":
		if len(n.Args) == 4 || len(n.Args) == 5 || len(n.Args) == 3 && listValued(n.Args[2]) {
			return name
		}
	case "map", "select":
		if len(n.Args) == 2 && symbolAt(0) && listValued(n.Args[1]) {
			return name
		}
	case "length", "listsum", "listproduct":
		if len(n.Args) == 1 && listValued(n.Args[0]) {
			return name
		}
	}
	return ""
}

// ListRange is the numbers from lo to hi, by step (nil: 1), at most that many. It is empty when hi lies before lo.
func ListRange(lo, hi, step ast.Expr, most int64) ([]ast.Expr, error) {
	number := func(what string, e ast.Expr) (*big.Rat, error) {
		z, _, ok := evalGaussianConstant(e)
		if !ok || z.im.Sign() != 0 {
			return nil, fmt.Errorf("the %s %s is no rational number", what, briefText(e))
		}
		return z.re, nil
	}
	a, err := number("lower limit", lo)
	if err != nil {
		return nil, err
	}
	b, err := number("upper limit", hi)
	if err != nil {
		return nil, err
	}
	by := big.NewRat(1, 1)
	if step != nil {
		if by, err = number("step", step); err != nil {
			return nil, err
		}
		if by.Sign() == 0 {
			return nil, fmt.Errorf("the step is 0")
		}
	}
	span := new(big.Rat).Quo(new(big.Rat).Sub(b, a), by)
	if span.Sign() < 0 {
		return []ast.Expr{}, nil
	}
	count := new(big.Int).Quo(span.Num(), span.Denom())
	if count.Cmp(big.NewInt(most)) >= 0 {
		return nil, fmt.Errorf("from %s to %s there are more than %d values", a.RatString(), b.RatString(), most)
	}
	out := make([]ast.Expr, 0, count.Int64()+1)
	for k := int64(0); k <= count.Int64(); k++ {
		out = append(out, numberAST(gaussianRat{re: new(big.Rat).Add(a, new(big.Rat).Mul(by, big.NewRat(k, 1))), im: new(big.Rat)}))
	}
	return out, nil
}

// ListItem is list[index]. Positions count from 1.
func ListItem(list, index ast.Expr) (ast.Expr, error) {
	call, ok := list.(*ast.CallExpr)
	if !ok || !ast.IsListCall(call) {
		return nil, fmt.Errorf("%s is no list, so it has no entry [%s]; the arguments of a function are in round brackets", briefText(list), briefText(index))
	}
	n, ok := wholeNumber(index)
	if !ok {
		return nil, fmt.Errorf("the position %s in a list is no whole number", briefText(index))
	}
	if n.Sign() <= 0 || n.Cmp(big.NewInt(int64(len(call.Args)))) > 0 {
		return nil, fmt.Errorf("there is no entry [%s]: the list has %s, and positions count from 1", n, countOf(len(call.Args), "entry", "entries"))
	}
	return call.Args[n.Int64()-1], nil
}

// substituteBound writes value for the variable name in the term of a table, and leaves the tables inside it that have a
// variable of the same name.
func substituteBound(e ast.Expr, name string, value ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == name {
			return value
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: substituteBound(n.Expr, name, value)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: substituteBound(n.Left, name, value), Right: substituteBound(n.Right, name, value)}
	case *ast.CallExpr:
		args := slices.Clone(n.Args)
		own := false
		if at, ok := BoundVariable(n); ok {
			s, _ := args[at].(*ast.Symbol)
			own = s != nil && s.Name == name
		}
		for i := range args {
			if !own || i > 1 {
				args[i] = substituteBound(args[i], name, value)
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// BoundVariable is the place of the variable that a call binds in its first argument: k of sum(term, k, a, b). An indefinite
// integral and a derivative do not bind theirs, since their value is a function of it, but the variable is no value there either.
func BoundVariable(n *ast.CallExpr) (at int, ok bool) {
	if n.Callee == nil || ast.IsListCall(n) || ast.IsDerivativeCall(n) || len(n.Args) < 2 {
		return 0, false
	}
	switch strings.ToLower(n.Callee.Name) {
	case "table", "sum", "product", "limit", "int", "integrate", "integral", "defint", "diff":
		_, ok = n.Args[1].(*ast.Symbol)
		return 1, ok
	}
	return 0, false
}

// makeList is the value of a call that listMaker names.
func (c *listCalculator) makeList(name string, n *ast.CallExpr) (listValue, error) {
	number := func(e ast.Expr) (ast.Expr, error) {
		v, err := c.value(e)
		if err != nil {
			return nil, err
		}
		return c.tidy(v.expr())
	}
	if name == ast.ItemHead {
		list, err := c.value(n.Args[0])
		if err != nil {
			return list, err
		}
		index, err := number(n.Args[1])
		if err != nil {
			return list, err
		}
		entry, err := ListItem(list.expr(), index)
		if err != nil {
			return list, err
		}
		return c.value(entry)
	}
	if name == "table" {
		if _, ok := n.Args[1].(*ast.Symbol); !ok {
			return listValue{}, fmt.Errorf("the second argument of table is the name of its variable, not %s (i is the imaginary unit)", briefText(n.Args[1]))
		}
		values, err := c.tableValues(n, number)
		if err != nil {
			return listValue{}, err
		}
		variable := n.Args[1].(*ast.Symbol).Name
		return c.listOf(values, func(v ast.Expr) ast.Expr { return substituteBound(n.Args[0], variable, v) })
	}
	list, err := c.value(n.Args[len(n.Args)-1])
	if err != nil {
		return list, err
	}
	call, ok := list.expr().(*ast.CallExpr)
	if !ok || !ast.IsListCall(call) {
		return list, fmt.Errorf("%s takes a list, not %s", name, list.size())
	}
	switch name {
	case "length":
		return numberValue(listInteger(int64(len(call.Args)))), nil
	case "listsum", "listproduct":
		op, total := ast.BinaryAdd, ast.Expr(listInteger(0))
		if name == "listproduct" {
			op, total = ast.BinaryMul, listInteger(1)
		}
		for i, entry := range call.Args {
			if i == 0 {
				total = entry
				continue
			}
			v, err := c.value(&ast.BinaryExpr{Op: op, Left: total, Right: entry})
			if err != nil {
				return v, err
			}
			if total = v.expr(); v.kind == listNumber {
				if total, err = c.tidy(total); err != nil {
					return v, err
				}
			}
		}
		return c.value(total)
	}
	f := n.Args[0].(*ast.Symbol)
	if name == "map" {
		return c.listOf(call.Args, func(v ast.Expr) ast.Expr { return ast.NewCall(f.Name, v) })
	}
	var kept []ast.Expr
	for _, entry := range call.Args {
		holds, known, err := ListPredicate(f.Name, entry)
		if !known {
			return list, fmt.Errorf("%s is no test for select: isprime, iseven and isodd are", f.Name)
		}
		if err != nil {
			return list, err
		}
		if holds {
			kept = append(kept, entry)
		}
	}
	return c.listOf(kept, func(v ast.Expr) ast.Expr { return v })
}

// tableValues are the values of the variable of a table.
func (c *listCalculator) tableValues(n *ast.CallExpr, number func(ast.Expr) (ast.Expr, error)) ([]ast.Expr, error) {
	if len(n.Args) == 3 {
		list, err := c.value(n.Args[2])
		if err != nil {
			return nil, err
		}
		call, ok := list.expr().(*ast.CallExpr)
		if !ok || !ast.IsListCall(call) {
			return nil, fmt.Errorf("table takes limits or a list, not %s", list.size())
		}
		return call.Args, nil
	}
	limits := make([]ast.Expr, 3)
	for i, e := range n.Args[2:] {
		var err error
		if limits[i], err = number(e); err != nil {
			return nil, err
		}
	}
	values, err := ListRange(limits[0], limits[1], limits[2], ListMaxEntries)
	if err != nil {
		return nil, fmt.Errorf("table: %w", err)
	}
	return values, nil
}

// listOf is the list of f(v) for the values.
func (c *listCalculator) listOf(values []ast.Expr, f func(ast.Expr) ast.Expr) (listValue, error) {
	entries := make([]listValue, len(values))
	for i, v := range values {
		var err error
		if entries[i], err = c.value(f(v)); err != nil {
			return listValue{}, err
		}
		if entries[i].kind == listNumber {
			if entries[i].e, err = c.tidy(entries[i].e); err != nil {
				return listValue{}, err
			}
		}
	}
	return listLiteral(entries), nil
}

// flatList reports a list literal without a list in it.
func flatList(e ast.Expr) bool {
	n, ok := e.(*ast.CallExpr)
	return ok && ast.IsListCall(n) && !slices.ContainsFunc(n.Args, listValued)
}
