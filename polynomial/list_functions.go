package polynomial

import (
	"fmt"
	"math/big"
	"math/bits"
	"strings"

	"ferratica/ast"
)

// The functions of vectors and matrices inside expressions, dot([3,4,1],[-4,3,-2]) and
// norm(cross(u,v)). They belong to the calculator of list_arithmetic.go, which calls them once their
// arguments are lists. A call whose arguments are all symbols, dot(u, v), stays as it is written.

type listFunction struct {
	arguments int
	// list says that the value is a list.
	list  bool
	value func(c *listCalculator, args []listValue) (listValue, error)
}

// listFunctions is filled by init, since the functions refer to the calculator that looks them up.
var listFunctions map[string]listFunction

func init() {
	listFunctions = map[string]listFunction{
		"dot":       {arguments: 2, value: (*listCalculator).dot},
		"cross":     {arguments: 2, list: true, value: (*listCalculator).cross},
		"norm":      {arguments: 1, value: (*listCalculator).norm},
		"transpose": {arguments: 1, list: true, value: (*listCalculator).transpose},
		"inverse":   {arguments: 1, list: true, value: (*listCalculator).inverseCall},
		"det":       {arguments: 1, value: (*listCalculator).det},
		"trace":     {arguments: 1, value: (*listCalculator).trace},
		"rank":      {arguments: 1, value: (*listCalculator).rank},
	}
}

// listFunctionOf is the function of a call, by its name in any case, as for the other functions.
func listFunctionOf(call *ast.CallExpr) (listFunction, bool) {
	if call.Callee == nil || ast.IsListCall(call) || ast.IsDerivativeCall(call) {
		return listFunction{}, false
	}
	f, ok := listFunctions[strings.ToLower(call.Callee.Name)]
	return f, ok
}

// listFunctionCall is the value of f(args). ok is false for a call that stays as it is written.
func (c *listCalculator) listFunctionCall(name string, f listFunction, args []listValue) (v listValue, ok bool, err error) {
	name = strings.ToLower(name)
	if len(args) != f.arguments {
		return v, true, fmt.Errorf("%s takes %s, got %d", name, countOf(f.arguments, "argument", "arguments"), len(args))
	}
	symbols := true
	for _, a := range args {
		if a.kind != listNumber {
			symbols = false
		} else if _, z := foldNumbers(a.e); z != nil || !holdsAnySymbol(a.e) {
			return v, true, fmt.Errorf("%s is not defined for %s", name, a.size())
		}
	}
	if symbols && !f.list {
		return v, false, nil // dot(u, v) is a number, whatever the symbols are
	}
	for _, a := range args {
		if a.kind == listNumber || a.kind == listOther {
			return v, true, fmt.Errorf("%s is not defined for %s", name, a.size())
		}
	}
	v, err = f.value(c, args)
	return v, true, err
}

func holdsAnySymbol(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if s, ok := n.(*ast.Symbol); ok && !diffConstantName(s.Name) {
			found = true
		}
		return n
	})
	return found
}

func needVectors(name string, args []listValue) error {
	for _, a := range args {
		if a.kind != listVector {
			return fmt.Errorf("%s takes a list of numbers, not %s", name, a.size())
		}
	}
	return nil
}

// needMatrix also asks for a square one.
func needMatrix(name string, square bool, a listValue) error {
	if a.kind != listMatrix {
		return fmt.Errorf("%s takes a matrix, a list of rows, not %s: as a row it is [[a, b]], as a column [[a], [b]]", name, a.size())
	}
	if square && len(a.rows) != len(a.rows[0]) {
		return fmt.Errorf("%s of %s is not defined: the matrix must be square", name, a.size())
	}
	return nil
}

func (c *listCalculator) dot(args []listValue) (listValue, error) {
	if err := needVectors("dot", args); err != nil {
		return listValue{}, err
	}
	u, v := args[0].rows[0], args[1].rows[0]
	if len(u) != len(v) {
		return listValue{}, fmt.Errorf("dot of %s and %s is not defined: the sizes must be equal", args[0].size(), args[1].size())
	}
	var sum ast.Expr = listInteger(0)
	for i := range u {
		sum = listAdd(ast.BinaryAdd, sum, c.multiply(u[i], v[i]))
	}
	value, err := c.tidy(sum)
	return numberValue(value), err
}

func (c *listCalculator) cross(args []listValue) (listValue, error) {
	if err := needVectors("cross", args); err != nil {
		return listValue{}, err
	}
	u, v := args[0].rows[0], args[1].rows[0]
	if len(u) != 3 || len(v) != 3 {
		return listValue{}, fmt.Errorf("cross takes vectors with 3 entries, not %s and %s", args[0].size(), args[1].size())
	}
	out := make([]ast.Expr, 3)
	for i := range out {
		j, k := (i+1)%3, (i+2)%3
		var err error
		if out[i], err = c.tidy(listAdd(ast.BinarySub, c.multiply(u[j], v[k]), c.multiply(u[k], v[j]))); err != nil {
			return listValue{}, err
		}
	}
	return vectorValue(out), nil
}

// norm is the root of the sum of abs(x)^2 over the entries. abs(x)^2 is x^2 for an entry that is real for
// real values of its symbols.
func (c *listCalculator) norm(args []listValue) (listValue, error) {
	if err := needVectors("norm", args); err != nil {
		return listValue{}, err
	}
	two := listInteger(2)
	var sum ast.Expr = listInteger(0)
	for _, x := range args[0].rows[0] {
		var square ast.Expr
		switch _, z := foldNumbers(x); {
		case z != nil:
			size := new(big.Rat).Mul(z.re, z.re)
			square = ast.NewNumberLiteral(size.Add(size, new(big.Rat).Mul(z.im, z.im)))
		case isProvablyRealValuedExpr(x):
			square = ast.NewPower(x, two)
		default:
			square = ast.NewPower(ast.NewCall("abs", x), two)
		}
		sum = listAdd(ast.BinaryAdd, sum, square)
	}
	radicand, err := c.tidy(sum)
	if err != nil {
		return listValue{}, err
	}
	value, err := c.tidy(ast.NewCall("sqrt", radicand))
	return numberValue(value), err
}

func (c *listCalculator) transpose(args []listValue) (listValue, error) {
	if err := needMatrix("transpose", false, args[0]); err != nil {
		return listValue{}, err
	}
	rows := make([][]ast.Expr, len(args[0].rows[0]))
	for i := range rows {
		rows[i] = make([]ast.Expr, len(args[0].rows))
		for j := range rows[i] {
			rows[i][j] = args[0].rows[j][i]
		}
	}
	return matrixValue(rows), nil
}

func (c *listCalculator) inverseCall(args []listValue) (listValue, error) {
	if err := needMatrix("inverse", true, args[0]); err != nil {
		return listValue{}, err
	}
	rows, err := c.inverse(args[0])
	if err != nil {
		return listValue{}, err
	}
	return matrixValue(rows), nil
}

func (c *listCalculator) trace(args []listValue) (listValue, error) {
	if err := needMatrix("trace", true, args[0]); err != nil {
		return listValue{}, err
	}
	var sum ast.Expr = listInteger(0)
	for i, row := range args[0].rows {
		sum = listAdd(ast.BinaryAdd, sum, row[i])
	}
	value, err := c.tidy(sum)
	return numberValue(value), err
}

// rank is that of the command rref, with its conditions.
func (c *listCalculator) rank(args []listValue) (listValue, error) {
	if err := needMatrix("rank", false, args[0]); err != nil {
		return listValue{}, err
	}
	reduced, err := MatrixRREFExact(ast.Format(args[0].expr()))
	if err != nil {
		return listValue{}, fmt.Errorf("the rank of %s: %w", args[0].size(), err)
	}
	c.require(reduced.Conditions)
	return numberValue(listInteger(int64(reduced.Rank))), nil
}

// listMaxDeterminant is the largest matrix whose determinant is expanded by minors.
const listMaxDeterminant = 10

// det is the determinant as the command of that name gives it when the entries are rational functions of
// symbols. That of any other matrix is expanded by minors: the command writes sin(t) as
// sin(t)/(cos(t) + 1)-expressions, which have no value at t = pi.
func (c *listCalculator) det(args []listValue) (listValue, error) {
	if err := needMatrix("det", true, args[0]); err != nil {
		return listValue{}, err
	}
	rows := args[0].rows
	text := ast.Format(args[0].expr())
	if _, err := exParseMatrix(newExCtx(), text); err == nil && (!c.plain || len(rows) > 4) {
		det, err := MatrixDetString(text)
		if err != nil {
			return listValue{}, fmt.Errorf("the determinant of %s: %w", args[0].size(), err)
		}
		if expanded, _, err := ExpandFlatString(det); err == nil {
			det = expanded
		}
		value, err := parseStandaloneExpr(det)
		if err != nil {
			return listValue{}, fmt.Errorf("the determinant %s could not be read back: %w", det, err)
		}
		return numberValue(value), nil
	}
	if len(rows) > listMaxDeterminant {
		return listValue{}, fmt.Errorf("the determinant of %s with functions as entries is limited to %d rows", args[0].size(), listMaxDeterminant)
	}
	value, err := c.minor(rows, 0, uint(1)<<len(rows)-1, map[uint]ast.Expr{})
	return numberValue(value), err
}

// minor is the determinant of the rows from the given one on in the columns of the set, by expansion along
// the first of these rows. A set determines the row, so known holds each minor once.
func (c *listCalculator) minor(rows [][]ast.Expr, row int, columns uint, known map[uint]ast.Expr) (ast.Expr, error) {
	if columns == 0 {
		return listInteger(1), nil
	}
	if value, ok := known[columns]; ok {
		return value, nil
	}
	var sum ast.Expr = listInteger(0)
	op := ast.BinaryAdd
	for rest := columns; rest != 0; rest &= rest - 1 {
		j := bits.TrailingZeros(rest)
		if !listIsNumber(rows[row][j], 0) {
			below, err := c.minor(rows, row+1, columns&^(1<<j), known)
			if err != nil {
				return nil, err
			}
			sum = listAdd(op, sum, c.multiply(rows[row][j], below))
		}
		if op == ast.BinaryAdd {
			op = ast.BinarySub
		} else {
			op = ast.BinaryAdd
		}
	}
	value, err := c.tidy(sum)
	if err != nil {
		return nil, err
	}
	known[columns] = value
	return value, nil
}

// CalculateListsPlainString is CalculateListsString for a program that evaluates the value at many points:
// the entries keep the form in which they were written, since expanding a power costs time and digits.
func CalculateListsPlainString(expr string) (*ListCalculation, error) {
	return calculateListsIn(expr, true)
}
