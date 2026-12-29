package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"
	"time"

	"ferratica/ast"
)

// Arithmetic with lists. A list of expressions is a vector, and a list of rows of equal length is a
// matrix. The calculator below takes the tree of an expression as it was written, so the factors of a
// product keep their order, and replaces every sum, multiple, product and power that holds a list by its
// value. What has no value is an error with the reason: the expression itself is never the answer.
//
// The commands calculate first and then do their own work on the list that comes out (cmd/list_args.go).
// Expressions without such an operation are not touched, lists that are the arguments of a function
// (HypergeometricPFQ([1], [2], x)) included.
//
// A symbol stands for a number. In subs the values are put in before anything is calculated, so a symbol
// that gets a matrix is one by then, at the place where it was written.

// ListCalculation is the value of an expression that holds operations on lists.
type ListCalculation struct {
	Text string
	// Conditions are what the value needs, "a*d - b*c != 0" for an inverse.
	Conditions []string
	// Needs are the parts of the input that may be without a value somewhere, 1/x of dot([x],[1/x]). The
	// input has no value where one of them has none, also when Text no longer shows it.
	Needs []string
	value ast.Expr
}

const (
	// listMaxNodes bounds the size of one entry.
	listMaxNodes = 1 << 16
	// listFormNodes is the size up to which an entry is brought to its normal form.
	listFormNodes = 1 << 15
	// listFormPower is the largest power of a sum that the normal form multiplies out.
	listFormPower = 16
	// listMaxPower bounds the exponent of a power of a matrix.
	listMaxPower = 1 << 20
)

// CalculateListsString calculates the operations on lists in expr. It is nil when there are none, or when
// expr cannot be read or has no value anywhere, which the command then reports itself.
func CalculateListsString(expr string) (*ListCalculation, error) {
	return calculateListsIn(expr, false)
}

func calculateListsIn(expr string, plain bool) (*ListCalculation, error) {
	if !strings.Contains(expr, "[") && !strings.Contains(strings.ToLower(expr), "table") {
		return nil, nil
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil || !holdsListOperation(parsed) || checkExprDefinedSomewhere(parsed) != nil {
		return nil, nil
	}
	return calculateLists(parsed, plain)
}

// SubsListsString is SubsArithmeticString, except that operations on lists are calculated once the values
// are in. calculated is nil when there were none.
func SubsListsString(expr string, bindings map[string]string) (text string, calculated *ListCalculation, err error) {
	substituted, err := substituteBindings(expr, bindings)
	if err != nil {
		return "", nil, err
	}
	if !holdsListOperation(substituted) {
		text, err = SubsArithmeticString(expr, bindings)
		return text, nil, err
	}
	if err := checkExprDefinedSomewhere(substituted); err != nil {
		return "", nil, err // 0*(1/0) is not 0
	}
	if calculated, err = calculateLists(substituted, false); err != nil {
		return "", nil, err
	}
	return calculated.Text, calculated, nil
}

func calculateLists(e ast.Expr, plain bool) (*ListCalculation, error) {
	c := &listCalculator{seen: map[string]bool{}, plain: plain}
	v, err := c.value(e)
	if err != nil {
		return nil, err
	}
	out := v.expr()
	return &ListCalculation{Text: ast.Format(out), Conditions: c.conditions, Needs: c.needs, value: out}, nil
}

// CalculateListsAt calculates the operations on lists in expr with the values of its symbols put in first.
// The rank of [[x]] is 0 at x = 0, where the condition of the general value does not hold.
func CalculateListsAt(expr string, point map[string]Coordinate) (*ListCalculation, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	at := (&digitsRun{point: point}).putPoint(parsed, false)
	if err := checkExprDefinedSomewhere(at); err != nil {
		return nil, err
	}
	digitsExact.Lock()
	defer digitsExact.Unlock()
	return calculateLists(at, false)
}

// mayLackValue reports an expression that a number could make undefined: one with a division, a power whose
// exponent is not a whole number from 0 on, or a function.
func mayLackValue(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return mayLackValue(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryDiv:
			if z, _, ok := evalGaussianLiteral(n.Right); !ok || z.re.Sign() == 0 && z.im.Sign() == 0 {
				return true
			}
		case ast.BinaryPow:
			if k, whole := spSmallInteger(n.Right); !whole || k < 0 {
				return true
			}
		}
		return mayLackValue(n.Left) || mayLackValue(n.Right)
	case *ast.CallExpr:
		return true
	}
	return false
}

// SimplifyListEntryString is SimplifyExactString for an entry that was calculated. A result that is longer,
// or only has the letters of the entry in another order, is no simplification: the entry then stays as
// calculated, d/(a*d - b*c) as inverse writes it.
func SimplifyListEntryString(entry string) (string, error) {
	result, _, err := SimplifyListEntryWithin(entry, 0)
	return result, err
}

// SimplifyListEntryWithin is SimplifyListEntryString with the time limit of SimplifyExactWithin.
func SimplifyListEntryWithin(entry string, limit time.Duration) (string, bool, error) {
	result, stopped, err := SimplifyExactWithin(entry, limit)
	if err != nil {
		return result, stopped, err
	}
	was, is := sortedLetters(entry), sortedLetters(result)
	if len(is) > len(was) || is == was {
		return TidyDisplayString(entry), stopped, nil
	}
	return result, stopped, nil
}

func sortedLetters(text string) string {
	letters := []rune(strings.Join(strings.Fields(text), ""))
	slices.Sort(letters)
	return string(letters)
}

// IsMatrixString reports whether expr is a matrix literal: a list of rows of equal length.
func IsMatrixString(expr string) bool {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return false
	}
	list, isCall := parsed.(*ast.CallExpr)
	if !isCall || !ast.IsListCall(list) {
		return false
	}
	_, ok := diffMatrixRows(list)
	return ok
}

// ---- what is an operation on a list ----

// listTakers are the functions whose arguments may be lists, beside those without a definition.
var listTakers = func() map[string]bool {
	names := map[string]bool{}
	for _, n := range strings.Fields(`hypergeometric hypergeometricpfq meijerg list matrix rootof rootsum residue
		sum product int integrate integral limit diff derivative subst unintegrable cannotintegrate hold`) {
		names[n] = true
	}
	return names
}()

// listNumberFunction reports a function of this program that takes numbers only.
func listNumberFunction(call *ast.CallExpr) bool {
	if call.Callee == nil || ast.IsDerivativeCall(call) || ast.IsPiecewiseCall(call) || ast.IsCondition(call) {
		return false
	}
	name := strings.ToLower(call.Callee.Name)
	return diffProgramFunctions[name] && !listTakers[name]
}

// listValued reports an expression that is a list by its form.
func listValued(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return listValued(n.Expr)
	case *ast.BinaryExpr:
		return listValued(n.Left) || listValued(n.Right)
	case *ast.CallExpr:
		if ast.IsListCall(n) {
			return true
		}
		switch listMaker(n) {
		case "table", "map", "select":
			return true
		case ast.ItemHead: // that of a matrix is one
			return listValued(n.Args[0]) && !flatList(n.Args[0])
		}
		if f, ok := listFunctionOf(n); ok && f.list {
			return slices.ContainsFunc(n.Args, listValued)
		}
		if ast.IsPiecewiseCall(n) {
			for _, one := range ast.PiecewiseCases(n) {
				if listValued(one.Value) {
					return true
				}
			}
		}
	}
	return false
}

// holdsListOperation reports whether there is something to calculate in e.
func holdsListOperation(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return listValued(n.Expr) || holdsListOperation(n.Expr)
	case *ast.BinaryExpr:
		return listValued(n) || holdsListOperation(n.Left) || holdsListOperation(n.Right)
	case *ast.CallExpr:
		if listMaker(n) != "" {
			return true
		}
		number := listNumberFunction(n)
		if _, ok := listFunctionOf(n); ok {
			number = true
		}
		for _, a := range n.Args {
			if number && listValued(a) || holdsListOperation(a) {
				return true
			}
		}
	}
	return false
}

// ---- values ----

type listKind int

const (
	listNumber listKind = iota // one expression
	listVector
	listMatrix
	listOther // a list that is neither: rows of different lengths, an empty list
)

type listValue struct {
	kind listKind
	e    ast.Expr     // of a number, and of listOther
	rows [][]ast.Expr // of a matrix; of a vector its entries are rows[0]
}

func numberValue(e ast.Expr) listValue { return listValue{kind: listNumber, e: e} }

func vectorValue(entries []ast.Expr) listValue {
	return listValue{kind: listVector, rows: [][]ast.Expr{entries}}
}

func matrixValue(rows [][]ast.Expr) listValue { return listValue{kind: listMatrix, rows: rows} }

func (v listValue) expr() ast.Expr {
	switch v.kind {
	case listVector:
		return ast.NewCall(ast.ListHead, v.rows[0]...)
	case listMatrix:
		rows := make([]ast.Expr, len(v.rows))
		for i, row := range v.rows {
			rows[i] = ast.NewCall(ast.ListHead, row...)
		}
		return ast.NewCall(ast.ListHead, rows...)
	}
	return v.e
}

// size is "a 2 by 3 matrix", for a reason.
func (v listValue) size() string {
	switch v.kind {
	case listVector:
		return "a vector with " + countOf(len(v.rows[0]), "entry", "entries")
	case listMatrix:
		return fmt.Sprintf("a %s matrix", v.by())
	case listOther:
		return "a list that is neither a vector nor a matrix, " + briefText(v.e)
	}
	if _, _, isNumber := evalGaussianLiteral(v.e); isNumber {
		return "the number " + briefText(v.e)
	}
	return briefText(v.e) + ", which stands for a number"
}

func (v listValue) by() string { return fmt.Sprintf("%d by %d", len(v.rows), len(v.rows[0])) }

func countOf(n int, one, many string) string {
	if n == 1 {
		return "1 " + one
	}
	return fmt.Sprintf("%d %s", n, many)
}

func briefText(e ast.Expr) string {
	text := []rune(ast.Format(e))
	if len(text) > 60 {
		return string(text[:57]) + "..."
	}
	return string(text)
}

// ---- the calculator ----

type listCalculator struct {
	plain      bool // entries keep their form (CalculateListsPlainString)
	conditions []string
	needs      []string // ListCalculation.Needs
	seen       map[string]bool
}

// need records a number of the calculation that may be without a value.
func (c *listCalculator) need(e ast.Expr) {
	if !mayLackValue(e) {
		return
	}
	if text := ast.Format(e); !c.seen[text] {
		c.seen[text] = true
		c.needs = append(c.needs, text)
	}
}

func (c *listCalculator) require(conditions []string) {
	for _, condition := range conditions {
		if !c.seen[condition] {
			c.seen[condition] = true
			c.conditions = append(c.conditions, condition)
		}
	}
}

func (c *listCalculator) value(e ast.Expr) (listValue, error) {
	v, err := c.valueOf(e)
	if err == nil && v.kind == listNumber {
		c.need(v.e)
	}
	return v, err
}

func (c *listCalculator) valueOf(e ast.Expr) (listValue, error) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		v, err := c.value(n.Expr)
		if err != nil {
			return v, err
		}
		switch {
		case v.kind == listNumber:
			return numberValue(&ast.UnaryExpr{Op: n.Op, Expr: v.e}), nil
		case v.kind == listOther:
			return v, fmt.Errorf("%s has no negative: it is %s", briefText(n.Expr), v.size())
		case n.Op == ast.UnaryMinus:
			return c.each(v, listNegative)
		}
		return v, nil
	case *ast.BinaryExpr:
		l, err := c.value(n.Left)
		if err != nil {
			return l, err
		}
		r, err := c.value(n.Right)
		if err != nil {
			return r, err
		}
		if l.kind == listNumber && r.kind == listNumber {
			return numberValue(&ast.BinaryExpr{Op: n.Op, Left: l.e, Right: r.e}), nil
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return c.sum(n.Op, l, r)
		case ast.BinaryMul:
			return c.product(l, r)
		case ast.BinaryDiv:
			return c.quotient(l, r)
		case ast.BinaryPow:
			return c.power(l, r)
		}
		return l, fmt.Errorf("%s: the operation is not defined for lists", briefText(e))
	case *ast.CallExpr:
		return c.call(n)
	}
	return numberValue(e), nil
}

func (c *listCalculator) call(n *ast.CallExpr) (listValue, error) {
	if name := listMaker(n); name != "" {
		return c.makeList(name, n)
	}
	args := make([]listValue, len(n.Args))
	for i, a := range n.Args {
		var err error
		if args[i], err = c.value(a); err != nil {
			return args[i], err
		}
	}
	if ast.IsListCall(n) {
		return listLiteral(args), nil
	}
	if f, ok := listFunctionOf(n); ok {
		if v, done, err := c.listFunctionCall(n.Callee.Name, f, args); done {
			return v, err
		}
	}
	number := listNumberFunction(n)
	out := &ast.CallExpr{Callee: n.Callee, Args: make([]ast.Expr, len(args))}
	for i, a := range args {
		if number && a.kind != listNumber {
			if a.kind == listMatrix && strings.EqualFold(n.Callee.Name, "exp") {
				return a, fmt.Errorf("exp is not defined for a list: the argument is %s. The exponential of a matrix M is given by the command matrixexp --matrix M", a.size())
			}
			return a, fmt.Errorf("%s is not defined for a list: the argument is %s", n.Callee.Name, a.size())
		}
		if a.kind != listNumber && ast.IsPiecewiseCall(n) {
			return a, errors.New("calculations with a function by cases whose values are lists are not supported")
		}
		out.Args[i] = a.expr()
	}
	return numberValue(out), nil
}

// listLiteral is the vector, the matrix, or the other list with these entries.
func listLiteral(entries []listValue) listValue {
	exprs := make([]ast.Expr, len(entries))
	numbers, rows := 0, make([][]ast.Expr, 0, len(entries))
	for i, entry := range entries {
		exprs[i] = entry.expr()
		switch entry.kind {
		case listNumber:
			numbers++
		case listVector:
			if len(rows) == 0 || len(rows[0]) == len(entry.rows[0]) {
				rows = append(rows, entry.rows[0])
			}
		}
	}
	switch {
	case len(entries) > 0 && numbers == len(entries):
		return vectorValue(exprs)
	case len(entries) > 0 && len(rows) == len(entries):
		return matrixValue(rows)
	}
	return listValue{kind: listOther, e: ast.NewCall(ast.ListHead, exprs...)}
}

// each applies f to every entry.
func (c *listCalculator) each(v listValue, f func(ast.Expr) ast.Expr) (listValue, error) {
	rows := make([][]ast.Expr, len(v.rows))
	for i, row := range v.rows {
		rows[i] = make([]ast.Expr, len(row))
		for j, entry := range row {
			rows[i][j] = f(entry)
		}
	}
	return listValue{kind: v.kind, rows: rows}, nil
}

func (c *listCalculator) sum(op ast.BinaryOp, l, r listValue) (listValue, error) {
	what := "sum"
	if op == ast.BinarySub {
		what = "difference"
	}
	if l.kind == listNumber || r.kind == listNumber || l.kind == listOther || r.kind == listOther {
		return l, fmt.Errorf("the %s of %s and %s is not defined", what, l.size(), r.size())
	}
	if l.kind != r.kind || len(l.rows) != len(r.rows) || len(l.rows[0]) != len(r.rows[0]) {
		return l, fmt.Errorf("the %s of %s and %s is not defined: the sizes must be equal", what, l.size(), r.size())
	}
	rows := make([][]ast.Expr, len(l.rows))
	for i := range rows {
		rows[i] = make([]ast.Expr, len(l.rows[i]))
		for j := range rows[i] {
			var err error
			if rows[i][j], err = c.tidy(listAdd(op, l.rows[i][j], r.rows[i][j])); err != nil {
				return l, err
			}
		}
	}
	return listValue{kind: l.kind, rows: rows}, nil
}

func (c *listCalculator) product(l, r listValue) (listValue, error) {
	switch {
	case l.kind == listOther || r.kind == listOther:
		return l, fmt.Errorf("the product of %s and %s is not defined", l.size(), r.size())
	case l.kind == listNumber:
		return c.each(r, func(entry ast.Expr) ast.Expr { return c.multiply(l.e, entry) })
	case r.kind == listNumber:
		return c.each(l, func(entry ast.Expr) ast.Expr { return c.multiply(r.e, entry) })
	case l.kind == listVector && r.kind == listVector:
		return l, fmt.Errorf("the product of two vectors with * is not defined (%s and %s): dot(u, v) is their dot product and cross(u, v) their cross product",
			l.size(), r.size())
	}
	// A vector is a row to the left of a matrix and a column to the right of one.
	left, right := l.rows, r.rows
	leftBy, rightBy := l.by(), r.by()
	if r.kind == listVector {
		right = make([][]ast.Expr, len(r.rows[0]))
		for i, entry := range r.rows[0] {
			right[i] = []ast.Expr{entry}
		}
		rightBy = fmt.Sprintf("%d by 1", len(right))
	}
	if len(left[0]) != len(right) {
		return l, fmt.Errorf("the product of %s and %s is not defined: %s times %s needs as many columns on the left as rows on the right",
			l.size(), r.size(), leftBy, rightBy)
	}
	rows, err := c.matrixProduct(left, right)
	if err != nil {
		return l, err
	}
	switch {
	case l.kind == listVector:
		return vectorValue(rows[0]), nil
	case r.kind == listVector:
		column := make([]ast.Expr, len(rows))
		for i, row := range rows {
			column[i] = row[0]
		}
		return vectorValue(column), nil
	}
	return matrixValue(rows), nil
}

func (c *listCalculator) quotient(l, r listValue) (listValue, error) {
	switch {
	case r.kind == listMatrix:
		return l, fmt.Errorf("division by %s is not defined: multiply by its inverse, A^(-1), on the side that is meant", r.size())
	case r.kind != listNumber:
		return l, fmt.Errorf("division by %s is not defined", r.size())
	case l.kind == listOther:
		return l, fmt.Errorf("the quotient of %s and %s is not defined", l.size(), r.size())
	case exprIsIdenticallyZero(r.e):
		return l, fmt.Errorf("division by zero: %s is divided by %s", l.size(), briefText(r.e))
	}
	c.need(listDivide(listInteger(1), r.e))
	return c.each(l, func(entry ast.Expr) ast.Expr { return listDivide(entry, r.e) })
}

func (c *listCalculator) power(base, exponent listValue) (listValue, error) {
	switch {
	case exponent.kind != listNumber:
		return base, fmt.Errorf("a power whose exponent is %s is not defined", exponent.size())
	case base.kind == listVector:
		return base, fmt.Errorf("a power of %s is not defined: dot(v, v) is the sum of the squares of its entries", base.size())
	case base.kind == listOther:
		return base, fmt.Errorf("a power of %s is not defined", base.size())
	case len(base.rows) != len(base.rows[0]):
		return base, fmt.Errorf("a power of %s is not defined: the matrix must be square", base.size())
	}
	_, z := foldNumbers(exponent.e)
	if z == nil && holdsAnySymbol(exponent.e) {
		return c.symbolicPower(base, exponent)
	}
	if z == nil || z.im.Sign() != 0 || !z.re.IsInt() {
		return base, fmt.Errorf("the power %s of a matrix is not supported: the exponent must be a whole number", briefText(exponent.e))
	}
	n := z.re.Num()
	if n.BitLen() > 20 {
		return base, fmt.Errorf("the power %s of a matrix is not supported: the exponent is limited to %d", n, listMaxPower)
	}
	rows, k := base.rows, int(n.Int64())
	if k < 0 {
		var err error
		if rows, err = c.inverse(base); err != nil {
			return base, err
		}
		k = -k
	}
	out := listIdentity(len(rows))
	for first := true; k > 0; k >>= 1 {
		var err error
		if k&1 == 1 {
			if first {
				out, first = rows, false
			} else if out, err = c.matrixProduct(out, rows); err != nil {
				return base, err
			}
		}
		if k > 1 {
			if rows, err = c.matrixProduct(rows, rows); err != nil {
				return base, err
			}
		}
	}
	return matrixValue(out), nil
}

// symbolicPower is a power whose exponent is an expression in symbols that stands for a whole number.
func (c *listCalculator) symbolicPower(base, exponent listValue) (listValue, error) {
	power, err := MatrixPowerString(ast.Format(base.expr()), ast.Format(exponent.e))
	if err != nil {
		return base, fmt.Errorf("the power %s of a matrix: %w", briefText(exponent.e), err)
	}
	c.require(power.Conditions)
	rows, err := listRead(power.Matrix)
	if err != nil {
		return base, err
	}
	return matrixValue(rows), nil
}

// inverse is the inverse as the command of that name gives it, with its conditions.
func (c *listCalculator) inverse(m listValue) ([][]ast.Expr, error) {
	if len(m.rows) != len(m.rows[0]) {
		return nil, fmt.Errorf("%s has no inverse: the matrix must be square", m.size())
	}
	inverse, err := MatrixInverseExact(ast.Format(m.expr()))
	if errors.Is(err, ErrExactSingular) {
		return nil, errListSingular(m.size() + " has no inverse: it is singular, its determinant is 0")
	}
	if err != nil {
		return nil, fmt.Errorf("the inverse of %s: %w", m.size(), err)
	}
	c.require(inverse.Conditions)
	return listRead(inverse.Matrix)
}

// errListSingular is the reason that a matrix has no inverse. It is ErrExactSingular.
type errListSingular string

func (e errListSingular) Error() string        { return string(e) }
func (e errListSingular) Is(target error) bool { return target == ErrExactSingular }

func listRead(rows [][]string) ([][]ast.Expr, error) {
	out := make([][]ast.Expr, len(rows))
	for i, row := range rows {
		out[i] = make([]ast.Expr, len(row))
		for j, text := range row {
			entry, err := parseStandaloneExpr(text)
			if err != nil {
				return nil, fmt.Errorf("the entry %s could not be read back: %w", text, err)
			}
			out[i][j] = entry
		}
	}
	return out, nil
}

func listIdentity(n int) [][]ast.Expr {
	rows := make([][]ast.Expr, n)
	for i := range rows {
		rows[i] = make([]ast.Expr, n)
		for j := range rows[i] {
			rows[i][j] = listInteger(0)
			if i == j {
				rows[i][j] = listInteger(1)
			}
		}
	}
	return rows
}

func (c *listCalculator) matrixProduct(left, right [][]ast.Expr) ([][]ast.Expr, error) {
	rows := make([][]ast.Expr, len(left))
	for i := range left {
		rows[i] = make([]ast.Expr, len(right[0]))
		for j := range rows[i] {
			var sum ast.Expr = listInteger(0)
			for k := range right {
				sum = listAdd(ast.BinaryAdd, sum, c.multiply(left[i][k], right[k][j]))
			}
			var err error
			if rows[i][j], err = c.tidy(sum); err != nil {
				return nil, err
			}
		}
	}
	return rows, nil
}

// ---- arithmetic on entries ----

func listInteger(n int64) *ast.NumberLiteral { return ast.NewNumberLiteral(big.NewRat(n, 1)) }

func listIsNumber(e ast.Expr, n int64) bool {
	z, _, ok := evalGaussianLiteral(e)
	return ok && z.im.Sign() == 0 && z.re.IsInt() && z.re.Num().IsInt64() && z.re.Num().Int64() == n
}

// evalGaussianLiteral is evalGaussianConstant for an expression without powers, so that it stays small.
func evalGaussianLiteral(e ast.Expr) (gaussianRat, bool, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return evalGaussianConstant(n)
	case *ast.UnaryExpr:
		switch n.Expr.(type) {
		case *ast.NumberLiteral, *ast.ComplexLiteral:
			return evalGaussianConstant(n)
		}
	}
	return gaussianRat{}, false, false
}

func listNegative(e ast.Expr) ast.Expr {
	folded, _ := foldNumbers(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e})
	return folded
}

func listAdd(op ast.BinaryOp, a, b ast.Expr) ast.Expr {
	switch {
	case listIsNumber(b, 0):
		return a
	case listIsNumber(a, 0) && op == ast.BinarySub:
		return listNegative(b)
	case listIsNumber(a, 0):
		return b
	}
	return listOperation(op, a, b)
}

func listMultiply(a, b ast.Expr) ast.Expr {
	switch {
	case listIsNumber(a, 0) || listIsNumber(b, 0):
		return listInteger(0)
	case listIsNumber(a, 1):
		return b
	case listIsNumber(b, 1):
		return a
	}
	return listOperation(ast.BinaryMul, a, b)
}

// multiply is listMultiply, but 0*(1/x) keeps its form where entries do: it is no number at x = 0.
func (c *listCalculator) multiply(a, b ast.Expr) ast.Expr {
	if c.plain && (listIsNumber(a, 0) && mayLackValue(b) || listIsNumber(b, 0) && mayLackValue(a)) {
		return &ast.BinaryExpr{Op: ast.BinaryMul, Left: a, Right: b}
	}
	return listMultiply(a, b)
}

func listDivide(a, b ast.Expr) ast.Expr {
	switch {
	case listIsNumber(a, 0):
		return listInteger(0)
	case listIsNumber(b, 1):
		return a
	}
	return listOperation(ast.BinaryDiv, a, b)
}

// listOperation is a op b, a number when both are.
func listOperation(op ast.BinaryOp, a, b ast.Expr) ast.Expr {
	l, _, okL := evalGaussianLiteral(a)
	r, _, okR := evalGaussianLiteral(b)
	if okL && okR {
		if z, ok := numberOperation(op, l, r); ok {
			return numberAST(z)
		}
	}
	return &ast.BinaryExpr{Op: op, Left: a, Right: b}
}

// tidy keeps an entry small from one operation to the next: a constant gets its exact form, and
// anything else is a quotient of polynomials in its symbols and functions, when that is shorter. Both
// are the same function as the entry. An entry that stays too large is an error.
func (c *listCalculator) tidy(e ast.Expr) (ast.Expr, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if max(n.Value.Num().BitLen(), n.Value.Denom().BitLen()) > tidyMaxNumericBits {
			return nil, errListSize
		}
		return e, nil
	case *ast.Symbol, *ast.ComplexLiteral:
		return e, nil
	}
	// x*(1/x) is a constant too, but not at x = 0: a plain entry keeps it.
	if text, ok := exactConstantText(e); ok && !(c.plain && holdsAnySymbol(e)) {
		if value, err := parseStandaloneExpr(text); err == nil {
			return value, nil
		}
	}
	if !c.plain && listNodes(e, listFormNodes) > 0 {
		if value, ok := listNormalForm(e); ok {
			e = value
		}
	}
	if listNodes(e, listMaxNodes) <= 0 {
		return nil, errListSize
	}
	return e, nil
}

var errListSize = errors.New("the entries of the result are too large")

// listNormalForm writes e as a quotient of expanded polynomials, when that is not longer.
func listNormalForm(e ast.Expr) (ast.Expr, bool) {
	c := newExCtx()
	c.silent, c.asPolynomial = 1, true
	polynomial := spPolynomialLeaf(c.g)
	// opaque takes a part as an indeterminate: an identity that holds for it holds for its value.
	opaque := func(text string) (*spPoly, bool, error) {
		i, err := c.g.intern(text, false, true)
		if err != nil {
			return nil, true, err
		}
		return spGen(i), true, nil
	}
	frac, err := spFractionFromAST(e, func(n ast.Expr) (*spPoly, bool, error) {
		if b, ok := n.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			_, plain := b.Left.(*ast.Symbol)
			if k, whole := spSmallInteger(b.Right); !whole || !plain && max(k, -k) > listFormPower {
				return opaque("(" + ast.Format(n) + ")")
			}
		}
		if _, ok := n.(*ast.CallExpr); ok {
			return opaque(ast.Format(n))
		}
		if _, ok := n.(*ast.ComplexLiteral); ok {
			p, err := spFromAST(n, c.g, true)
			return p, true, err
		}
		return polynomial(n)
	})
	if err != nil || frac.den.isZero() {
		return nil, false
	}
	if gi, ok := c.g.index["i"]; ok {
		frac.num, frac.den = frac.num.reduceImaginaryUnit(gi), frac.den.reduceImaginaryUnit(gi)
		if frac.den.isZero() {
			return nil, false
		}
	}
	value, err := parseStandaloneExpr(c.format(NewRationalFunc(spToPolyMV(frac.num, c.g), spToPolyMV(frac.den, c.g))))
	if err != nil || listNodes(value, listMaxNodes) < listNodes(e, listMaxNodes) {
		return nil, false
	}
	return value, true
}

// listNodes is budget less the number of nodes of e; it stops at 0.
func listNodes(e ast.Expr, budget int) int {
	if budget--; budget <= 0 {
		return 0
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return listNodes(n.Expr, budget)
	case *ast.BinaryExpr:
		return listNodes(n.Right, listNodes(n.Left, budget))
	case *ast.CallExpr:
		for _, a := range n.Args {
			budget = listNodes(a, budget)
		}
	}
	return budget
}
