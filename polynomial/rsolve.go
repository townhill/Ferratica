package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// The rsolve command: one linear recurrence for a sequence a(n), with polynomial coefficients, with or without initial values.
//
// The equation is read as sum_j c_j(n)*a(n+j) + r(n) = 0, multiplied by the denominators of the c_j and moved so that the lowest shift is
// 0. recurrence_solve.go solves it. The values of the sequence itself are computed exactly from the initial ones, one after the other; a
// zero of the leading coefficient stops that, since the equation then leaves the next value open. The solution is compared with these
// values, also below the index from which the method proves it, and put into the equation.

// RecurrenceSolution is the result of rsolve.
type RecurrenceSolution struct {
	// Solution is a(n) as an expression in n.
	Solution  string
	Constants []string // the free ones, C1, C2, ...
	Order     int
	// Conditions say for which n the solution is proved, and which symbols must not vanish.
	Conditions []string
	// Exceptions are the values, "n = 0: 1", at the smaller indices where the formula fails.
	Exceptions []string
}

// RecurrenceCondition is an initial value a(Index) = Value.
type RecurrenceCondition struct {
	Index int64
	Value string
}

// RecurrenceInputError marks an equation that cannot be read.
type RecurrenceInputError struct{ Err error }

func (e *RecurrenceInputError) Error() string { return e.Err.Error() }
func (e *RecurrenceInputError) Unwrap() error { return e.Err }

const (
	recurrenceMaxShift  = 40
	recurrenceMaxValues = 2000
	recurrenceChecks    = 8
)

// ParseRecurrenceCondition reads "a(0) = 1".
func ParseRecurrenceCondition(condition, sequence string) (RecurrenceCondition, error) {
	bad := fmt.Errorf("the condition %q is not of the form %s(0) = 1", condition, sequence)
	lhs, rhs, ok := splitTopLevelEquality(condition)
	if !ok || strings.TrimSpace(rhs) == "" {
		return RecurrenceCondition{}, bad
	}
	left, err := parseStandaloneExpr(lhs)
	if err != nil {
		return RecurrenceCondition{}, bad
	}
	call, isCall := left.(*ast.CallExpr)
	if !isCall || call.Callee == nil || call.Callee.Name != sequence || len(call.Args) != 1 {
		return RecurrenceCondition{}, bad
	}
	at, known := evalNumericRationalConstant(call.Args[0])
	if !known || !at.IsInt() || !at.Num().IsInt64() {
		return RecurrenceCondition{}, fmt.Errorf("the index in the condition %q is not an integer", condition)
	}
	if _, err := parseStandaloneExpr(rhs); err != nil {
		return RecurrenceCondition{}, fmt.Errorf("cannot read %q in the condition %q: %v", strings.TrimSpace(rhs), condition, err)
	}
	return RecurrenceCondition{Index: at.Num().Int64(), Value: strings.TrimSpace(rhs)}, nil
}

// recurrenceReader splits an expression that is linear in the values of the sequence.
type recurrenceReader struct{ sequence, n string }

func (z *recurrenceReader) holds(e ast.Expr) bool {
	found := false
	mapExprAST(cloneExprAST(e), func(x ast.Expr) ast.Expr {
		switch v := x.(type) {
		case *ast.CallExpr:
			found = found || v.Callee != nil && v.Callee.Name == z.sequence
		case *ast.Symbol:
			found = found || v.Name == z.sequence
		}
		return x
	})
	return found
}

// split gives the coefficients by shift, and the part without the sequence (nil for 0).
func (z *recurrenceReader) split(e ast.Expr) (map[int64]ast.Expr, ast.Expr, error) {
	if !z.holds(e) {
		return nil, e, nil
	}
	scaled := func(parts map[int64]ast.Expr, rest ast.Expr, f func(ast.Expr) ast.Expr) (map[int64]ast.Expr, ast.Expr, error) {
		for j, c := range parts {
			parts[j] = f(c)
		}
		if rest != nil {
			rest = f(rest)
		}
		return parts, rest, nil
	}
	switch v := e.(type) {
	case *ast.CallExpr:
		if v.Callee == nil || v.Callee.Name != z.sequence {
			return nil, nil, fmt.Errorf("the equation is not linear in %s: %s", z.sequence, ast.Format(e))
		}
		if len(v.Args) != 1 {
			return nil, nil, &RecurrenceInputError{fmt.Errorf("%s takes one index: %s", z.sequence, ast.Format(e))}
		}
		slope, offset, ok := linearIn(v.Args[0], z.n)
		one, isNumber := evalNumericRationalConstant(slope)
		by, isShift := evalNumericRationalConstant(offset)
		if !ok || !isNumber || !isShift || one.Cmp(big.NewRat(1, 1)) != 0 || !by.IsInt() {
			return nil, nil, fmt.Errorf("the index of %s is not %s plus an integer", ast.Format(e), z.n)
		}
		if by.Num().CmpAbs(big.NewInt(recurrenceMaxShift)) > 0 {
			return nil, nil, fmt.Errorf("the shift of %s is too large", ast.Format(e))
		}
		return map[int64]ast.Expr{by.Num().Int64(): sumIntLiteral(1)}, nil, nil
	case *ast.UnaryExpr:
		parts, rest, err := z.split(v.Expr)
		if err != nil || v.Op != ast.UnaryMinus {
			return parts, rest, err
		}
		return scaled(parts, rest, negateExpr)
	case *ast.BinaryExpr:
		inLeft, inRight := z.holds(v.Left), z.holds(v.Right)
		switch {
		case v.Op == ast.BinaryAdd || v.Op == ast.BinarySub:
			parts, rest, err := z.split(v.Left)
			if err != nil {
				return nil, nil, err
			}
			more, other, err := z.split(v.Right)
			if err != nil {
				return nil, nil, err
			}
			if v.Op == ast.BinarySub {
				more, other, _ = scaled(more, other, negateExpr)
			}
			if parts == nil {
				parts = map[int64]ast.Expr{}
			}
			for j, c := range more {
				if parts[j] != nil {
					c = ast.NewAdd(parts[j], c)
				}
				parts[j] = c
			}
			if rest == nil {
				rest = other
			} else if other != nil {
				rest = ast.NewAdd(rest, other)
			}
			return parts, rest, nil
		case v.Op == ast.BinaryMul && !(inLeft && inRight):
			with, by := v.Left, v.Right
			if inRight {
				with, by = by, with
			}
			parts, rest, err := z.split(with)
			if err != nil {
				return nil, nil, err
			}
			return scaled(parts, rest, func(c ast.Expr) ast.Expr { return ast.NewMul(by, c) })
		case v.Op == ast.BinaryDiv && !inRight:
			parts, rest, err := z.split(v.Left)
			if err != nil {
				return nil, nil, err
			}
			return scaled(parts, rest, func(c ast.Expr) ast.Expr { return ast.NewDiv(c, v.Right) })
		}
	case *ast.Symbol:
		return nil, nil, &RecurrenceInputError{fmt.Errorf("%s stands without an index: write %s(%s)", z.sequence, z.sequence, z.n)}
	}
	return nil, nil, fmt.Errorf("the equation is not linear in %s: %s", z.sequence, ast.Format(e))
}

// readRecurrenceEquation is the left side minus the right one.
func readRecurrenceEquation(equation, sequence, n string) (ast.Expr, error) {
	sides := []string{equation}
	if lhs, rhs, ok := splitTopLevelEquality(equation); ok {
		sides = []string{lhs, rhs}
	}
	var parsed []ast.Expr
	for _, side := range sides {
		e, err := parseStandaloneExpr(side)
		if err != nil {
			return nil, &RecurrenceInputError{fmt.Errorf("cannot read %q: %v", strings.TrimSpace(side), err)}
		}
		parsed = append(parsed, e)
	}
	e := parsed[0]
	if len(parsed) == 2 {
		e = ast.NewSub(e, parsed[1])
	}
	if !(&recurrenceReader{sequence, n}).holds(e) {
		return nil, &RecurrenceInputError{fmt.Errorf("the equation does not hold the sequence %s(%s)", sequence, n)}
	}
	return e, nil
}

// recurrenceValues are the values of a sequence from first on.
type recurrenceValues struct {
	r       *linearRecurrence
	excused packedPoly // the denominators that were multiplied out: the equation says nothing where they vanish
	first   int64
	known   map[int64]*RationalFunc
	next    int64
}

func (v *recurrenceValues) at(m int64) (*RationalFunc, error) {
	names := v.r.names
	if m < v.first {
		return nil, fmt.Errorf("no value is given for %s = %d", names[0], m)
	}
	if m-v.first > recurrenceMaxValues {
		return nil, errors.New("the index is too far from the initial values")
	}
	coefficient := func(p packedPoly, i int64) *RationalFunc {
		return NewRationalFunc(substitutedInteger(p.polyMV(names), names[0], i), polyOne)
	}
	order := int64(v.r.order())
	for ; v.next <= m; v.next++ {
		if v.known[v.next] != nil {
			continue
		}
		i := v.next - order
		lead := coefficient(v.r.a[order], i)
		if i < v.first || lead.IsZero() || coefficient(v.excused, i).IsZero() {
			return nil, fmt.Errorf("the equation does not determine the value at %s = %d", names[0], v.next)
		}
		sum := rationalZero
		for _, b := range v.r.b {
			c, err := b.value(i, names)
			if err != nil {
				return nil, err
			}
			sum = sum.Add(c)
		}
		for j := int64(0); j < order; j++ {
			sum = sum.Sub(coefficient(v.r.a[j], i).Mul(v.known[i+j]))
		}
		v.known[v.next] = sum.Div(lead).Simplify()
	}
	return v.known[m], nil
}

// RSolveString solves a linear recurrence for the sequence a of n.
func RSolveString(equation, sequence, n string, conditions []RecurrenceCondition) (*RecurrenceSolution, error) {
	e, err := readRecurrenceEquation(equation, sequence, n)
	if err != nil {
		return nil, err
	}
	reader := &recurrenceReader{sequence, n}
	parts, rest, err := reader.split(e)
	if err != nil {
		return nil, err
	}
	z := newHyperReader("rsolveindex", n)
	coefficients := map[int64]*RationalFunc{}
	var shifts []int64
	cleared := rationalOne
	for j, c := range parts {
		rf, err := z.rational(c)
		if err != nil {
			if !z.free(c) {
				return nil, fmt.Errorf("the coefficient %s is not a rational function of %s", ast.Format(c), n)
			}
			if c, err = z.constant(c); err != nil {
				return nil, err
			}
			if rf, err = z.rational(c); err != nil {
				return nil, err
			}
		}
		if rf = rf.Simplify(); rf.IsZero() {
			continue
		}
		coefficients[j] = rf
		shifts = append(shifts, j)
		cleared = cleared.Mul(NewRationalFunc(cleared.Mul(rf).Simplify().Den, polyOne)).Simplify()
	}
	if len(shifts) == 0 {
		return nil, fmt.Errorf("the sequence %s drops out of the equation", sequence)
	}
	slices.Sort(shifts)
	var right []*hyperTerm
	if rest != nil {
		if right, err = z.read(rest); err != nil {
			return nil, fmt.Errorf("the part without %s is not a sum of hypergeometric terms: %w", sequence, err)
		}
	}
	values := map[int64]*RationalFunc{}
	for _, c := range conditions {
		e, err := parseStandaloneExpr(c.Value)
		if err != nil {
			return nil, &RecurrenceInputError{err}
		}
		if containsVariable(e, n) || reader.holds(e) {
			return nil, fmt.Errorf("the initial value %s is not a constant", c.Value)
		}
		v, err := z.rational(e)
		if err != nil {
			name, err := z.constant(e)
			if err != nil {
				return nil, err
			}
			if v, err = z.rational(name); err != nil {
				return nil, err
			}
		}
		v = v.Simplify()
		if old := values[c.Index]; old != nil && !old.Sub(v).Simplify().IsZero() {
			return nil, fmt.Errorf("two different values are given for %s(%d)", sequence, c.Index)
		}
		values[c.Index] = v
	}

	// The coefficients as polynomials, a common integer multiple for all.
	low, high := shifts[0], shifts[len(shifts)-1]
	r := &linearRecurrence{names: z.names, a: make([]packedPoly, high-low+1)}
	common := big.NewInt(1)
	read := map[int64]packedPoly{}
	dens := map[int64]*big.Int{}
	for j, c := range coefficients {
		whole := c.Mul(cleared).Simplify()
		number, constant := polyConstantValue(whole.Den)
		p, den, ok := readHyperPoly(whole.Num, "rsolveindex", z.names)
		if !constant || !ok || len(p) != 1 {
			return nil, errors.New("internal error: a coefficient is not a polynomial")
		}
		// whole = p/(den*number)
		read[j] = p[0].scale(number.Denom())
		dens[j] = new(big.Int).Mul(den, number.Num())
		common = lcmBig(common, new(big.Int).Abs(dens[j]))
	}
	for j, p := range read {
		r.a[j-low] = p.scale(new(big.Int).Quo(common, dens[j])).shifted(0, -low)
	}
	clearing, _, ok := readHyperPoly(cleared.Num, "rsolveindex", z.names)
	if !ok || len(clearing) != 1 {
		return nil, errors.New("internal error: the denominators cannot be read")
	}
	excused := clearing[0].shifted(0, -low)
	by := cleared.Mul(NewRationalConst(new(big.Rat).SetInt(common))).Neg()
	for _, t := range right {
		form, err := t.product(z.names)
		if err != nil {
			return nil, err
		}
		if form, err = form.scaled(by).shifted(-low, z.names); err != nil {
			return nil, err
		}
		r.b = append(r.b, form)
	}
	r.b = hyperCombined(r.b)
	out := &RecurrenceSolution{Order: r.order()}

	first := int64(0)
	if len(values) > 0 {
		first = slices.Min(sortedIndices(values))
	}
	var sequenceValues *recurrenceValues
	if len(values) > 0 && r.order() > 0 {
		for i := int64(0); i < int64(r.order()); i++ {
			if values[first+i] == nil {
				return nil, fmt.Errorf("a recurrence of order %d needs %d initial values at consecutive indices, or none for the general solution; %s(%d) is missing",
					r.order(), r.order(), sequence, first+i)
			}
		}
		sequenceValues = &recurrenceValues{r: r, excused: excused, first: first, known: map[int64]*RationalFunc{}, next: first}
		for i := int64(0); i < int64(r.order()); i++ {
			sequenceValues.known[first+i] = values[first+i]
		}
	}
	d := hyperDomain{from: first}
	if err := d.nonzero(excused, z.names); err != nil {
		return nil, err
	}
	var valueAt func(int64) (*RationalFunc, error)
	if sequenceValues != nil {
		valueAt = sequenceValues.at
		for _, index := range sortedIndices(values) {
			v, err := valueAt(index)
			if err != nil {
				return nil, err
			}
			if !v.Sub(values[index]).Simplify().IsZero() {
				return nil, fmt.Errorf("no solution has all the given values: %s(%d) would be %s", sequence, index, z.restoredText(v.String()))
			}
		}
	}
	solved, err := r.solve(d.from, valueAt)
	if err != nil {
		return nil, err
	}
	if solved.noClosedForm {
		return nil, errors.New("no hypergeometric term solves the recurrence, which is proved; other solutions are not looked for")
	}
	if r.order() == 0 {
		for _, index := range sortedIndices(values) {
			if equal, known := textEquals(solved.text, z.names, index, values[index]); !equal || !known {
				return nil, fmt.Errorf("the equation does not allow the given value of %s(%d)", sequence, index)
			}
		}
	}
	for _, c := range solved.constants {
		if indexOfString(z.names, c) >= 0 {
			return nil, fmt.Errorf("the symbol %s is used for an arbitrary constant: choose another name for it", c)
		}
	}
	if err := r.check(solved, valueAt); err != nil {
		return nil, err
	}
	from := solved.from
	if valueAt != nil {
		for m := from - 1; m >= first; m-- {
			v, err := valueAt(m)
			if err != nil {
				return nil, err
			}
			if equal, known := textEquals(solved.text, z.names, m, v); !equal || !known {
				for ; m >= first; m-- {
					if v, err := valueAt(m); err == nil {
						out.Exceptions = append(out.Exceptions, fmt.Sprintf("%s = %d: %s", n, m, z.restoredText(v.String())))
					}
				}
				break
			}
			from = m
		}
	}
	out.Solution, out.Constants = z.restoredText(solved.text), solved.constants
	if valueAt != nil || from > 0 {
		out.Conditions = append(out.Conditions, fmt.Sprintf("%s >= %d", n, from))
	}
	return out, nil
}

func sortedIndices(values map[int64]*RationalFunc) []int64 {
	var out []int64
	for i := range values {
		out = append(out, i)
	}
	slices.Sort(out)
	return out
}

// check compares the printed solution with the values of the sequence, and puts it into the equation, with numbers for the free
// constants. The solver has proved the solution symbolically; this covers what is printed. Values that are rational are compared exactly, and
// those with radicals to 20 digits and, at the first indices, by the exact zero test for constants.
func (r *linearRecurrence) check(solved *recurrenceSolution, values func(int64) (*RationalFunc, error)) error {
	failed := errors.New("internal check failed: the solution does not satisfy the recurrence")
	n, text := r.names[0], solved.text
	for i, c := range solved.constants {
		numbered, err := SubsExprString(text, map[string]string{c: fmt.Sprint(2*i + 3)})
		if err != nil {
			return err
		}
		text = numbered
	}
	if values != nil {
		for m := solved.from; m < solved.from+int64(r.order())+recurrenceChecks; m++ {
			want, err := values(m)
			if err != nil {
				return err
			}
			if equal, known := textEquals(text, r.names, m, want); !known {
				return errors.New("the solution could not be checked")
			} else if !equal {
				return failed
			}
			if m < solved.from+int64(r.order()) && len(r.names) == 1 && (strings.Contains(text, "sqrt(") || strings.Contains(text, "i*")) {
				at, err := SubsExprString(text, map[string]string{n: fmt.Sprint(m)})
				if err != nil {
					return err
				}
				if equal, err := systemConstantsEqual(at, want.String()); err == nil && !equal {
					return failed
				}
			}
		}
	}
	// The equation, as one text in n.
	var sum []string
	for j, a := range r.a {
		if a.isZero() {
			continue
		}
		shifted, err := SubsExprString(text, map[string]string{n: fmt.Sprintf("%s+%d", n, j)})
		if err != nil {
			return err
		}
		sum = append(sum, "("+a.polyMV(r.names).String()+")*("+shifted+")")
	}
	for _, b := range r.b {
		sum = append(sum, "(-1)*("+b.text(r.names)+")")
	}
	whole := strings.Join(sum, " + ")
	checked := 0
	for m := solved.from; m < solved.from+recurrenceChecks; m++ {
		equal, known := textEquals(whole, r.names, m, rationalZero)
		if known && !equal {
			return failed
		}
		if known {
			checked++
		}
	}
	if checked < 3 {
		return errors.New("the solution could not be checked")
	}
	return nil
}
