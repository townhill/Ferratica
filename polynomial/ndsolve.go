package polynomial

// Numeric solutions of differential equations, for the ndsolve command: the equations and the conditions are read
// here, and package internal/odesolve solves the system of the first order that they make.
//
// THE SYSTEM. Its components are the unknown functions and their derivatives below the highest that the equations
// have of each. The equations are solved for the highest derivatives, the "tops":
//
//   - "y'' = rhs" as it is written;
//   - an equation that is linear in one top, a*y'' + b = 0, by -b/a;
//   - an equation that is not, by SolveEquationString, and only when that finds exactly one solution;
//   - equations that are linear in several tops together, by elimination at each evaluation.
//
// VALUES. The right sides are compiled by internal/f64eval, in float64. A value that is not real, or that is not
// finite, is none, and the solution stops where the right side has none.
//
// CONDITIONS ON THE VARIABLE. The places where a comparison, heaviside, sign, abs, floor and the like of an
// expression in the variable alone change are found beforehand (ndsolve_breaks.go), and steps end there.
//
// THE RESULT is an approximation with an estimate of its error, and no proof of anything.

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/internal/f64eval"
	"ferratica/internal/odesolve"
)

// NDSolveOptions are the inputs of NDSolveStrings beside the equations.
type NDSolveOptions struct {
	// Conditions are "y(0) = 1", "y'(pi/2) = 0".
	Conditions []string
	// At are places, expressions with a real value, to give the solution at.
	At []string
	// Points is the number of evenly spaced places, 2 at least.
	Points int
	// Tolerance is relative and absolute.
	Tolerance float64
	// Smaller, if it is not 0, is a tolerance to solve the problem with again when at one of the places that
	// the result is printed for no digit is certain.
	Smaller float64
	// Start is a first guess for boundary values: one value, or "y'=1,y''=0".
	Start string
	// Elsewhere evaluates the calls without a float64 kernel, as for compile. It may be nil.
	Elsewhere f64eval.Elsewhere
}

// The limits of NDSolveOptions.
const (
	NDSolveMinTolerance = 1e-12
	NDSolveMaxTolerance = 1e-2
	NDSolveMaxPoints    = 1000000
)

// NDSolvePoint is the solution at one place, without Values beyond the place where it stops.
type NDSolvePoint struct {
	Time   float64
	Values []float64
	// Errors are the largest differences of the two runs between the conditions and this place, which say how many
	// digits of Values to print. The difference at the place alone would not do: two solutions that parted long
	// ago can be close there by chance.
	Errors []float64
}

// Digits is the number of digits of component i that its error leaves, 0 if none is certain. The error is less than
// one unit of the last.
func (p NDSolvePoint) Digits(i int) int {
	v, e := math.Abs(p.Values[i]), p.Errors[i]
	if v == 0 && e > 0 {
		return 0
	}
	if !(e > 0) {
		return 17
	}
	return max(0, min(17, int(math.Floor(math.Log10(v))-math.Ceil(math.Log10(e)))+1))
}

// certain reports whether every component has a digit.
func (p NDSolvePoint) certain() bool {
	for i := range p.Values {
		if p.Digits(i) == 0 {
			return false
		}
	}
	return true
}

// NDSolveResult is a numeric solution.
type NDSolveResult struct {
	Functions []string
	// Names are those of the components: each function, followed by its derivatives below its order.
	Names []string
	// Order is the highest of the equations.
	Order  int
	Times  []float64
	Values [][]float64 // of each component, at Times
	At     []NDSolvePoint
	Last   NDSolvePoint // at Reached
	// Reached is the end of the solution on the right, and ReachedLeft on the left. The reasons are empty
	// when these are the ends of the interval.
	Reached, ReachedLeft float64
	Stopped, StoppedLeft string
	Method               string
	Steps                int
	// ErrorEstimate is that of the largest error of each component, anywhere.
	ErrorEstimate []float64
	// Tolerance is that of the solution, which is NDSolveOptions.Smaller when that was used.
	Tolerance float64
	// CertainTo is the last place before which the error is below a tenth of the largest value so far, for each
	// component, and CertainFrom the same to the left of the conditions. They are Reached and ReachedLeft when
	// that holds everywhere.
	CertainTo, CertainFrom float64
}

// shown are the places that the result is printed for.
func (r *NDSolveResult) shown() []NDSolvePoint {
	if len(r.At) == 0 {
		return []NDSolvePoint{r.Last}
	}
	return r.At
}

// uncertain counts the places shown at which some component has no digit.
func (r *NDSolveResult) uncertain() int {
	count := 0
	for _, p := range r.shown() {
		if p.Values != nil && !p.certain() {
			count++
		}
	}
	return count
}

// ndTop is a component: the derivative of the order given of a function.
type ndTop struct{ function, order int }

type ndProblem struct {
	functions []string
	variable  string
	elsewhere f64eval.Elsewhere
	prefix    string // of the symbols that stand for the functions and their derivatives
	orders    []int  // the highest derivative of each function
	first     []int  // index of each function among the components
	names     []string
	symbols   []string // of the components
	// right are the right sides for the tops, or nil when they come from the equations together: then
	// matrix * tops + rest = 0.
	right  []ast.Expr
	lead   []ast.Expr // what right[i] was divided by, or nil
	matrix [][]ast.Expr
	rest   []ast.Expr
	breaks []odesolve.Break
}

func (p *ndProblem) symbol(function, order int) string {
	return p.prefix + strconv.Itoa(function) + "_" + strconv.Itoa(order)
}

func (p *ndProblem) name(function, order int) string {
	return p.functions[function] + strings.Repeat("'", order)
}

// readable writes the functions for their symbols.
func (p *ndProblem) readable(text string) string {
	return regexp.MustCompile(p.prefix+`(\d+)_(\d+)`).ReplaceAllStringFunc(text, func(s string) string {
		function, order, _ := strings.Cut(s[len(p.prefix):], "_")
		i, _ := strconv.Atoi(function)
		k, _ := strconv.Atoi(order)
		return p.name(i, k)
	})
}

func ndInput(format string, a ...any) error {
	return fmt.Errorf("%w: %s", ErrNumericInput, fmt.Sprintf(format, a...))
}

var ndExponentNumber = regexp.MustCompile(`^\s*[+-]?(\d+\.?\d*|\.\d+)[eE][+-]?\d+\s*$`)

// ndNumber reads a number or an expression with a real value. 1e-9 is the float64 nearest to it.
func ndNumber(what, text string) (float64, error) {
	if ndExponentNumber.MatchString(text) {
		v, err := strconv.ParseFloat(strings.TrimSpace(text), 64)
		if err != nil {
			return 0, ndInput("%s %s: the number is out of range", what, strings.TrimSpace(text))
		}
		return v, nil
	}
	return numericBoundValue(what, text)
}

// NDSolveStrings solves equations for functions of variable between the bounds. An error that wraps
// ErrNumericInput is an input it cannot read, and any other declines the problem.
func NDSolveStrings(equations, functions []string, variable, from, to string, opts NDSolveOptions) (*NDSolveResult, error) {
	low, err := ndNumber("the lower bound", from)
	if err != nil {
		return nil, err
	}
	high, err := ndNumber("the upper bound", to)
	if err != nil {
		return nil, err
	}
	if !(low < high) {
		return nil, ndInput("the lower bound %s is not below the upper bound %s", strings.TrimSpace(from), strings.TrimSpace(to))
	}
	if math.IsInf(high-low, 0) {
		return nil, fmt.Errorf("the length of the interval from %s to %s is beyond the largest float64 number", strings.TrimSpace(from), strings.TrimSpace(to))
	}
	at := make([]float64, len(opts.At))
	for i, text := range opts.At {
		if at[i], err = ndNumber("the place", text); err != nil {
			return nil, err
		}
		if at[i] < low || at[i] > high {
			return nil, ndInput("the place %s is outside the interval", strings.TrimSpace(text))
		}
	}
	p := &ndProblem{functions: functions, variable: variable, elsewhere: opts.Elsewhere}
	if err := p.readEquations(equations); err != nil {
		return nil, err
	}
	if _, err := p.system(); err != nil {
		return nil, err
	}
	conditions, err := p.readConditions(opts.Conditions)
	if err != nil {
		return nil, err
	}
	guess, err := p.readStart(opts.Start, conditions)
	if err != nil {
		return nil, err
	}
	// The solution starts at the conditions, which may be outside the interval asked for.
	first, last := low, high
	for _, c := range conditions {
		first, last = math.Min(first, c.Time), math.Max(last, c.Time)
	}
	if math.IsInf(last-first, 0) {
		return nil, errors.New("the distance from the conditions to the interval is beyond the largest float64 number")
	}
	if p.breaks, err = p.findBreaks(first, last); err != nil {
		return nil, err
	}
	derivativeOf := make([]int, len(p.names))
	for i := range derivativeOf {
		derivativeOf[i] = i - 1
	}
	for _, first := range p.first {
		derivativeOf[first] = -1
	}
	solve := func(tolerance float64) (*NDSolveResult, error) {
		solution, err := (&odesolve.Problem{
			System: func() *odesolve.System {
				s, _ := p.system() // compiled once already
				return s
			},
			A: first, B: last, Conditions: conditions, Tolerance: tolerance, DerivativeOf: derivativeOf, Guess: guess,
		}).Solve()
		if err != nil {
			return nil, p.explain(err, conditions)
		}
		return p.result(solution, conditions, low, high, tolerance, opts.Points, at)
	}
	out, err := solve(opts.Tolerance)
	if err != nil || opts.Smaller == 0 || out.uncertain() == 0 {
		return out, err
	}
	// The second result is taken only when it says more.
	if again, err := solve(opts.Smaller); err == nil && again.Reached >= out.Reached && again.ReachedLeft <= out.ReachedLeft &&
		(again.uncertain() < out.uncertain() || again.CertainTo > out.CertainTo || again.CertainFrom < out.CertainFrom) {
		return again, nil
	}
	return out, nil
}

// explain words the failures of odesolve.
func (p *ndProblem) explain(err error, conditions []odesolve.Condition) error {
	var none *odesolve.NoValueError
	switch {
	case errors.As(err, &none):
		place := fmt.Sprintf("%s = %s", p.variable, nsolveNumber(none.Time))
		if p.singularAt(none.Time, conditions) {
			return fmt.Errorf("the equations cannot be solved for the highest derivatives at %s, where the conditions are", place)
		}
		return fmt.Errorf("the right side of the equations has no real value at %s, where the conditions are", place)
	case err == odesolve.ErrNotDetermined:
		return errors.New("no solution of the boundary value problem was found: near the values tried the conditions do not determine one, so there may be none, or infinitely many")
	case err == odesolve.ErrNotFound:
		return errors.New("no solution of the boundary value problem was found; there may be one, or several, and another first guess with --start may lead to one")
	}
	return err
}

// readEquations finds the functions and their derivatives, and solves for the tops.
func (p *ndProblem) readEquations(equations []string) error {
	p.prefix = dsolveFreshSymbol(strings.Join(append(append([]string{p.variable}, p.functions...), equations...), " "), "ndv")
	p.orders = make([]int, len(p.functions))
	sides := make([][2]ast.Expr, len(equations))
	for i, equation := range equations {
		lhs, rhs, err := splitEquation(equation)
		if err != nil {
			return ndInput("%v", err)
		}
		for side, text := range []string{lhs, rhs} {
			parsed, err := parseStandaloneExpr(p.primesToSymbols(text))
			if err != nil {
				return ndInput("cannot read %q: %v", equation, err)
			}
			if sides[i][side], err = p.toSymbols(parsed); err != nil {
				return err
			}
		}
	}
	for _, e := range sides {
		for _, side := range e {
			p.raiseOrders(side)
		}
	}
	for i, order := range p.orders {
		if order == 0 {
			return fmt.Errorf("no equation has a derivative of %s", p.functions[i])
		}
	}
	if len(equations) != len(p.functions) {
		return fmt.Errorf("as many equations as functions are needed: there are %d and %d", len(equations), len(p.functions))
	}
	for i, order := range p.orders {
		p.first = append(p.first, len(p.names))
		for k := 0; k < order; k++ {
			p.names, p.symbols = append(p.names, p.name(i, k)), append(p.symbols, p.symbol(i, k))
		}
	}
	return p.solveForTops(sides)
}

// primesToSymbols writes a symbol for each y', y”, ... and y'(t).
func (p *ndProblem) primesToSymbols(text string) string {
	for i, name := range p.functions {
		pattern := regexp.MustCompile(`(^|[^A-Za-z0-9_])` + regexp.QuoteMeta(name) + `\s*('+)(\s*\(\s*` + regexp.QuoteMeta(p.variable) + `\s*\))?`)
		text = pattern.ReplaceAllStringFunc(text, func(s string) string {
			parts := pattern.FindStringSubmatch(s)
			return parts[1] + p.symbol(i, len(parts[2]))
		})
	}
	return text
}

// toSymbols does the same for y, y(t) and diff(y(t), t, 2).
func (p *ndProblem) toSymbols(e ast.Expr) (ast.Expr, error) {
	switch n := e.(type) {
	case *ast.Symbol:
		if i := slices.Index(p.functions, n.Name); i >= 0 {
			return ast.NewVar(p.symbol(i, 0)), nil
		}
	case *ast.UnaryExpr:
		inner, err := p.toSymbols(n.Expr)
		if err != nil {
			return nil, err
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, nil
	case *ast.BinaryExpr:
		left, err := p.toSymbols(n.Left)
		if err != nil {
			return nil, err
		}
		right, err := p.toSymbols(n.Right)
		if err != nil {
			return nil, err
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, nil
	case *ast.CallExpr:
		if n.Callee == nil {
			return e, nil
		}
		if base, order, ok := matchDiffCall(e, p.variable); ok {
			inner, err := p.toSymbols(base)
			if err != nil {
				return nil, err
			}
			if top, ok := p.component(inner); ok {
				return ast.NewVar(p.symbol(top.function, top.order+order)), nil
			}
			if len(p.tops(inner, 0)) > 0 {
				return nil, fmt.Errorf("the derivative %s has an unknown function in an expression: write it out", ast.Format(e))
			}
			for range order {
				text, err := diffExprText(inner, p.variable)
				if err != nil {
					return nil, err
				}
				if inner, err = parseStandaloneExpr(text); err != nil {
					return nil, err
				}
			}
			return inner, nil
		}
		name, order := n.Callee.Name, 0
		if top, ok := p.component(n.Callee); ok {
			name, order = p.functions[top.function], top.order
		}
		if i := slices.Index(p.functions, name); i >= 0 {
			if order == 0 && isDependentAtom(e, name, p.variable) {
				return ast.NewVar(p.symbol(i, 0)), nil
			}
			return nil, fmt.Errorf("%s is evaluated at something other than %s", p.name(i, order), p.variable)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			var err error
			if args[i], err = p.toSymbols(arg); err != nil {
				return nil, err
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
	}
	return e, nil
}

// component reads one of the symbols of p.
func (p *ndProblem) component(e ast.Expr) (ndTop, bool) {
	s, ok := e.(*ast.Symbol)
	if !ok || s == nil || !strings.HasPrefix(s.Name, p.prefix) {
		return ndTop{}, false
	}
	function, order, _ := strings.Cut(s.Name[len(p.prefix):], "_")
	i, _ := strconv.Atoi(function)
	k, _ := strconv.Atoi(order)
	return ndTop{i, k}, true
}

// tops lists the components in e of an order of at least the one given.
func (p *ndProblem) tops(e ast.Expr, order int) []ndTop {
	symbols := map[string]bool{}
	collectSymbolNames(e, symbols)
	var out []ndTop
	for _, name := range sortedSymbolNames(symbols) {
		if c, ok := p.component(ast.NewVar(name)); ok && c.order >= order {
			out = append(out, c)
		}
	}
	return out
}

func (p *ndProblem) raiseOrders(e ast.Expr) {
	for _, c := range p.tops(e, 0) {
		p.orders[c.function] = max(p.orders[c.function], c.order)
	}
}

// highest lists the functions whose highest derivatives are in e.
func (p *ndProblem) highest(e ast.Expr) []int {
	var out []int
	for _, c := range p.tops(e, 0) {
		if c.order == p.orders[c.function] {
			out = append(out, c.function)
		}
	}
	return out
}

// solveForTops fills in right, or matrix and rest.
func (p *ndProblem) solveForTops(sides [][2]ast.Expr) error {
	n := len(p.functions)
	p.right, p.lead = make([]ast.Expr, n), make([]ast.Expr, n)
	matrix, rest := make([][]ast.Expr, n), make([]ast.Expr, n)
	apart := true // each equation gives one top, and no two the same
	give := func(function int, right, lead ast.Expr) {
		if p.right[function] != nil {
			apart = false
		}
		p.right[function], p.lead[function] = right, lead
	}
	for i, side := range sides {
		matrix[i] = make([]ast.Expr, n)
		explicit := false
		for s := range side {
			if c, ok := p.component(side[s]); ok && c.order == p.orders[c.function] && len(p.highest(side[1-s])) == 0 {
				give(c.function, side[1-s], nil)
				matrix[i][c.function], rest[i] = ndOne, ndNegated(side[1-s])
				explicit = true
				break
			}
		}
		if explicit {
			continue
		}
		residual := ndDifference(side[0], side[1])
		in := p.highest(residual)
		if len(in) == 0 {
			return fmt.Errorf("equation %d has none of the highest derivatives, %s: equations between the functions themselves are not solved", i+1, p.topNames())
		}
		coefficients, constant, linear := p.linearIn(residual)
		if !linear {
			if len(in) > 1 {
				return fmt.Errorf("equation %d is not linear in the highest derivatives %s", i+1, p.namesOf(in))
			}
			right, err := p.solveOne(side, in[0])
			if err != nil {
				return err
			}
			give(in[0], right, nil)
			matrix[i][in[0]], rest[i] = ndOne, ndNegated(right)
			continue
		}
		matrix[i], rest[i] = coefficients, constant
		held := -1
		for j, a := range coefficients {
			if a != nil {
				if held >= 0 {
					apart = false
				}
				held = j
			}
		}
		if held < 0 {
			return fmt.Errorf("the highest derivatives cancel in equation %d", i+1)
		}
		if constant == nil {
			constant = ast.NewNumberLiteral(new(big.Rat))
		}
		give(held, ast.NewDiv(ndNegated(constant), coefficients[held]), coefficients[held])
	}
	if !apart {
		p.right, p.lead, p.matrix, p.rest = nil, nil, matrix, rest
	}
	return nil
}

func (p *ndProblem) namesOf(functions []int) string {
	names := make([]string, len(functions))
	for i, f := range functions {
		names[i] = p.name(f, p.orders[f])
	}
	return strings.Join(names, ", ")
}

func (p *ndProblem) topNames() string {
	all := make([]int, len(p.functions))
	for i := range all {
		all[i] = i
	}
	return p.namesOf(all)
}

// solveOne solves an equation for the highest derivative of a function, in which it is not linear.
func (p *ndProblem) solveOne(side [2]ast.Expr, function int) (ast.Expr, error) {
	top := p.name(function, p.orders[function])
	res, err := SolveEquationString(ast.Format(side[0])+" = "+ast.Format(side[1]), p.symbol(function, p.orders[function]))
	if err != nil {
		return nil, fmt.Errorf("the equation is not solved for %s: %s", top, p.readable(err.Error()))
	}
	solutions := slices.Compact(slices.Clone(res.Solutions))
	switch {
	case len(solutions) == 0:
		return nil, fmt.Errorf("the equation has no solution for %s", top)
	case len(solutions) > 1 || len(res.Parameters) > 0:
		listed := make([]string, len(solutions))
		for i, s := range solutions {
			listed[i] = top + " = " + p.readable(TidyDisplayString(s))
		}
		members := ""
		if len(res.Parameters) > 0 {
			members = ", for every integer " + strings.Join(res.Parameters, ", ")
		}
		return nil, fmt.Errorf("the equation has more than one solution for %s: %s%s; give one of them as the equation", top, strings.Join(listed, " or "), members)
	}
	right, err := parseStandaloneExpr(solutions[0])
	if err != nil {
		return nil, fmt.Errorf("the solution for %s, %s, cannot be read back: %v", top, p.readable(solutions[0]), err)
	}
	return right, nil
}

var ndOne = ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))

func ndNegated(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
}

// ndSum, ndDifference and ndProduct take nil for 0.
func ndSum(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil:
		return b
	case b == nil:
		return a
	}
	return ast.NewAdd(a, b)
}

func ndDifference(a, b ast.Expr) ast.Expr {
	switch {
	case b == nil:
		return a
	case a == nil:
		return ndNegated(b)
	}
	return ast.NewSub(a, b)
}

func ndProduct(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil || b == nil:
		return nil
	case a == ndOne:
		return b
	case b == ndOne:
		return a
	}
	return ast.NewMul(a, b)
}

// linearIn writes e as the sum of coefficients times the tops and a rest, where it is one as it stands. A
// coefficient of 0 is nil, and so is a rest of 0.
func (p *ndProblem) linearIn(e ast.Expr) (coefficients []ast.Expr, rest ast.Expr, ok bool) {
	coefficients = make([]ast.Expr, len(p.functions))
	if len(p.highest(e)) == 0 {
		if n, isNumber := e.(*ast.NumberLiteral); isNumber && n.IsZero() {
			return coefficients, nil, true
		}
		return coefficients, e, true
	}
	if c, isTop := p.component(e); isTop {
		coefficients[c.function] = ndOne
		return coefficients, nil, true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, rest, ok := p.linearIn(n.Expr)
		if !ok || n.Op == ast.UnaryPlus {
			return inner, rest, ok
		}
		if n.Op != ast.UnaryMinus {
			return nil, nil, false
		}
		for i := range inner {
			inner[i] = ndNegated(inner[i])
		}
		return inner, ndNegated(rest), true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return nil, nil, false
		}
		a, restA, okA := p.linearIn(n.Left)
		b, restB, okB := p.linearIn(n.Right)
		if !okA || !okB {
			return nil, nil, false
		}
		free := func(side ast.Expr) bool { return len(p.highest(side)) == 0 }
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			join := ndSum
			if n.Op == ast.BinarySub {
				join = ndDifference
			}
			for i := range a {
				a[i] = join(a[i], b[i])
			}
			return a, join(restA, restB), true
		case ast.BinaryMul:
			if free(n.Left) {
				a, restA, restB = b, restB, restA
			} else if !free(n.Right) {
				return nil, nil, false
			}
			for i := range a {
				a[i] = ndProduct(a[i], restB)
			}
			return a, ndProduct(restA, restB), true
		case ast.BinaryDiv:
			if !free(n.Right) || restB == nil {
				return nil, nil, false
			}
			for i := range a {
				if a[i] != nil {
					a[i] = ast.NewDiv(a[i], restB)
				}
			}
			if restA != nil {
				restA = ast.NewDiv(restA, restB)
			}
			return a, restA, true
		}
	}
	return nil, nil, false
}

// compile compiles e as a function of the variable and the components.
func (p *ndProblem) compile(e ast.Expr) (*f64eval.Program, error) {
	program, err := f64eval.CompileWith(e, append([]string{p.variable}, p.symbols...), p.elsewhere)
	var unbound *f64eval.UnboundError
	var syntax *f64eval.SyntaxError
	switch {
	case errors.As(err, &unbound):
		return nil, ndInput("the symbol %s has no value", p.readable(unbound.Name))
	case errors.As(err, &syntax):
		return nil, ndInput("%s", p.readable(err.Error()))
	case err != nil:
		return nil, errors.New(p.readable(err.Error()))
	}
	return program, nil
}

func (p *ndProblem) compileAll(list []ast.Expr) ([]*f64eval.Program, error) {
	out := make([]*f64eval.Program, len(list))
	for i, e := range list {
		if e == nil {
			continue
		}
		var err error
		if out[i], err = p.compile(e); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// system makes the system of the first order, with programs of its own.
func (p *ndProblem) system() (*odesolve.System, error) {
	n := len(p.names)
	args := make([]float64, n+1)
	s := &odesolve.System{N: n, Breaks: p.breaks}
	top := make([]int, len(p.functions)) // the component whose derivative is the top
	for i, first := range p.first {
		top[i] = first + p.orders[i] - 1
	}
	chain := func(y, dy []float64) {
		for i, first := range p.first {
			for k := first; k < top[i]; k++ {
				dy[k] = y[k+1]
			}
		}
	}
	if p.right != nil {
		right, err := p.compileAll(p.right)
		if err != nil {
			return nil, err
		}
		s.F = func(t float64, y, dy []float64) {
			args[0] = t
			copy(args[1:], y)
			chain(y, dy)
			for i, program := range right {
				dy[top[i]] = program.Eval(args)
			}
		}
		s.Jacobian = p.jacobian(top)
		return s, nil
	}
	m := len(p.functions)
	matrix := make([][]*f64eval.Program, m)
	for i := range matrix {
		var err error
		if matrix[i], err = p.compileAll(p.matrix[i]); err != nil {
			return nil, err
		}
	}
	rest, err := p.compileAll(p.rest)
	if err != nil {
		return nil, err
	}
	values := make([][]float64, m) // the matrix, and minus the rest as the last column
	for i := range values {
		values[i] = make([]float64, m+1)
	}
	s.F = func(t float64, y, dy []float64) {
		args[0] = t
		copy(args[1:], y)
		chain(y, dy)
		for i := range values {
			clear(values[i])
			for j, program := range matrix[i] {
				if program != nil {
					values[i][j] = program.Eval(args)
				}
			}
			if rest[i] != nil {
				values[i][m] = -rest[i].Eval(args)
			}
		}
		if !ndEliminate(values) {
			for i := range values {
				values[i][m] = math.NaN()
			}
		}
		for i := range values {
			dy[top[i]] = values[i][m]
		}
	}
	return s, nil
}

// ndEliminate solves the linear system whose right side is the last column, and leaves the solution there. A matrix that is
// singular but for the rounding of its entries is singular.
func ndEliminate(a [][]float64) bool {
	n := len(a)
	for _, row := range a {
		size := 0.0
		for _, v := range row[:n] {
			size = math.Max(size, math.Abs(v))
		}
		if !(size > 0) || math.IsInf(size, 0) {
			return false
		}
		for j := range row {
			row[j] /= size
		}
	}
	for k := range a {
		pivot := k
		for i := k + 1; i < n; i++ {
			if math.Abs(a[i][k]) > math.Abs(a[pivot][k]) {
				pivot = i
			}
		}
		if !(math.Abs(a[pivot][k]) > 1e-14) {
			return false
		}
		a[k], a[pivot] = a[pivot], a[k]
		for i := range a {
			if i == k || a[i][k] == 0 {
				continue
			}
			factor := a[i][k] / a[k][k]
			for j := k; j <= n; j++ {
				a[i][j] -= factor * a[k][j]
			}
		}
	}
	for k := range a {
		a[k][n] /= a[k][k]
	}
	return true
}

// jacobian gives the partial derivatives of the right sides, by diff. They are made when first asked for: only
// the implicit method and boundary values need them. One that diff has no rule for is NaN, for which odesolve
// takes a difference.
func (p *ndProblem) jacobian(top []int) func(t float64, y, J []float64) {
	n := len(p.names)
	args := make([]float64, n+1)
	var programs [][]*f64eval.Program // of each top by each component
	missing := make([][]bool, len(top))
	prepare := func() {
		programs = make([][]*f64eval.Program, len(top))
		for i, right := range p.right {
			programs[i], missing[i] = make([]*f64eval.Program, n), make([]bool, n)
			for j, symbol := range p.symbols {
				if !containsVariable(right, symbol) {
					continue
				}
				missing[i][j] = true
				if text, err := diffExprText(right, symbol); err == nil {
					if parsed, err := parseStandaloneExpr(text); err == nil {
						if program, err := p.compile(parsed); err == nil {
							programs[i][j], missing[i][j] = program, false
						}
					}
				}
			}
		}
	}
	return func(t float64, y, J []float64) {
		if programs == nil {
			prepare()
		}
		args[0] = t
		copy(args[1:], y)
		clear(J)
		for i, first := range p.first {
			for k := first; k < top[i]; k++ {
				J[k*n+k+1] = 1
			}
			for j := range y {
				if missing[i][j] {
					J[top[i]*n+j] = math.NaN()
				} else if program := programs[i][j]; program != nil {
					J[top[i]*n+j] = program.Eval(args)
				}
			}
		}
	}
}

// singularAt reports whether the coefficients of the tops, at the time of the conditions, are the reason
// that the right side has no value.
func (p *ndProblem) singularAt(t float64, conditions []odesolve.Condition) bool {
	args := make([]float64, len(p.names)+1)
	args[0] = t
	for _, c := range conditions {
		args[1+c.Component] = c.Value
	}
	if p.right != nil {
		lead, err := p.compileAll(p.lead)
		for _, program := range lead {
			if err == nil && program != nil && program.Eval(args) == 0 {
				return true
			}
		}
		return false
	}
	values := make([][]float64, len(p.matrix))
	for i, row := range p.matrix {
		values[i] = make([]float64, len(row)+1)
		programs, err := p.compileAll(row)
		if err != nil {
			return false
		}
		for j, program := range programs {
			if program != nil {
				if values[i][j] = program.Eval(args); math.IsNaN(values[i][j]) || math.IsInf(values[i][j], 0) {
					return false
				}
			}
		}
	}
	return !ndEliminate(values)
}

var ndConditionHead = regexp.MustCompile(`^\s*([A-Za-z_][A-Za-z0-9_]*)\s*'*\s*\(`)

// readConditions reads the conditions and checks that there is one for each component.
func (p *ndProblem) readConditions(texts []string) ([]odesolve.Condition, error) {
	var out []odesolve.Condition
	example := p.functions[0]
	for _, text := range texts {
		head := ndConditionHead.FindStringSubmatch(text)
		if head == nil {
			return nil, ndInput("the condition %q is not of the form %s(0) = 1 or %s'(0) = 1", text, example, example)
		}
		function := slices.Index(p.functions, head[1])
		if function < 0 {
			return nil, ndInput("the condition %q is on %s, which is not among the functions %s", text, head[1], strings.Join(p.functions, ", "))
		}
		c, err := ParseODEConditionString(text, head[1])
		if err != nil {
			return nil, ndInput("%v", err)
		}
		time, err := ndNumber("the place", c.Point)
		if err != nil {
			return nil, err
		}
		value, err := ndNumber("the value", c.Value)
		if err != nil {
			return nil, err
		}
		if c.Order >= p.orders[function] {
			return nil, fmt.Errorf("the condition %s is on a derivative that the equations give: conditions are on %s below the order %d", strings.TrimSpace(text), p.functions[function], p.orders[function])
		}
		condition := odesolve.Condition{Component: p.first[function] + c.Order, Time: time, Value: value}
		known := slices.IndexFunc(out, func(o odesolve.Condition) bool {
			return o.Component == condition.Component && o.Time == time
		})
		if known >= 0 {
			if out[known].Value != value {
				return nil, fmt.Errorf("two conditions give %s(%s) different values", p.names[condition.Component], nsolveNumber(time))
			}
			continue
		}
		out = append(out, condition)
	}
	if len(out) != len(p.names) {
		return nil, fmt.Errorf("conditions needed: %d, such as the values of %s at one place; given: %d", len(p.names), strings.Join(p.names, ", "), len(out))
	}
	return out, nil
}

// readStart reads the first guess for the components that have no condition at the first place of the
// conditions.
func (p *ndProblem) readStart(text string, conditions []odesolve.Condition) (map[int]float64, error) {
	if strings.TrimSpace(text) == "" {
		return nil, nil
	}
	first, single := conditions[0].Time, true
	for _, c := range conditions {
		single = single && c.Time == first
		first = math.Min(first, c.Time)
	}
	if single {
		return nil, ndInput("--start is a first guess for boundary values, and all conditions are at one place")
	}
	open := make([]bool, len(p.names))
	var names []string
	for i := range open {
		open[i] = !slices.ContainsFunc(conditions, func(c odesolve.Condition) bool { return c.Component == i && c.Time == first })
		if open[i] {
			names = append(names, p.names[i])
		}
	}
	guess := map[int]float64{}
	for _, part := range strings.Split(text, ",") {
		name, value, named := strings.Cut(part, "=")
		if !named {
			if name, value = names[0], part; len(names) > 1 {
				return nil, ndInput("--start needs names, as in \"%s=1\": %s have no value at %s = %s", names[0], strings.Join(names, ", "), p.variable, nsolveNumber(first))
			}
		}
		i := slices.Index(p.names, strings.TrimSpace(name))
		if i < 0 || !open[i] {
			return nil, ndInput("--start is for %s, not for %q", strings.Join(names, ", "), strings.TrimSpace(name))
		}
		if _, twice := guess[i]; twice {
			return nil, ndInput("--start gives %s two values", p.names[i])
		}
		v, err := ndNumber("the first guess", value)
		if err != nil {
			return nil, err
		}
		guess[i] = v
	}
	return guess, nil
}

// ndErrorSamples is the number of places, beside those of the result, at which the two runs are compared.
const ndErrorSamples = 1000

// ndErrorPlaces is the number of places on each side of the conditions, closer to each other the closer they are to the
// conditions, at which they are compared too, and of those that look more closely for the end of the certain part.
const ndErrorPlaces = 200

func (p *ndProblem) result(s *odesolve.Solution, conditions []odesolve.Condition, low, high, tolerance float64, points int, at []float64) (*NDSolveResult, error) {
	n := len(p.names)
	firstCondition, lastCondition := conditions[0].Time, conditions[0].Time
	for _, c := range conditions {
		firstCondition, lastCondition = math.Min(firstCondition, c.Time), math.Max(lastCondition, c.Time)
	}
	before := func(end float64, stop *odesolve.Stop) error {
		return fmt.Errorf("the solution from the conditions stops at %s = %s, before the interval from %s to %s: %s",
			p.variable, nsolveNumber(end), nsolveNumber(low), nsolveNumber(high), p.reason(stop))
	}
	if s.To <= low && s.StopTo != nil {
		return nil, before(s.To, s.StopTo)
	}
	if s.From >= high && s.StopFrom != nil {
		return nil, before(s.From, s.StopFrom)
	}
	from, to := math.Max(low, s.From), math.Min(high, s.To)
	out := &NDSolveResult{
		Functions: p.functions, Names: p.names, Order: slices.Max(p.orders),
		Reached: to, ReachedLeft: from, Steps: s.Steps, Method: s.Method, Tolerance: tolerance,
	}
	if to < high {
		out.Stopped = p.reason(s.StopTo)
	}
	if from > low {
		out.StoppedLeft = p.reason(s.StopFrom)
	}
	if s.Boundary != "" {
		out.Method = s.Boundary + " with " + s.Method
	}
	even := func(from, to float64, count int) []float64 {
		times := make([]float64, count)
		for i := range times {
			f := float64(i) / float64(count-1)
			times[i] = from*(1-f) + to*f
		}
		times[0], times[count-1] = from, to
		return times
	}
	out.Times = even(from, to, points)
	out.Values = make([][]float64, n)
	for i := range out.Values {
		out.Values[i] = make([]float64, points)
	}
	y := make([]float64, n)
	for k, t := range out.Times {
		s.Eval(t, y)
		for i, v := range y {
			out.Values[i][k] = v
		}
	}
	samples := append(even(s.From, s.To, ndErrorSamples+1), out.Times...)
	for _, t := range at {
		if from <= t && t <= to {
			samples = append(samples, t)
		}
	}
	samples = append(samples, firstCondition, lastCondition)
	for k, f := 0, 0.875; k < ndErrorPlaces; k, f = k+1, f*0.875 {
		samples = append(samples, firstCondition-f*(firstCondition-s.From), lastCondition+f*(s.To-lastCondition))
	}
	slices.Sort(samples)
	samples = slices.Compact(samples)
	// errorsAt has for each sample the largest differences between the conditions and it.
	errorsAt := make([][]float64, len(samples))
	for k, t := range samples {
		errorsAt[k] = s.ErrorEstimate([]float64{t})
	}
	larger := func(k, than int) {
		for i, e := range errorsAt[than] {
			errorsAt[k][i] = math.Max(errorsAt[k][i], e)
		}
	}
	start, _ := slices.BinarySearch(samples, firstCondition)
	end, _ := slices.BinarySearch(samples, lastCondition)
	for k := start + 1; k <= end; k++ {
		larger(k, k-1)
	}
	for k := end - 1; k >= start; k-- {
		larger(k, k+1)
	}
	for k := end + 1; k < len(samples); k++ {
		larger(k, k-1)
	}
	for k := start - 1; k >= 0; k-- {
		larger(k, k+1)
	}
	point := func(t float64) NDSolvePoint {
		q := NDSolvePoint{Time: t, Values: make([]float64, n)}
		s.Eval(t, q.Values)
		k, _ := slices.BinarySearch(samples, t)
		q.Errors = slices.Clone(errorsAt[k])
		for i, v := range q.Values {
			q.Errors[i] = math.Max(q.Errors[i], tolerance*math.Abs(v))
		}
		return q
	}
	for _, t := range at {
		if from <= t && t <= to {
			out.At = append(out.At, point(t))
		} else {
			out.At = append(out.At, NDSolvePoint{Time: t})
		}
	}
	out.Last = point(to)
	out.ErrorEstimate = s.ErrorEstimate(samples)
	backwards := slices.Clone(samples)
	slices.Reverse(backwards)
	// The two samples between which an error becomes too large are looked at again more closely.
	closely := func(places []float64, start, end float64) float64 {
		last, next := p.certainUntil(s, places, start, end, tolerance)
		if last == next {
			return last
		}
		i := slices.Index(places, next)
		last, _ = p.certainUntil(s, slices.Insert(slices.Clone(places), i, even(last, next, ndErrorPlaces)...), start, end, tolerance)
		return last
	}
	out.CertainTo = math.Min(to, closely(samples, firstCondition, lastCondition))
	out.CertainFrom = math.Max(from, closely(backwards, lastCondition, firstCondition))
	return out, nil
}

// certainUntil goes through the places, which are in order, from start on, and gives the last before the error of a
// component exceeds a tenth of its largest value so far, and the one after it (the same when there is none). Errors below the tolerance, which is absolute too, do not
// count. Between start and end, the places of the conditions, the solution is held on both sides.
func (p *ndProblem) certainUntil(s *odesolve.Solution, places []float64, start, end, tolerance float64) (last, next float64) {
	n := len(p.names)
	direction := 1.0
	if places[0] > places[len(places)-1] {
		direction = -1
	}
	y, size := make([]float64, n), make([]float64, n)
	last = end
	for _, t := range places {
		if (t-start)*direction < 0 {
			continue
		}
		s.Eval(t, y)
		for i, e := range s.ErrorEstimate([]float64{t}) {
			size[i] = math.Max(size[i], math.Abs(y[i]))
			if e > math.Max(size[i]/10, tolerance) {
				return last, t
			}
		}
		if (t-end)*direction > 0 {
			last = t
		}
	}
	return last, last
}

// reason words a stop.
func (p *ndProblem) reason(stop *odesolve.Stop) string {
	if stop == nil {
		return ""
	}
	name := p.names[stop.Component]
	switch stop.Kind {
	case odesolve.Unbounded:
		return "the solution grows without bound: " + name
	case odesolve.NotReal:
		return "the right side has no real value beyond this place"
	case odesolve.Steep:
		return "the derivative of " + name + " grows without bound"
	case odesolve.TooLarge:
		return name + " is beyond the largest float64 number"
	case odesolve.TooManySteps:
		return "the limit on the number of steps was reached"
	}
	return "no step is short enough here: the right side may jump where the solution reaches it"
}
