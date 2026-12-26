package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"ferratica/ast"
)

// The largest and the smallest value of a function, exactly (the commands minimize and maximize).
//
// THE SET. The points are those with real coordinates where every condition holds and where every part of the
// function and of the conditions has a real value, on the principal branch, as compile evaluates it. So x is
// a point of sqrt(x)^2 only for x >= 0, and 0 is none of x^2/x.
//
// THE METHODS, each in a file of its own:
//
//   - optimize_line.go: one variable. The line is cut at every point where the function or a condition can
//     change, and on each piece the critical points and the limits at both ends are compared.
//   - optimize_linear.go: a linear function under linear conditions, by the simplex method in rational numbers.
//   - optimize_boundary.go: several variables, by the critical points inside and on every part of the boundary.
//
// Before the last one, optimize_reduce.go uses an equation that gives one variable in terms of the others to be rid of that
// variable, and replaces a function like exp(u) by u.
//
// NOTHING IS GUESSED. A method that cannot prove that its list of candidates is complete, or cannot order two of
// them, declines with the reason (ErrOptimizeDeclined). The numeric search of the command then takes over.

// OptimizeProblem asks for the smallest or the largest value of a function of the variables, where the conditions
// hold.
type OptimizeProblem struct {
	Expr      string
	Variables []string
	Where     []OptimizeCondition
	Maximize  bool
}

// OptimizeCondition is one comparison. Sign is <, <=, >, >= or =.
type OptimizeCondition struct {
	Sign        string
	Left, Right string
}

func (c OptimizeCondition) String() string { return c.Left + " " + c.Sign + " " + c.Right }

// Optimum is the answer to an OptimizeProblem.
type Optimum struct {
	// Feasible says that some point satisfies the conditions. Without one there is nothing else.
	Feasible bool
	// Value is the largest (smallest) value, or the least upper (greatest lower) bound when Attained is false: an exact
	// constant, oo or -oo.
	Value    string
	Attained bool
	// Points are the places where the value is attained, all of them when AllPoints is set.
	Points    []OptimumPoint
	AllPoints bool
	// Approached are the coordinates, one for each variable, of a place where a value that is not attained is
	// approached; oo and -oo are infinity. It is nil when Attained is set.
	Approached []string
	// Global says that the value is proved for the whole set. Otherwise it is the best value found.
	Global bool
	Method string
	// path are the coordinates along a way to the place where a value that is not attained is approached, functions of
	// dfVariableName as that goes to infinity.
	path []ast.Expr
}

// OptimumPoint is a point where the value is attained.
type OptimumPoint struct {
	Coordinates []string
	// OnBoundary says that the point lies on the edge of the set: a condition is tight there, or the function has no
	// real value on one side.
	OnBoundary bool
	// Periodic is the period of a periodic function of one variable: the value is attained at every point a
	// whole number of periods away as well, as far as the conditions hold.
	Periodic string
}

// ErrOptimizeDeclined is the class of the errors that say why the exact methods give no answer.
var ErrOptimizeDeclined = errors.New("no exact optimum")

// ErrOptimizeNeedsNumbers is the error of a numeric search for a problem with symbols that are no variables.
var ErrOptimizeNeedsNumbers = errors.New("the problem holds a symbol without a number")

type optimizeDeclined struct {
	why  string
	also error
}

func (e *optimizeDeclined) Error() string { return e.why }
func (e *optimizeDeclined) Is(target error) bool {
	return target == ErrOptimizeDeclined || target == e.also
}

func optimizeDecline(format string, args ...any) error {
	return &optimizeDeclined{why: fmt.Sprintf(format, args...)}
}

// ReadOptimizeConditions reads the statements of --where: comparisons with <, <=, >, >= and =, also in a chain
// (0 <= x <= 6) and joined by and. Every error is one of the input.
func ReadOptimizeConditions(statements []string) ([]OptimizeCondition, error) {
	var out []OptimizeCondition
	for _, statement := range statements {
		if strings.TrimSpace(statement) == "" {
			return nil, fmt.Errorf("a condition is empty")
		}
		parts := []string{""}
		depth := 0
		for i := 0; i < len(statement); {
			switch statement[i] {
			case '(', '[', '{':
				depth++
			case ')', ']', '}':
				depth--
			}
			word, length := assumptionWordAt(statement, i)
			switch {
			case word == "or" || word == "not":
				return nil, fmt.Errorf("the condition %q holds the word %s: a condition is a comparison, and all of them have to hold", statement, word)
			case word == "and" && depth == 0:
				parts = append(parts, "")
				i += length
				continue
			case word == "and":
				return nil, fmt.Errorf(`"and" inside brackets cannot be read: write x > 0 and y > 0`)
			}
			parts[len(parts)-1] += statement[i : i+1]
			i++
		}
		for _, part := range parts {
			sides, signs := splitComparisons(part)
			if len(signs) == 0 {
				return nil, fmt.Errorf("the condition %q has no comparison: write one with <, <=, >, >= or =", strings.TrimSpace(part))
			}
			for i, side := range sides {
				sides[i] = strings.TrimSpace(side)
				if sides[i] == "" {
					return nil, fmt.Errorf("the condition %q has an empty side", strings.TrimSpace(part))
				}
				parsed, err := parseStandaloneExpr(sides[i])
				if err != nil {
					return nil, fmt.Errorf("the condition %q cannot be read: %w", strings.TrimSpace(part), err)
				}
				list, isCall := parsed.(*ast.CallExpr)
				if ast.IsCondition(parsed) || isCall && ast.IsListCall(list) {
					return nil, fmt.Errorf("the condition %q cannot be read: a side is not a number", strings.TrimSpace(part))
				}
			}
			for i, sign := range signs {
				if sign == "!=" {
					return nil, fmt.Errorf("the condition %q uses !=: a condition takes <, <=, >, >= and =", strings.TrimSpace(part))
				}
				out = append(out, OptimizeCondition{Sign: sign, Left: sides[i], Right: sides[i+1]})
			}
		}
	}
	return out, nil
}

// optimizeCondition is a condition as it is worked with.
type optimizeCondition struct {
	sign        string // a comparison head of the ast package
	left, right ast.Expr
	text        string
}

// strict reports a condition whose edge does not belong to the set.
func (c optimizeCondition) strict() bool { return c.sign == ast.LessHead || c.sign == ast.GreaterHead }

func (c optimizeCondition) equation() bool { return c.sign == ast.EqualHead }

var optimizeHeads = map[string]string{
	"<": ast.LessHead, "<=": ast.LessEqualHead, ">": ast.GreaterHead, ">=": ast.GreaterEqualHead, "=": ast.EqualHead,
}

// optimizeTask is a problem that has been read.
type optimizeTask struct {
	f        ast.Expr
	vars     []string
	where    []optimizeCondition
	maximize bool
}

func (p OptimizeProblem) read() (*optimizeTask, error) {
	f, err := parseStandaloneExpr(p.Expr)
	if err != nil {
		return nil, err
	}
	if call, ok := f.(*ast.CallExpr); ok && ast.IsListCall(call) {
		return nil, optimizeDecline("the expression is a list, not one function")
	}
	t := &optimizeTask{f: f, vars: p.Variables, maximize: p.Maximize}
	for _, c := range p.Where {
		left, err := parseStandaloneExpr(c.Left)
		if err != nil {
			return nil, err
		}
		right, err := parseStandaloneExpr(c.Right)
		if err != nil {
			return nil, err
		}
		t.where = append(t.where, optimizeCondition{optimizeHeads[c.Sign], left, right, c.String()})
	}
	return t, nil
}

// parameters are the symbols of the problem that are neither variables nor constants.
func (t *optimizeTask) parameters() []string {
	names := map[string]bool{}
	collectSymbolNames(t.f, names)
	for _, c := range t.where {
		collectSymbolNames(c.left, names)
		collectSymbolNames(c.right, names)
	}
	var out []string
	for name := range names {
		if _, constant := IsBuiltinConstantName(name); !constant && !slices.Contains(t.vars, name) {
			out = append(out, name)
		}
	}
	slices.Sort(out)
	return out
}

// Optimize solves the problem exactly. An error that is not ErrOptimizeDeclined is one of the input.
func (p OptimizeProblem) Optimize() (*Optimum, error) {
	t, err := p.read()
	if err != nil {
		return nil, err
	}
	return t.solve()
}

func (t *optimizeTask) solve() (*Optimum, error) {
	if len(t.vars) == 1 {
		return t.solveLine()
	}
	if len(t.parameters()) == 0 {
		if out, err := t.solveLinear(); out != nil || err != nil {
			return out, err
		}
	}
	var why error
	for _, method := range []func() (*Optimum, error){t.solveByElimination, t.solveByPeeling, t.solveBoundary} {
		out, err := method()
		if out != nil {
			return out, nil
		}
		if why == nil {
			why = err
		}
	}
	return nil, why
}

// optimizeNumber is the float64 nearest to an exact constant, for checks and for the numeric_value of an answer.
func optimizeNumber(text string) (float64, bool) {
	switch text {
	case "oo":
		return math.Inf(1), true
	case "-oo":
		return math.Inf(-1), true
	}
	if q, ok := new(big.Rat).SetString(text); ok {
		f, _ := q.Float64()
		return f, true
	}
	ev, err := NewDigitsEvaluator(text, "")
	if err != nil {
		return 0, false
	}
	value := ev.Eval(nil, 20)
	if value.Kind != ValueFound || value.Digits < 17 && value.Digits != 0 {
		return 0, false
	}
	if im := strings.TrimSpace(value.Im); im != "" && im != "0" && im != "0.0" {
		return 0, false
	}
	f, err := strconv.ParseFloat(value.Re, 64)
	return f, err == nil
}

// NumericValue is Value as a float64; ok is false for a bound that is infinite or holds a symbol.
func (o *Optimum) NumericValue() (value float64, ok bool) {
	value, ok = optimizeNumber(o.Value)
	return value, ok && !math.IsInf(value, 0)
}
