package polynomial

import (
	"errors"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/internal/globalopt"
	"ferratica/internal/interval"
)

// The largest and the smallest value of a function by the numeric search of package globalopt, which proves its answer by
// interval arithmetic where it can.
//
// THE BOX. A condition that is linear in one variable alone is an end of the box. The linear conditions together may bound
// more variables; the ends that they imply come from exact linear programs. All other conditions go to the search as g <= 0 and
// h = 0. The conditions of the box hold exactly for the points of the search: an end that is no float64 is rounded
// inward for them, and outward for the proof.

// NumericOptimizeOptions are the choices for a numeric search.
type NumericOptimizeOptions struct {
	// Start asks for a local extreme near this point. nil asks for the best value of all.
	Start []float64
	// Limit ends the search; 0 is no limit.
	Limit time.Duration
	// valueOnly asks for one place with the value, not all.
	valueOnly bool
}

// NumericOptimum is the answer of the numeric search.
type NumericOptimum struct {
	Feasible bool
	Value    float64
	// Bound is a proved bound: no point of the set has a value beyond it. It is infinite when nothing is proved.
	Bound     float64
	Attained  bool
	Points    []NumericOptimumPoint
	AllPoints bool
	// Approached is the point, on the edge of a strict condition, to which a value that is not attained belongs.
	Approached []float64
	Global     bool
	TimeOut    bool
	Method     string
	// atCorner says that the value is proved to belong to corners of the box alone.
	atCorner bool
	period   string
}

// NumericOptimumPoint is a point with the value.
type NumericOptimumPoint struct {
	Coordinates []float64
	OnBoundary  bool
	// Residual is the largest amount by which a condition, or the first-order condition for an extreme, fails there.
	Residual float64
	// Periodic is the period of a periodic function of one variable, exact.
	Periodic string
}

const (
	methodBranchAndBound = "branch and bound with interval arithmetic"
	methodManyStarts     = "local searches from many starting points"
	methodLocalSearch    = "local search"
)

// atLeastMoment keeps what is left of a time limit from being 0, which is no limit.
func atLeastMoment(rest time.Duration) time.Duration {
	if rest < time.Millisecond {
		return time.Millisecond
	}
	return rest
}

// OptimizeNumerically searches for the value. An error that is not ErrOptimizeDeclined is one of the input.
func (p OptimizeProblem) OptimizeNumerically(options NumericOptimizeOptions) (*NumericOptimum, error) {
	t, err := p.read()
	if err != nil {
		return nil, err
	}
	if len(t.vars) == 1 && options.Start == nil && len(t.parameters()) == 0 {
		begin := time.Now()
		if out := t.searchPieces(options); out != nil {
			return out, nil
		}
		if options.Limit > 0 {
			options.Limit = atLeastMoment(options.Limit - time.Since(begin))
		}
	}
	return t.searchNumerically(options)
}

func (t *optimizeTask) searchNumerically(options NumericOptimizeOptions) (*NumericOptimum, error) {
	var deadline time.Time
	if options.Limit > 0 {
		deadline = time.Now().Add(options.Limit)
	}
	if names := t.parameters(); len(names) > 0 {
		return nil, &optimizeDeclined{"a numeric search needs a number for " + strings.Join(names, ", "), ErrOptimizeNeedsNumbers}
	}
	problem, empty, err := t.numericProblem()
	if err != nil {
		return nil, err
	}
	if empty {
		return &NumericOptimum{Method: methodBranchAndBound}, nil
	}
	problem.Start, problem.Deadline, problem.ValueOnly = options.Start, deadline, options.valueOnly
	r := globalopt.Solve(*problem)
	switch r.Outcome {
	case globalopt.Infeasible:
		return &NumericOptimum{Method: methodBranchAndBound}, nil
	case globalopt.Failed:
		return nil, optimizeDecline("%s", r.Reason)
	}
	sign := 1.0
	if t.maximize {
		sign = -1
	}
	out := &NumericOptimum{Feasible: true, Value: sign*r.Value + 0, Bound: sign * r.Bound, Attained: len(r.Points) > 0,
		AllPoints: r.AllPoints, Approached: r.Approached, Global: r.Proved, TimeOut: r.TimeOut, atCorner: r.Proved && r.AtCorner}
	switch {
	case options.Start != nil:
		out.Method = methodLocalSearch
	case r.Proved:
		out.Method = methodBranchAndBound
	default:
		out.Method = methodManyStarts
	}
	for _, q := range r.Points {
		out.Points = append(out.Points, NumericOptimumPoint{Coordinates: q.X, OnBoundary: q.OnEdge, Residual: q.Residual})
	}
	if len(r.Points) > 0 {
		out.Value = t.valueAt(r.Points[0].X, out.Value)
	} else {
		out.Value = t.valueAt(r.Approached, out.Value)
	}
	return out, nil
}

// valueAt is the function at a point, correctly rounded, or otherwise when that is not to be had.
func (t *optimizeTask) valueAt(x []float64, otherwise float64) float64 {
	ev, err := NewDigitsEvaluator(ast.Format(t.f), "")
	if err != nil {
		return otherwise
	}
	point := map[string]Coordinate{}
	for k, name := range t.vars {
		c, err := FloatCoordinate(complex(x[k], 0))
		if err != nil {
			return otherwise
		}
		point[name] = c
	}
	value := ev.Eval(point, 20)
	if value.Kind != ValueFound || value.Digits < 17 && value.Re != "0.0" || strings.Trim(value.Im, "+-0.") != "" {
		return otherwise
	}
	out, err := strconv.ParseFloat(value.Re, 64)
	if err != nil || math.Abs(out-otherwise) > 1e-9*(1+math.Abs(otherwise)) {
		return otherwise
	}
	return out
}

// numericProblem brings the task into the form of package globalopt. empty reports that the ends of the box alone exclude every
// point.
func (t *optimizeTask) numericProblem() (problem *globalopt.Problem, empty bool, err error) {
	n := len(t.vars)
	out := &globalopt.Problem{Variables: n, Outer: make([]interval.Interval, n), Inner: make([]interval.Interval, n),
		StrictLow: make([]bool, n), StrictHigh: make([]bool, n)}
	for k := range n {
		out.Outer[k], out.Inner[k] = interval.Whole, interval.Whole
	}
	library := newIntervalLibrary()
	f := t.f
	if t.maximize {
		f = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: f}
	}
	roots := []ast.Expr{f}
	var equations []ast.Expr
	var rows []linearRow
	for _, c := range t.where {
		if a, a0, ok := t.linearForm(ast.NewSub(c.left, c.right)); ok {
			sense := "="
			switch c.sign {
			case ast.LessHead, ast.LessEqualHead:
				sense = "<="
			case ast.GreaterHead, ast.GreaterEqualHead:
				sense = ">="
			}
			rows = append(rows, linearRow{a: a, sense: sense, b: new(big.Rat).Neg(a0), strict: c.strict()})
		}
		if k, at, side, ok := t.numericEnd(c, library); ok {
			out.AddEnd(k, at, side, c.strict())
			continue
		}
		gap := ast.Expr(ast.NewSub(c.left, c.right))
		switch c.sign {
		case ast.EqualHead:
			equations = append(equations, gap)
			continue
		case ast.GreaterHead, ast.GreaterEqualHead:
			gap = ast.NewSub(c.right, c.left)
		}
		roots = append(roots, gap)
		out.StrictInequality = append(out.StrictInequality, c.strict())
	}
	out.Inequalities, out.Equations = len(roots)-1, len(equations)
	roots = append(roots, equations...)
	if len(rows) > 1 && n <= 12 {
		for k := range n {
			for _, direction := range []int64{1, -1} {
				c := zeroRatVector(n)
				c[k].SetInt64(direction)
				best, err := maximizeLinear(rows, c)
				if err != nil {
					break
				}
				if best.status == "infeasible" {
					return nil, true, nil
				}
				if best.status == "optimal" {
					end := new(big.Rat).Mul(best.value, big.NewRat(direction, 1))
					near, exact := end.Float64()
					out.AddEnd(k, interval.Rational(near, exact), -int(direction), false)
				}
			}
		}
	}
	for k := range n {
		if out.Outer[k].IsEmpty() {
			return nil, true, nil
		}
	}
	program, err := interval.Compile(roots, t.vars, library)
	var why *interval.UnsupportedError
	if errors.As(err, &why) {
		return nil, false, optimizeDecline("%s", why.Reason)
	} else if err != nil {
		return nil, false, err
	}
	out.Program = program
	return out, false, nil
}

// numericEnd reads a condition on one variable alone, linear in it: side is 1 for a lower end, -1 for an upper one and 0 for both.
func (t *optimizeTask) numericEnd(c optimizeCondition, library *intervalLibrary) (k int, at interval.Interval, side int, ok bool) {
	v := newDfEnv()
	p, ok := readSetPolynomial(v, ast.NewSub(c.left, c.right), t.vars)
	if !ok {
		return 0, at, 0, false
	}
	k = -1
	slope, rest := dfZeroForm, dfZeroForm
	for _, m := range p {
		switch m.degree() {
		case 0:
			rest = m.c
		case 1:
			if k >= 0 {
				return 0, at, 0, false
			}
			k, slope = slices.Index(m.powers, 1), m.c
		default:
			return 0, at, 0, false
		}
	}
	if k < 0 {
		return 0, at, 0, false
	}
	var text string
	sign := 0
	if _, done := dfTry(func() {
		sign = v.sign(slope)
		text = v.exactText(v.neg(v.div(rest, slope)))
	}); !done || sign == 0 {
		return 0, at, 0, false
	}
	if q, rational := new(big.Rat).SetString(text); rational {
		near, exact := q.Float64()
		at = interval.Rational(near, exact)
	} else if at, ok = library.Constant(text); !ok {
		return 0, at, 0, false
	}
	switch c.sign {
	case ast.GreaterHead, ast.GreaterEqualHead:
		side = sign
	case ast.LessHead, ast.LessEqualHead:
		side = -sign
	}
	return k, at, side, true
}
