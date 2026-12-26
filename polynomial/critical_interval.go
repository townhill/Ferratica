package polynomial

import (
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/internal/interval"
)

// Critical points of a function of one variable on a bounded interval, as decimal numbers, for critical with --interval. The exact
// list of critical_points.go needs all zeros of f' in closed form; here f' is enclosed by interval arithmetic
// (internal/interval), and the list is complete or there is none:
//
//   - where the enclosure of f' over a part of the interval does not contain 0, there is no critical point;
//   - where that of f'' does not contain 0, there is at most one, and exactly one when f' has different signs at the two ends.
//     Newton's method with intervals then encloses it (Neumaier, Interval Methods for Systems of Equations, section 5.1);
//   - other parts are halved. A zero of f' at which f'' is 0 too is never settled in this way: the problem is then declined.
//
// The sign of f'' over the enclosure proves which kind of point it is.
//
// GAPS AND CORNERS. The interval is first cut at the points where the formula of f changes or has no value
// (optimize_pieces.go), and next to these f' is proved to have no zero as in optimize_ends.go. At a point where f has a value it is decided by the
// limits of f' on both sides: when f is continuous there and they are equal, that is its derivative, by the mean value
// theorem. Otherwise the point is listed as one without a derivative.

// NumericCriticalPoint is a critical point as float64 numbers. Its place was proved to exist, and is correct up to rounding.
type NumericCriticalPoint struct {
	At, Value float64
	// Second is the second derivative, NaN where there is none.
	Second         float64
	Residual       float64 // |f'(At)|
	Classification string  // as that of CriticalPoint
}

// IntervalCriticalPoints are the critical points on an interval, those of the exact list or numeric ones.
type IntervalCriticalPoints struct {
	Exact      []CriticalPoint
	Conditions []string
	Numeric    []NumericCriticalPoint
	// Excluded are the points, as equations, where the function has a value and no derivative.
	Excluded []string
}

const (
	criticalEvaluations = 200000
	criticalTime        = 20 * time.Second
	// criticalWidth is the relative width at which a part is given up.
	criticalWidth = 1e-11
)

type criticalSearch struct {
	variable  string
	evaluator *interval.Evaluator
	left      int
	deadline  time.Time
	zeros     []criticalZero
}

// criticalZero is an enclosure of a zero of f', which is the only one in the larger interval alone.
type criticalZero struct{ at, alone interval.Interval }

// CriticalPointsBetween keeps the points of the exact list of a function of one variable that lie in the closed interval.
func CriticalPointsBetween(expr, variable, lo, hi string) (*IntervalCriticalPoints, error) {
	if _, _, err := criticalEnds(lo, hi); err != nil {
		return nil, err
	}
	points, conditions, err := CriticalPointsStrings(expr, []string{variable})
	if err != nil {
		return nil, err
	}
	out := &IntervalCriticalPoints{Exact: []CriticalPoint{}, Conditions: conditions}
	for _, p := range points {
		after, err := comparePlaces(p.Coordinates[0], lo)
		if err != nil {
			return nil, err
		}
		before, err := comparePlaces(p.Coordinates[0], hi)
		if err != nil {
			return nil, err
		}
		if after >= 0 && before <= 0 {
			out.Exact = append(out.Exact, p)
		}
	}
	return out, nil
}

// comparePlaces is the sign of a - b.
func comparePlaces(a, b string) (int, error) {
	u, okU := optimizeNumber(strings.TrimSpace(a))
	w, okW := optimizeNumber(strings.TrimSpace(b))
	if !okU || !okW {
		return 0, fmt.Errorf("%s and %s could not be compared", a, b)
	}
	if math.Abs(u-w) <= 1e-9*(1+math.Abs(w)) {
		gap := "(" + a + ")-(" + b + ")"
		if e, err := parseStandaloneExpr(gap); err == nil && newDfEnv().isZeroValue(e) {
			return 0, nil
		}
		if zero, err := solveDecideZero(gap); err != nil {
			return 0, fmt.Errorf("%s and %s could not be compared", a, b)
		} else if zero {
			return 0, nil
		} else if u == w {
			return 0, fmt.Errorf("%s and %s are too near to each other to be compared", a, b)
		}
	}
	if u < w {
		return -1, nil
	}
	return 1, nil
}

func criticalEnds(lo, hi string) (from, to float64, err error) {
	if from, err = numericBoundValue("the end", lo); err != nil {
		return 0, 0, err
	}
	if to, err = numericBoundValue("the end", hi); err != nil {
		return 0, 0, err
	}
	if from >= to {
		return 0, 0, fmt.Errorf("%w: the interval from %s to %s is empty: its first end is the smaller one", ErrNumericInput, lo, hi)
	}
	return from, to, nil
}

// NumericCriticalPoints lists the critical points of expr in the closed interval from lo to hi.
func NumericCriticalPoints(expr, variable, lo, hi string) (*IntervalCriticalPoints, error) {
	if _, _, err := criticalEnds(lo, hi); err != nil {
		return nil, err
	}
	t, err := OptimizeProblem{Expr: expr, Variables: []string{variable}, Where: []OptimizeCondition{{">=", variable, lo}, {"<=", variable, hi}}}.read()
	if err != nil {
		return nil, err
	}
	if others := t.parameters(); len(others) > 0 {
		return nil, fmt.Errorf("the function holds another symbol: %s has no value", others[0])
	}
	library := newIntervalLibrary()
	program, err := interval.Compile([]ast.Expr{t.f}, t.vars, library)
	if err != nil {
		return nil, err
	}
	s := &criticalSearch{variable: variable, evaluator: program.NewEvaluator(), left: criticalEvaluations, deadline: time.Now().Add(criticalTime)}
	out := &IntervalCriticalPoints{Numeric: []NumericCriticalPoint{}}
	first, okFirst := library.Constant(ast.Format(t.where[0].right))
	last, okLast := library.Constant(ast.Format(t.where[1].right))
	if !okFirst || !okLast {
		return nil, fmt.Errorf("the ends of the interval have no value")
	}

	parts, marks, err := s.cut(t, library, out)
	if err != nil {
		return nil, err
	}
	polish := newCriticalPolish(expr, variable)
	if parts == nil {
		whole := criticalPart{from: first, to: last}
		for _, end := range []interval.Interval{first, last} {
			if end.IsPoint() && polish.at(1, end.Lo) == 0 && s.evaluate(end, 2).Smooth {
				marks = append(marks, end)
			}
		}
		parts = []criticalPart{whole}
	}
	for _, m := range marks {
		s.zeros = append(s.zeros, criticalZero{m, m})
	}
	for _, p := range parts {
		if err := s.search(p); err != nil {
			return nil, err
		}
	}
	slices.SortFunc(s.zeros, func(a, b criticalZero) int {
		if a.at.Mid() < b.at.Mid() {
			return -1
		} else if a.at.Mid() > b.at.Mid() {
			return 1
		}
		return 0
	})
	for _, z := range s.zeros {
		out.Numeric = append(out.Numeric, s.point(z.at, polish))
	}
	return out, nil
}

// criticalPart is a part of the interval to search. At an end that is clear f' is known to have no zero; otherwise a
// zero may lie at the end itself.
type criticalPart struct {
	from, to           interval.Interval // enclosures of the ends
	clearFrom, clearTo bool
}

// cut divides the interval at the gaps and corners of the function, decides these, and returns the critical ones. Without parts the function
// could not be cut, and the search is that on the whole interval.
func (s *criticalSearch) cut(t *optimizeTask, library *intervalLibrary, out *IntervalCriticalPoints) (parts []criticalPart, marks []interval.Interval, err error) {
	o := newLineSearch(t)
	v := o.v
	number := func(u *dfForm) interval.Interval {
		x, ok := library.Constant(ast.Format(v.constantAST(u)))
		if !ok {
			v.fail("a point has no value")
		}
		return x
	}
	var excluded []string
	_, ok := dfTry(func() {
		defined, _ := o.pieces(dfRange{})
		values, _ := o.valuesAtMarks(defined, nil)
		slopes := make([]linePiece, len(defined)) // the derivatives
		for i, p := range defined {
			u := o.form(p.expr, p)
			var slope *dfForm
			o.on(p, func() { slope = v.refresh(v.derivative(u, dfVariableName)) })
			if slope.isZero() || !slope.hasSymbol(dfVariableName) && o.signOf(slope) == 0 {
				err = fmt.Errorf("the function is constant between %s and %s: every point there is critical", o.text(p.r.lo), o.text(p.r.hi))
				return
			}
			slopes[i] = p
			slopes[i].expr = v.sumAST(slope)
			part := criticalPart{from: number(p.r.lo), to: number(p.r.hi)}
			if inside, found := o.monotoneFrom(p, p.r.lo, 1); found {
				part.from, part.clearFrom = number(inside), true
			}
			if inside, found := o.monotoneFrom(p, p.r.hi, -1); found {
				part.to, part.clearTo = number(inside), true
			}
			if part.from.Lo < part.to.Hi {
				parts = append(parts, part)
			}
		}
		for _, c := range values {
			var limits []lineCandidate
			continuous := true
			for i, p := range defined {
				var side int64
				switch {
				case v.sub(p.r.lo, c.at).isZero():
					side = 1
				case v.sub(p.r.hi, c.at).isZero():
					side = -1
				default:
					continue
				}
				end := o.limitAt(p, o.form(p.expr, p), c.at, side)
				continuous = continuous && end.value != nil && v.sub(end.value, c.value).isZero()
				limits = append(limits, o.limitAt(slopes[i], o.form(slopes[i].expr, slopes[i]), c.at, side))
			}
			zero := func(l lineCandidate) bool { return l.value != nil && o.signOf(l.value) == 0 }
			at := number(c.at)
			switch {
			case len(limits) == 2:
				same := continuous && limits[0].value != nil && limits[1].value != nil && o.signOf(v.sub(limits[0].value, limits[1].value)) == 0
				if !same {
					excluded = append(excluded, s.variable+" = "+o.text(c.at))
				} else if zero(limits[0]) {
					marks = append(marks, at)
				}
			case len(limits) == 1 && zero(limits[0]):
				if s.evaluate(at, 2).Smooth {
					marks = append(marks, at)
				} else {
					excluded = append(excluded, s.variable+" = "+o.text(c.at))
				}
			}
		}
	})
	if err != nil {
		return nil, nil, err
	}
	if !ok {
		return nil, nil, nil
	}
	out.Excluded = excluded
	return parts, marks, nil
}

// evaluate gives the values over x, valid until the next evaluation.
func (s *criticalSearch) evaluate(x interval.Interval, order int) *interval.Value {
	s.left--
	return &s.evaluator.Evaluate([]interval.Interval{x}, order)[0]
}

// slope is an enclosure of f' at a point, and its sign, 0 when that is not known.
func (s *criticalSearch) slope(x float64) (g interval.Interval, sign int) {
	r := s.evaluate(interval.Point(x), 1)
	if g = interval.Whole; r.Lipschitz {
		g = r.Gradient[0]
	}
	switch {
	case g.Lo > 0:
		return g, 1
	case g.Hi < 0:
		return g, -1
	}
	return g, 0
}

// search finds all zeros of f' in a part.
func (s *criticalSearch) search(p criticalPart) error {
	found := len(s.zeros)
	stack := []interval.Interval{interval.Hull(p.from, p.to)}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if s.left <= 0 || time.Now().After(s.deadline) {
			return fmt.Errorf("the search for zeros of the derivative was not finished; it is at %s = %s: a shorter interval may help", s.variable, nsolveNumber(x.Mid()))
		}
		r := s.evaluate(x, 2)
		if r.Lipschitz && !r.Gradient[0].Has(0) {
			continue
		}
		if r.Smooth && !r.SecondDerivative(0, 0).Has(0) && s.single(x) {
			continue
		}
		if x.Width() <= criticalWidth*(1+x.Magnitude()) {
			return fmt.Errorf("whether there is a critical point near %s = %s is not decided: the derivative, or the second one with it, may be 0 or have no value there", s.variable, nsolveNumber(x.Mid()))
		}
		// Not in the middle, where a zero may well lie.
		cut := x.Lo + 0.5078125*(x.Hi-x.Lo)
		stack = append(stack, interval.Interval{Lo: cut, Hi: x.Hi}, interval.Interval{Lo: x.Lo, Hi: cut})
	}
	// A zero that was found beyond an end does not belong to the part, and one at an end is decided by cut.
	kept := s.zeros[:found]
	for _, z := range s.zeros[found:] {
		switch {
		case !p.clearFrom && z.at.Hi < p.from.Lo || !p.clearTo && z.at.Lo > p.to.Hi:
		case !p.clearFrom && z.at.Lo <= p.from.Hi || !p.clearTo && z.at.Hi >= p.to.Lo:
			return fmt.Errorf("whether the critical point near %s = %s lies in the interval is not decided", s.variable, nsolveNumber(z.at.Mid()))
		default:
			kept = append(kept, z)
		}
	}
	s.zeros = kept
	return nil
}

// single finds the zero of f' in x, where the second derivative has no zero, or that there is none. An end where the sign of f' is not known is moved
// outward. ok is false when that does not help.
func (s *criticalSearch) single(x interval.Interval) (ok bool) {
	signs := [2]int{}
	_, signs[0] = s.slope(x.Lo)
	_, signs[1] = s.slope(x.Hi)
	for step := 0x1p-46 * (1 + x.Magnitude()); signs[0] == 0 || signs[1] == 0; step *= 8 {
		if step > x.Width() {
			return false
		}
		if signs[0] == 0 {
			x.Lo -= step
			_, signs[0] = s.slope(x.Lo)
		}
		if signs[1] == 0 {
			x.Hi += step
			_, signs[1] = s.slope(x.Hi)
		}
		if r := s.evaluate(x, 2); !r.Smooth || r.SecondDerivative(0, 0).Has(0) {
			return false
		}
	}
	if signs[0] == signs[1] {
		return true
	}
	at := x
	for range 200 {
		before := at.Width()
		middle := at.Mid()
		g, sign := s.slope(middle)
		switch sign {
		case signs[0]:
			at.Lo = middle
		case signs[1]:
			at.Hi = middle
		}
		if second := s.evaluate(at, 2).SecondDerivative(0, 0); g.Finite() && !second.Has(0) {
			if n := interval.Meet(at, interval.Sub(interval.Point(middle), interval.Div(g, second))); !n.IsEmpty() {
				at = n
			}
		}
		if !(at.Width() < 0.9*before) {
			break
		}
	}
	for _, z := range s.zeros {
		if interval.Hull(z.at, at).Inside(x) || interval.Hull(z.at, at).Inside(z.alone) {
			return true // the same zero, found from the part beside this one
		}
	}
	s.zeros = append(s.zeros, criticalZero{at, x})
	return true
}

// criticalPolish has the values of f and its first two derivatives to all digits of a float64, from the evaluator of evalf (answer_digits.go).
type criticalPolish struct {
	variable string
	values   [3]*DigitsEvaluator // nil where the differentiator has no rule
}

func newCriticalPolish(expr, variable string) criticalPolish {
	p := criticalPolish{variable: variable}
	for k := range p.values {
		ev, err := NewDigitsEvaluator(expr, "")
		if err != nil {
			break
		}
		p.values[k] = ev
		if expr, err = DiffExprString(expr, variable); err != nil {
			break
		}
	}
	return p
}

// at is the k-th derivative at a point, NaN when it is not known. 0 is exactly 0.
func (p criticalPolish) at(k int, x float64) float64 {
	const digits = 20
	if p.values[k] == nil {
		return math.NaN()
	}
	place, err := FloatCoordinate(complex(x, 0))
	if err != nil {
		return math.NaN()
	}
	v := p.values[k].Eval(map[string]Coordinate{p.variable: place}, digits)
	if v.Kind != ValueFound || v.Digits < 17 && v.Re != "0.0" || v.Im != "0.0" {
		return math.NaN()
	}
	y, err := strconv.ParseFloat(v.Re, 64)
	if err != nil {
		return math.NaN()
	}
	return y
}

// point gives the numbers for an enclosed zero of f'.
func (s *criticalSearch) point(at interval.Interval, polish criticalPolish) NumericCriticalPoint {
	r := *s.evaluate(at, 2)
	p := NumericCriticalPoint{At: at.Mid(), Value: r.Range.Mid(), Second: math.NaN(), Classification: CriticalUndecided}
	if r.Smooth {
		second := r.SecondDerivative(0, 0)
		p.Second = second.Mid()
		switch {
		case second.Lo > 0:
			p.Classification = CriticalMinimum
		case second.Hi < 0:
			p.Classification = CriticalMaximum
		}
	}
	g, _ := s.slope(p.At)
	p.Residual = math.Abs(g.Mid())
	if d := polish.at(1, p.At); !math.IsNaN(d) {
		p.Residual = math.Abs(d)
		for _, next := range []float64{p.At - d/p.Second, 0} {
			if at.Has(next) && math.Abs(polish.at(1, next)) < p.Residual {
				p.At, p.Residual = next, math.Abs(polish.at(1, next))
			}
		}
	}
	if y := polish.at(0, p.At); !math.IsNaN(y) {
		p.Value = y
	}
	if y := polish.at(2, p.At); r.Smooth && !math.IsNaN(y) {
		p.Second = y
	}
	return p
}
