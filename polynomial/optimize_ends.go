package polynomial

import (
	"math"
	"math/big"
	"slices"
	"time"

	"ferratica/ast"
	"ferratica/internal/interval"
)

// The numeric search in one variable, piece by piece.
//
// Interval arithmetic finds no bound for sin(x)/x around 0, where the function has a gap, and it cannot finish on the whole line
// for a function that repeats for ever. So the line is first cut into the pieces of optimize_pieces.go, or one
// period of them, and package globalopt searches each closed piece.
//
// A GAP. At an end e of a piece where the function has no value, its limit is a candidate, and the piece is cut off at a point near e
// up to which the function is monotone. That is proved as follows. The derivative is a product of factors w, and it has one sign
// where none of them is 0. Interval arithmetic proves that w has no zero near e, or else that a derivative w^(m) has none,
// where w, w', ..., w^(m-1) are 0 at e: by Taylor's theorem w(x) = w^(m)(s)*(x - e)^m/m! for some s between e and x.

// monotoneFrom is a point inside the piece such that the function is strictly monotone between the end and this point: side is 1 for the
// lower end and -1 for the upper one.
func (o *lineSearch) monotoneFrom(p linePiece, end *dfForm, side int64) (at *dfForm, ok bool) {
	v := o.v
	dfTry(func() {
		var slope *dfForm
		u := o.form(p.expr, p)
		o.on(p, func() { slope = v.refresh(v.derivative(u, dfVariableName)) })
		if slope.isZero() {
			return
		}
		m, s := v.splitContent(o.withoutTangents(slope), func(dfFactor) bool { return true })
		factors := m.f
		var rest []*dfForm
		if len(s.terms) == 1 {
			factors = append(slices.Clone(factors), s.terms[0].f...)
		} else {
			rest = append(rest, s)
		}
		for _, f := range factors {
			switch {
			case !f.a.hasSymbol(dfVariableName) || f.a.kind == dfExp:
			case f.a.kind == dfBase:
				rest = append(rest, f.a.args[0])
			default:
				rest = append(rest, dfAtomForm(f.a, dfOneRat))
			}
		}
		step := dfOneRat
		for _, w := range rest {
			size, found := o.zeroFree(w, end, side, step)
			if !found {
				return
			}
			step = size
		}
		// The point has to lie in the piece, and not near the other end.
		for range 40 {
			at = v.add(end, dfRatForm(new(big.Rat).Mul(step, big.NewRat(side, 1))))
			if v.contains(p.r, v.add(at, dfRatForm(new(big.Rat).Mul(step, big.NewRat(side, 1))))) {
				ok = true
				return
			}
			step = new(big.Rat).Mul(step, dfHalfRat)
		}
	})
	return at, ok
}

// withoutTangents multiplies w by powers of cos(u) for each tan(u) in it, so that it has values at the poles of tan(u). On a piece where
// tan(u) has values cos(u) is not 0, and the zeros stay the same.
func (o *lineSearch) withoutTangents(w *dfForm) *dfForm {
	v := o.v
	tangent := func(f dfFactor) bool { return f.a.kind == dfCall && f.a.name == "tan" && f.e.Sign() > 0 && f.e.IsInt() }
	for range 4 {
		var a *dfAtom
		most := new(big.Rat)
		for _, t := range w.terms {
			for _, f := range t.f {
				if tangent(f) && (a == nil || a.key == f.a.key) {
					a = f.a
					if f.e.Cmp(most) > 0 {
						most = f.e
					}
				}
			}
		}
		if a == nil {
			break
		}
		sum := dfZeroForm
		sine, cosine := v.trig("sin", a.args[0]), v.trig("cos", a.args[0])
		for _, t := range w.terms {
			e := new(big.Rat)
			rest := dfTerm{c: t.c}
			for _, f := range t.f {
				if f.a.key == a.key {
					e = f.e
				} else {
					rest.f = append(rest.f, f)
				}
			}
			if e.Sign() < 0 || !e.IsInt() {
				return w
			}
			product := v.mul(dfTermForm(rest), v.powInt(sine, e.Num().Int64()))
			sum = v.add(sum, v.mul(product, v.powInt(cosine, new(big.Rat).Sub(most, e).Num().Int64())))
		}
		w = v.refresh(sum)
	}
	return w
}

// zeroFree is a length, at most the given one, so that w has no zero within that distance of the end on the side, the end itself left out.
func (o *lineSearch) zeroFree(w, end *dfForm, side int64, most *big.Rat) (length *big.Rat, ok bool) {
	v := o.v
	const highest, halvings = 8, 20
	library := newIntervalLibrary()
	at, known := library.Constant(ast.Format(v.constantAST(end)))
	if !known {
		return nil, false
	}
	for range highest + 1 {
		if w.isZero() {
			return nil, false
		}
		program, err := interval.Compile([]ast.Expr{v.sumAST(w)}, []string{dfVariableName}, library)
		if err != nil {
			return nil, false
		}
		evaluator := program.NewEvaluator()
		length = most
		for range halvings {
			size, _ := length.Float64()
			step := interval.Point(size) // a power of 2
			if side < 0 {
				step = interval.Neg(step)
			}
			box := interval.Hull(at, interval.Add(at, step))
			if r := evaluator.Evaluate([]interval.Interval{box}, 0)[0].Range; !r.IsEmpty() && !r.Has(0) {
				return length, true
			}
			length = new(big.Rat).Mul(length, dfHalfRat)
		}
		if o.signOf(v.refresh(v.substitute(w, dfVariableName, end))) != 0 {
			return nil, false
		}
		w = v.refresh(v.derivative(w, dfVariableName))
	}
	return nil, false
}

// pieceTask is the problem on one closed piece, in the variable x. Where the function has no value at an end, the piece is cut off as
// explained above if that can be proved, and limits holds the limit there. inSet tells whether an end belongs to the set; without it all do.
func (o *lineSearch) pieceTask(p linePiece, inSet func(*dfForm) bool) (task *optimizeTask, limits []lineCandidate, ok bool) {
	v := o.v
	if len(o.t.parameters()) > 1 { // the variable itself is one
		return nil, nil, false
	}
	x := ast.NewVariable("x")
	task = &optimizeTask{f: substituteSymbolAST(p.expr, dfVariableName, x), vars: []string{"x"}, maximize: o.t.maximize}
	dfTry(func() {
		if u := o.form(p.expr, p); !u.hasSymbol(dfVariableName) {
			task.f = v.sumAST(u) // interval arithmetic does not see that sin(x) - sin(x) is 0
		}
		for _, end := range []struct {
			at           *dfForm
			side         int64
			loose, tight string
		}{{p.r.lo, 1, ast.GreaterEqualHead, ast.GreaterHead}, {p.r.hi, -1, ast.LessEqualHead, ast.LessHead}} {
			if end.at == nil {
				continue
			}
			sign, at := end.loose, end.at
			if o.endValue(p, end.at) == nil {
				if inside, found := o.monotoneFrom(p, end.at, end.side); found {
					at = inside
				} else {
					sign = end.tight // interval arithmetic may do without, as for -log(x) at 0 when the least value is asked for
				}
				limits = append(limits, o.limitAt(p, o.form(p.expr, p), end.at, end.side))
			} else if inSet != nil && !inSet(end.at) {
				sign = end.tight
			}
			task.where = append(task.where, optimizeCondition{sign: sign, left: x, right: v.constantAST(at)})
		}
		ok = true
	})
	return task, limits, ok
}

// piecesLimit is the largest number of pieces for a numeric search.
const piecesLimit = 300

// searchPieces is the numeric search piece by piece. It is nil when the function has no gap or step and no period, and when the
// line could not be cut: the search on the whole set is then the way.
func (t *optimizeTask) searchPieces(options NumericOptimizeOptions) *NumericOptimum {
	o := newLineSearch(t)
	v := o.v
	var deadline time.Time
	if options.Limit > 0 {
		deadline = time.Now().Add(options.Limit)
	}
	var tasks []*optimizeTask
	var limits, values []lineCandidate
	var window *periodWindow
	v.until = deadline
	_, ok := dfTry(func() {
		r := dfRange{}
		if window = o.window(); window != nil {
			r = dfRange{lo: window.lo, hi: window.hi}
		}
		defined, _ := o.pieces(r)
		if len(defined) == 0 || len(defined) > piecesLimit {
			v.fail("no pieces")
		}
		values, _ = o.valuesAtMarks(defined, window)
		attained := func(p linePiece) func(*dfForm) bool {
			return func(end *dfForm) bool {
				if window != nil && (v.sub(end, window.lo).isZero() || v.sub(end, window.hi).isZero()) {
					return true // the function is continuous there unless the window begins at an edge, which valuesAtMarks judges
				}
				limit := o.endValue(p, end)
				return slices.ContainsFunc(values, func(c lineCandidate) bool {
					return v.sub(c.at, end).isZero() && v.sub(c.value, limit).isZero()
				})
			}
		}
		plain := window == nil
		for _, p := range defined {
			task, atEnds, ok := o.pieceTask(p, attained(p))
			if !ok {
				v.fail("a piece could not be described")
			}
			plain = plain && len(atEnds) == 0 && !slices.ContainsFunc(task.where, optimizeCondition.strict)
			tasks, limits = append(tasks, task), append(limits, atEnds...)
		}
		if plain {
			v.fail("one search will do")
		}
	})
	v.until = time.Time{}
	if !ok {
		return nil
	}

	s := &pieceResults{o: o, direction: 1, window: window}
	if !t.maximize {
		s.direction = -1
	}
	out := &NumericOptimum{Feasible: true, Global: true, AllPoints: true, Method: methodBranchAndBound}
	bound := math.Inf(-1)
	for i, task := range tasks {
		own := NumericOptimizeOptions{valueOnly: options.valueOnly}
		if !deadline.IsZero() {
			own.Limit = atLeastMoment(time.Until(deadline) / time.Duration(len(tasks)-i))
		}
		r, err := task.searchNumerically(own)
		if err != nil || !r.Feasible {
			return nil
		}
		out.Global, out.TimeOut = out.Global && r.Global, out.TimeOut || r.TimeOut
		bound = math.Max(bound, s.direction*r.Bound)
		if r.Attained {
			for _, p := range r.Points {
				s.found = append(s.found, pieceValue{value: r.Value, at: p.Coordinates[0], residual: p.Residual, attained: true, all: r.AllPoints, edge: p.OnBoundary})
			}
		} else {
			s.found = append(s.found, pieceValue{value: r.Value, at: r.Approached[0], all: true})
		}
	}
	for _, c := range append(limits, values...) {
		found := pieceValue{attained: c.attained, exact: true, all: true, edge: c.edge}
		var ok bool
		if found.at, ok = optimizeNumber(v.exactText(c.at)); !ok {
			return nil
		}
		if c.value == nil {
			found.value = math.Inf(c.infinite)
		} else if found.value, ok = optimizeNumber(v.exactText(c.value)); !ok {
			return nil
		}
		bound = math.Max(bound, s.direction*found.value)
		s.found = append(s.found, found)
	}
	s.choose(out)
	out.Bound = s.direction * math.Max(bound, s.direction*out.Value)
	if !out.Global {
		out.Method = methodManyStarts
	}
	return out
}

// pieceValue is a value that a piece, or an end of one, gives.
type pieceValue struct {
	value, at, residual  float64
	attained, all, exact bool
	edge                 bool
}

type pieceResults struct {
	o         *lineSearch
	direction float64
	found     []pieceValue
	window    *periodWindow
}

// choose finds the best value and its places.
func (s *pieceResults) choose(out *NumericOptimum) {
	best := s.found[0]
	for _, c := range s.found[1:] {
		if gain := s.direction * (c.value - best.value); gain > 0 || gain == 0 && c.attained && !best.attained {
			best = c
		}
	}
	out.Value, out.Attained = best.value, best.attained
	if !best.attained {
		out.Approached, out.AllPoints = []float64{best.at}, true
		return
	}
	period := 0.0
	if s.window != nil {
		text := s.o.v.exactText(s.window.period)
		period, _ = optimizeNumber(text)
		out.period = text
	}
	exact := func(a, b pieceValue) int { // the places that are known exactly come first
		if a.exact == b.exact {
			return 0
		} else if a.exact {
			return -1
		}
		return 1
	}
	slices.SortStableFunc(s.found, exact)
	for _, c := range s.found {
		if !c.attained || math.Abs(c.value-best.value) > 1e-11*(1+math.Abs(best.value)) {
			continue
		}
		out.AllPoints = out.AllPoints && c.all
		same := func(p NumericOptimumPoint) bool {
			gap := math.Abs(p.Coordinates[0] - c.at)
			if period > 0 {
				gap = math.Min(gap, math.Abs(gap-period))
			}
			return gap <= 1e-7*(1+math.Abs(c.at))
		}
		if slices.ContainsFunc(out.Points, same) {
			continue
		}
		// Every edge of the set is a mark. A piece may end elsewhere, where the search has no more than its own end.
		out.Points = append(out.Points, NumericOptimumPoint{Coordinates: []float64{c.at}, OnBoundary: c.exact && c.edge, Residual: c.residual, Periodic: out.period})
	}
	slices.SortFunc(out.Points, func(a, b NumericOptimumPoint) int { return slices.Compare(a.Coordinates, b.Coordinates) })
}
