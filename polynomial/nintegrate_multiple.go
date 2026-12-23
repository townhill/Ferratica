package polynomial

// Numeric value of an iterated integral, and of an integral over an infinite interval, for the
// nintegrate command. An integral in one variable between finite bounds is that of nintegrate.go.
//
// METHOD. One integral inside another: the integral over the last variable given is outermost, and
// each of its samples is the integral over the variables before it. Every integral is taken over
// 0 < w < 1 after a change of variable, by globally adaptive Gauss-Kronrod quadrature as in
// nintegrate.go, but with the 10-point Gauss and the 21-point Kronrod rule: on the smooth integrands
// that the change of variable leaves, several variables then take far fewer samples.
//
// CHANGE OF VARIABLE (nintegrateMap). With w the variable on (0, 1) and w' = 1 - w:
//
//	a to b      x = a + (b-a)*w^2*(3-2*w)    dx = 6*(b-a)*w*w' dw
//	a to oo     x = a + w^2/w'               dx = w*(2-w)/w'^2 dw
//	-oo to b    x = b - w^2/w'
//	-oo to oo   x = (w-w')/(4*w*w')          dx = (1+(w-w')^2)/(8*w^2*w'^2) dw
//
// At a finite bound x - a behaves as w^2, so sqrt(x - a) and 1/sqrt(x - a) become smooth in w. This
// is what the inner integral of a disc or a ball looks like next to the end of the outer variable. At
// an infinite bound x grows as 1/w'. w itself is a function of the variable u of the rule,
// w = (1+c)*u/(1+c*u) with c = nintegrateSkew, so that the samples do not lie symmetrically: on
// symmetric samples the two rules agree on 0 for every odd integrand, divergent or not (x from -oo to
// oo).
//
// ARITHMETIC. The rule keeps the distance of a sample from the nearer end of (0, 1), and x is formed
// from it at 256 bits, so x - a and b - x keep their relative accuracy next to a bound that is not 0.
// The bounds are evaluated there by AnswerEvaluator.EvalReal, and so is the integrand, except where
// float64 arithmetic with an error bound gives the same value to 13 digits (nintegrate_float.go). An expression with
// abs, sgn, floor or ceil goes to the float64 evaluator, as in one variable, and has x as a float64.
//
// THE ERROR ESTIMATE of a panel is |K21 - G10|, raised to the rounding floor of nintegrate.go, plus the
// K21 sum of the error estimates of its samples: the errors of the inner integrals are added with
// their sign ignored. Where the integrand is not smooth it is also at least a quarter of the change that
// the last halving made (nintegrateHalvingPart). It is an estimate from samples and not a bound, as in one variable.
//
// JUMPS. The range of each variable is cut where the integrand jumps on the current line, and where the
// integral over the inner variables is not smooth (nintegrate_edges.go).
//
// TOLERANCE. The outermost integral is accepted when its estimate is at most nintegrateTolerance times
// the integral of |f|. Each integral inside another has a tolerance nintegrateInnerFactor times
// smaller, and it may also stop at the absolute error that would be as small a part of the outer
// integral, so that no work goes into a region that contributes nothing.
//
// DECLINED, never a number: a sample or a bound without a real value; an estimate that does not reach
// the tolerance within nintegrateMultipleMaxEvaluations evaluations; a panel at which the estimate does
// not decrease under halving (a singularity that is not integrable, or too slowly); samples that are
// all 0. An integrand with a jump has the smaller bound nintegrateEdgeWork, and the value is given with the
// estimate that was reached when that is small enough.

import (
	"container/heap"
	"context"
	"errors"
	"fmt"
	"math"
	"math/big"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"

	"ferratica/ast"
)

const (
	// NIntegrateInfiniteMethod is the "method" of nintegrate for one variable and an infinite bound.
	NIntegrateInfiniteMethod = "transformed-adaptive-gauss-kronrod-10-21"
	// NIntegrateMultipleMethod is the "method" of nintegrate for several variables.
	NIntegrateMultipleMethod = "iterated-adaptive-gauss-kronrod-10-21"
	// nintegrateMultipleMaxEvaluations bounds the evaluations of the integrand of a multiple integral.
	nintegrateMultipleMaxEvaluations = 100000000
	// nintegrateInnerFactor is the tolerance of an integral relative to that of the integral around it.
	nintegrateInnerFactor = 0.1
	// nintegrateSkew is c in w = (1+c)*u/(1+c*u).
	nintegrateSkew = 1.0 / 16
	// nintegrateStallHalvings: a panel is declined when this many successive halvings towards a point
	// did not even halve the estimate there.
	nintegrateStallHalvings = 40
	// nintegrateHalvingPart: halving a panel shows the error its value had, the change of the value. When
	// that change is more than nintegrateRoughRatio of the panel's estimate, the integrand is not smooth
	// there (for a smooth one the 21-point rule is far better than the 10-point rule), and the estimate of
	// each half is at least nintegrateHalvingPart of the change. At a kink the error falls to a quarter in
	// the half that has it, but at some positions of the kink the two rules agree there by accident, and
	// their difference alone would accept the half with an error above its estimate.
	nintegrateHalvingPart = 0.25
	nintegrateRoughRatio  = 0.01
	// nintegrateNegligible is an absolute error below which an inner integral is accepted whatever its
	// size: next to the smallest float64 numbers no relative accuracy is left. It is part of the error
	// estimate, so an integral that is itself this small is declined.
	nintegrateNegligible = 1e-290
	// nintegrateEdgeWork bounds the work on an integrand with a jump, in evaluations in float64; one at
	// 256 bits counts as nintegrateBigWork, or as nintegrateSpecialWork when the integrand has a function
	// without an evaluation in float64 (gamma takes half a millisecond). When it is used up, the value is reported with its estimate if that
	// is at most nintegrateRoughAccuracy of the integral of |f|. The integrand is bounded near a
	// jump, so there the estimate is a measure of the error; a divergent integral does not get below it.
	nintegrateEdgeWork      = 10000000
	nintegrateBigWork       = 150
	nintegrateSpecialWork   = 300
	nintegrateRoughAccuracy = 1e-3
)

// Abscissae of the 21-point Kronrod rule on [-1, 1] (QUADPACK QK21): entries 1, 3, 5, 7 and 9 are those of
// the 10-point Gauss rule. The three tables were computed from the definition of the rules (the roots of the
// Legendre and Stieltjes polynomials, and the moments), and TestNIntegrateMultipleRuleExactness checks them.
var gk21Nodes = [11]float64{
	0.995657163025808080735527280689003,
	0.973906528517171720077964012084452,
	0.930157491355708226001207180059508,
	0.865063366688984510732096688423493,
	0.780817726586416897063717578345042,
	0.679409568299024406234327365114874,
	0.562757134668604683339000099272694,
	0.433395394129247190799265943165784,
	0.294392862701460198131126603103866,
	0.148874338981631210884826001129720,
	0,
}

// Weights of the 21-point Kronrod rule.
var gk21KronrodWeights = [11]float64{
	0.011694638867371874278064396062192,
	0.032558162307964727478818972459390,
	0.054755896574351996031381300244580,
	0.075039674810919952767043140916190,
	0.093125454583697605535065465083366,
	0.109387158802297641899210590325805,
	0.123491976262065851077958109831074,
	0.134709217311473325928054001771707,
	0.142775938577060080797094273138717,
	0.147739104901338491374841515972068,
	0.149445554002916905664936468389821,
}

// Weights of the 10-point Gauss rule, for the nodes gk21Nodes[1], [3], [5], [7], [9].
var gk21GaussWeights = [5]float64{
	0.066671344308688137593568809893332,
	0.149451349150580593145776339657697,
	0.219086362515982043995534934228163,
	0.269266719309996355091226921569469,
	0.295524224714752870173892994651338,
}

// nintegrateTolerance is the tolerance of the outermost of n integrals, relative to the integral of |f|.
func nintegrateTolerance(n int) float64 {
	switch n {
	case 1:
		return nintegrateRelativeTolerance
	case 2:
		return 1e-10
	}
	return 1e-8
}

// nintegrateFunction evaluates one expression, the integrand or a bound, at a real point.
type nintegrateFunction struct {
	big   *AnswerEvaluator
	float ast.Expr // set for an expression of the float64 evaluator (callsFloat64OnlyFunction)
}

func newNIntegrateFunction(parsed ast.Expr, text string) (*nintegrateFunction, error) {
	if !needsStepValues(parsed) && callsFloat64OnlyFunction(parsed) {
		return &nintegrateFunction{float: normalizeStandaloneExpr(parsed, "")}, nil
	}
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		return nil, err
	}
	if needsStepValues(parsed) {
		ev.EvaluateSteps()
	}
	return &nintegrateFunction{big: ev}, nil
}

// at returns the value at 256 bits and as a float64. A value that is not real or not finite is an error.
func (f *nintegrateFunction) at(point map[string]*big.Float) (*big.Float, float64, error) {
	if f.float != nil {
		rounded := make(map[string]float64, len(point))
		for name, v := range point {
			rounded[strings.ToLower(name)], _ = v.Float64()
		}
		v, err := evalNumericExprFloat64(f.float, rounded)
		if err != nil {
			return nil, 0, err
		}
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return nil, 0, errors.New("the value is not finite")
		}
		return rsBFloat().SetFloat64(v), v, nil
	}
	v := f.big.EvalReal(point)
	if v.Err != "" {
		return nil, 0, errors.New(v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	if math.IsInf(re, 0) {
		return nil, 0, errors.New("the value is not finite")
	}
	if math.Abs(im) > 1e-13*math.Max(1, math.Abs(re)) {
		return nil, 0, errors.New("the value is not real")
	}
	return v.Re, re, nil
}

// nintegrateBound is one bound: infinite (sign -1 or 1), a constant, or a function of the variables
// further out.
type nintegrateBound struct {
	text     string
	infinite int
	constant *big.Float
	function *nintegrateFunction
}

// nintegrateInfiniteBound reads an infinite bound: its sign, or 0 for any other text.
func nintegrateInfiniteBound(raw string) int {
	raw = strings.TrimSpace(raw)
	switch strings.ToLower(strings.TrimLeft(raw, "+-")) {
	case "oo", "inf", "infinity", "∞":
		if strings.Count(raw, "-")%2 == 1 {
			return -1
		}
		return 1
	}
	return 0
}

// NIntegrateInfiniteBound reports whether raw is an infinite bound, as nintegrate reads one.
func NIntegrateInfiniteBound(raw string) bool { return nintegrateInfiniteBound(raw) != 0 }

type nintegrateVariable struct {
	name         string
	lower, upper nintegrateBound
}

// nintegrateProblem is an iterated integral while it is computed.
type nintegrateProblem struct {
	ctx        context.Context
	integrand  *nintegrateFunction
	variables  []nintegrateVariable // innermost first
	tolerances []float64            // parallel to variables
	point      map[string]*big.Float
	// fast is the integrand in float64 with an error bound, nil if it has none; rounded is the point it
	// is evaluated at, parallel to variables.
	fast    boundedFloatFunc
	rounded []boundedFloat
	// evaluations counts the evaluations of the integrand, those of the workers included.
	evaluations    *atomic.Int64
	maxEvaluations int
	// edges finds the jumps of the integrand on a line, nil if it has none. work counts towards
	// nintegrateEdgeWork then.
	edges *nintegrateEdges
	work  *atomic.Int64
	// workers are copies of the problem, each with evaluators and a point of its own, that compute the
	// samples of the outermost integral side by side. A copy has none.
	workers []*nintegrateProblem
	// outer and outerTolerance are the outermost integral and its tolerance after its last halving, for
	// when the evaluations run out.
	outer          nintegrateSample
	outerTolerance float64
}

// nintegrateSample is a value, the estimate of its error and the integral of |f| behind it.
type nintegrateSample struct{ value, err, abs float64 }

// NIntegrateRanges is the integral of expr over the ranges, the innermost first. A bound may contain
// the variables of the ranges after its own. expr must contain no symbol but the variables. The
// computation ends with the error of ctx when ctx is done.
func NIntegrateRanges(ctx context.Context, expr string, ranges []IntegrationRange) (*NIntegrateResult, error) {
	if len(ranges) == 1 && nintegrateInfiniteBound(ranges[0].Lower) == 0 && nintegrateInfiniteBound(ranges[0].Upper) == 0 {
		return NIntegrateString(expr, ranges[0].Variable, ranges[0].Lower, ranges[0].Upper)
	}
	if len(ranges) == 1 {
		if res, handled, err := nintegrateByCases(ctx, expr, ranges[0]); handled {
			return res, err
		}
	}
	return nintegrateRangesWithin(ctx, expr, ranges, nintegrateTolerance(len(ranges)))
}

func nintegrateRangesWithin(ctx context.Context, expr string, ranges []IntegrationRange, tolerance float64) (*NIntegrateResult, error) {
	p, hasVariable, err := newNIntegrateProblem(ctx, expr, ranges, tolerance)
	if err != nil {
		return nil, err
	}
	if len(ranges) > 1 {
		for range min(runtime.GOMAXPROCS(0), len(gk21Nodes)*2-1) {
			worker, _, err := newNIntegrateProblem(ctx, expr, ranges, tolerance)
			if err != nil {
				return nil, err
			}
			worker.evaluations, worker.work = p.evaluations, p.work
			p.workers = append(p.workers, worker)
		}
	}
	return p.result(hasVariable)
}

// result computes the integral.
func (p *nintegrateProblem) result(hasVariable bool) (*NIntegrateResult, error) {
	total, err := p.integral(len(p.variables)-1, 0)
	rough := false
	if errors.Is(err, errNIntegrateEvaluations) {
		if p.edges == nil || p.outerTolerance == 0 || p.outer.err > nintegrateRoughAccuracy*p.outer.abs {
			return nil, p.outOfEvaluations()
		}
		total, rough, err = p.outer, true, nil
	}
	if err != nil {
		return nil, err
	}
	evaluations := int(p.evaluations.Load())
	if evaluations > 0 && total.abs == 0 && hasVariable {
		return nil, fmt.Errorf("the integrand is 0 at each of the %d points sampled: it is 0, or the samples miss where it is not", evaluations)
	}
	method := NIntegrateMultipleMethod
	if len(p.variables) == 1 {
		method = NIntegrateInfiniteMethod
	}
	return &NIntegrateResult{Value: total.value, ErrorEstimate: total.err, Evaluations: evaluations, Method: method, Rough: rough}, nil
}

// newNIntegrateProblem reads the integrand and the ranges. hasVariable tells whether the integrand
// contains one of the variables.
func newNIntegrateProblem(ctx context.Context, expr string, ranges []IntegrationRange, tolerance float64) (p *nintegrateProblem, hasVariable bool, err error) {
	p = &nintegrateProblem{ctx: ctx, point: map[string]*big.Float{}, evaluations: new(atomic.Int64), work: new(atomic.Int64), maxEvaluations: nintegrateMultipleMaxEvaluations}
	if len(ranges) == 1 {
		p.maxEvaluations = nintegrateMaxEvaluations
	}
	seen := map[string]bool{}
	for _, r := range ranges {
		name := strings.TrimSpace(r.Variable)
		if seen[name] {
			return nil, false, fmt.Errorf("%w: %s is a variable of integration twice", ErrNumericInput, name)
		}
		seen[name] = true
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, false, fmt.Errorf("%w: %v", ErrNumericInput, err)
	}
	if hasVariable, err = nintegrateSymbols(parsed, seen, nil); err != nil {
		return nil, false, err
	}
	if p.integrand, err = newNIntegrateFunction(parsed, expr); err != nil {
		return nil, false, err
	}
	usesFloat := p.integrand.float != nil
	integrated := map[string]bool{}
	for _, r := range ranges {
		v := nintegrateVariable{name: strings.TrimSpace(r.Variable)}
		integrated[v.name] = true
		if v.lower, err = newNIntegrateBound(r.Lower, seen, integrated); err != nil {
			return nil, false, err
		}
		if v.upper, err = newNIntegrateBound(r.Upper, seen, integrated); err != nil {
			return nil, false, err
		}
		if v.lower.infinite != 0 && v.lower.infinite == v.upper.infinite {
			return nil, false, fmt.Errorf("both bounds of %s are %s", v.name, v.lower.text)
		}
		for _, b := range []nintegrateBound{v.lower, v.upper} {
			usesFloat = usesFloat || b.function != nil && b.function.float != nil
		}
		p.variables = append(p.variables, v)
	}
	if usesFloat {
		// evalNumericExprFloat64 reads names without regard to case.
		lower := map[string]bool{}
		for name := range seen {
			if lower[strings.ToLower(name)] {
				return nil, false, fmt.Errorf("two variables differ only in case, which the evaluator of abs, sgn, floor and ceil does not tell apart: %s", name)
			}
			lower[strings.ToLower(name)] = true
		}
	}
	p.edges = newNIntegrateEdges(parsed, p.variables)
	if p.integrand.float == nil && (p.edges != nil || !needsStepValues(parsed)) {
		names := make([]string, len(ranges))
		for i, v := range p.variables {
			names[i] = v.name
		}
		p.fast, p.rounded = compileBoundedFloat(parsed, names), make([]boundedFloat, len(ranges))
	}
	p.tolerances = make([]float64, len(ranges))
	for k := len(ranges) - 1; k >= 0; k-- {
		p.tolerances[k] = tolerance
		tolerance *= nintegrateInnerFactor
	}
	return p, hasVariable, nil
}

// nintegrateSymbols checks that parsed has no symbol but the variables and the constants, and none of
// the variables in integrated.
func nintegrateSymbols(parsed ast.Expr, variables, integrated map[string]bool) (hasVariable bool, err error) {
	symbols := map[string]bool{}
	collectSymbolNames(parsed, symbols)
	for _, name := range sortedSymbolNames(symbols) {
		switch {
		case integrated[name]:
			return false, fmt.Errorf("%w: it uses %s, which is integrated by then: a bound may use only the variables after its own", ErrNumericInput, name)
		case variables[name]:
			hasVariable = true
		case name == "e", name == "pi", name == "i", name == "I":
		default:
			return false, fmt.Errorf("%w: the symbol %s has no numeric value", ErrNumericInput, name)
		}
	}
	return hasVariable, nil
}

func newNIntegrateBound(raw string, variables, integrated map[string]bool) (nintegrateBound, error) {
	b := nintegrateBound{text: strings.TrimSpace(raw)}
	if b.infinite = nintegrateInfiniteBound(raw); b.infinite != 0 {
		return b, nil
	}
	unreadable := func(err error) error {
		return fmt.Errorf("%w: the bound %s: %s", ErrNumericInput, b.text, strings.TrimPrefix(err.Error(), ErrNumericInput.Error()+": "))
	}
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return b, unreadable(err)
	}
	hasVariable, err := nintegrateSymbols(parsed, variables, integrated)
	if err != nil {
		return b, unreadable(err)
	}
	f, err := newNIntegrateFunction(parsed, raw)
	if err != nil {
		return b, unreadable(err)
	}
	if hasVariable {
		b.function = f
		return b, nil
	}
	if b.constant, _, err = f.at(nil); err != nil {
		return b, unreadable(err)
	}
	return b, nil
}

// bound is the value of a finite bound of the k-th variable at the current point.
func (p *nintegrateProblem) bound(k int, b *nintegrateBound) (*big.Float, error) {
	if b.function == nil {
		return b.constant, nil
	}
	v, _, err := b.function.at(p.point)
	if err != nil {
		return nil, fmt.Errorf("the bound %s of %s has no real value%s: %v", b.text, p.variables[k].name, p.where(k+1), err)
	}
	return v, nil
}

// where names the current values of the variables from the k-th outwards: " at x = 0.5, y = 0.25".
func (p *nintegrateProblem) where(k int) string {
	var parts []string
	for ; k < len(p.variables); k++ {
		x, _ := p.point[p.variables[k].name].Float64()
		parts = append(parts, p.variables[k].name+" = "+nsolveNumber(x))
	}
	if len(parts) == 0 {
		return ""
	}
	return " at " + strings.Join(parts, ", ")
}

// nintegrateMap is the change of variable of one integral: from u on (0, 1) to x between lo and hi,
// where a nil bound is infinite.
type nintegrateMap struct {
	lo, hi *big.Float
	width  *big.Float // hi - lo, when both are finite
	size   float64    // width as a float64
}

// at returns x and dx/du for the sample at distance d from 0 (upper false) or from 1 (upper true).
func (m *nintegrateMap) at(d float64, upper bool) (x *big.Float, jacobian float64) {
	u, v := d, 1-d
	if upper {
		u, v = v, u
	}
	skewed := 1 + nintegrateSkew*u
	w, wc := (1+nintegrateSkew)*u/skewed, v/skewed // wc = 1 - w, without cancellation
	dw := (1 + nintegrateSkew) / (skewed * skewed)
	from := func(origin *big.Float, offset float64) *big.Float {
		return rsBFloat().Add(origin, rsBFloat().SetFloat64(offset))
	}
	switch {
	case m.width != nil:
		dx := 6 * w * wc * m.size * dw
		if w <= 0.5 {
			step := rsBFloat().Mul(m.width, rsBFloat().SetFloat64(w*w*(1+2*wc)))
			return step.Add(m.lo, step), dx
		}
		step := rsBFloat().Mul(m.width, rsBFloat().SetFloat64(wc*wc*(1+2*w)))
		return step.Sub(m.hi, step), dx
	case m.lo != nil:
		return from(m.lo, w*w/wc), w * (1 + wc) / (wc * wc) * dw
	case m.hi != nil:
		return from(m.hi, -w*w/wc), w * (1 + wc) / (wc * wc) * dw
	}
	t := w - wc
	return rsBFloat().SetFloat64(t / (4 * w * wc)), (1 + t*t) / (8 * w * w * wc * wc) * dw
}

// nintegrateSpan is one panel: the samples at a distance between near and far from 0, or from 1 when
// upper is set.
type nintegrateSpan struct {
	m         *nintegrateMap
	near, far float64
	upper     bool
	nintegrateSample
	// stallErr is the estimate of the ancestor that is halvings generations back, against which
	// nintegrateStallHalvings is counted.
	stallErr float64
	halvings int
}

// nintegrateSpans orders the panels by decreasing error estimate.
type nintegrateSpans []nintegrateSpan

func (h nintegrateSpans) Len() int           { return len(h) }
func (h nintegrateSpans) Less(i, j int) bool { return h[i].err > h[j].err }
func (h nintegrateSpans) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *nintegrateSpans) Push(x any)        { *h = append(*h, x.(nintegrateSpan)) }
func (h *nintegrateSpans) Pop() any {
	old := *h
	p := old[len(old)-1]
	*h = old[:len(old)-1]
	return p
}

// halves returns the two halves of a panel. The first panel, (0, 1), splits into one panel at each end.
func (s nintegrateSpan) halves() [2]nintegrateSpan {
	if s.near == 0 && s.far == 1 {
		return [2]nintegrateSpan{{m: s.m, far: 0.5}, {m: s.m, far: 0.5, upper: true}}
	}
	mid := s.near + (s.far-s.near)/2
	return [2]nintegrateSpan{{m: s.m, near: s.near, far: mid, upper: s.upper}, {m: s.m, near: mid, far: s.far, upper: s.upper}}
}

// integral is the integral over the variables 0 to k at the current values of the others. It is
// accepted at the error negligible even if its relative tolerance is not reached.
func (p *nintegrateProblem) integral(k int, negligible float64) (nintegrateSample, error) {
	if k < 0 {
		p.evaluations.Add(1)
		if p.fast != nil {
			if v := p.fast(p.rounded); v.usable(negligible) {
				if p.edges != nil {
					p.work.Add(1)
				}
				return nintegrateSample{value: v.v, err: v.err, abs: math.Abs(v.v)}, nil
			}
		}
		if p.edges != nil {
			switch {
			case p.integrand.float != nil:
				p.work.Add(1)
			case p.fast != nil:
				p.work.Add(nintegrateBigWork)
			default:
				p.work.Add(nintegrateSpecialWork)
			}
		}
		_, v, err := p.integrand.at(p.point)
		if err != nil {
			v, err = p.besidePoint(err)
		}
		if err != nil {
			return nintegrateSample{}, fmt.Errorf("the integrand has no real value%s: %v", p.where(0), err)
		}
		return nintegrateSample{value: v, abs: math.Abs(v)}, nil
	}
	variable := &p.variables[k]
	defer delete(p.point, variable.name)
	m, sign, err := p.variableMap(k)
	if err != nil || m == nil {
		return nintegrateSample{}, err
	}
	outermost := k == len(p.variables)-1
	tolerance := p.tolerances[k]
	spans := &nintegrateSpans{}
	for _, part := range p.edges.cut(k, m) {
		first := nintegrateSpan{m: part, far: 1}
		if err := p.sampleSpan(k, &first, negligible/tolerance); err != nil {
			return nintegrateSample{}, err
		}
		first.stallErr = first.err
		heap.Push(spans, first)
	}
	for {
		var total nintegrateSample
		for _, s := range *spans {
			total.value, total.err, total.abs = total.value+s.value, total.err+s.err, total.abs+s.abs
		}
		if outermost {
			p.outer, p.outerTolerance = total, tolerance*total.abs
			p.outer.value *= sign
		}
		if total.err <= math.Max(tolerance*total.abs, negligible) {
			total.value *= sign
			return total, nil
		}
		worst := heap.Pop(spans).(nintegrateSpan)
		stalled := worst.halvings >= nintegrateStallHalvings && worst.err > worst.stallErr/2
		if worst.halvings >= nintegrateStallHalvings {
			worst.stallErr, worst.halvings = worst.err, 0
		}
		narrow := worst.far-worst.near < nintegrateMinPanelUlps*(math.Nextafter(worst.far, math.Inf(1))-worst.far)
		if stalled || narrow {
			return nintegrateSample{}, p.notConverged(k, &worst, total.err, tolerance*total.abs)
		}
		halves := worst.halves()
		for i := range halves {
			if err := p.sampleSpan(k, &halves[i], math.Max(total.abs, negligible/tolerance)); err != nil {
				return nintegrateSample{}, err
			}
		}
		change := math.Abs(worst.value - halves[0].value - halves[1].value)
		for _, half := range halves {
			if change > nintegrateRoughRatio*worst.err {
				half.err = math.Max(half.err, nintegrateHalvingPart*change)
			}
			half.stallErr, half.halvings = worst.stallErr, worst.halvings+1
			heap.Push(spans, half)
		}
	}
}

// variableMap evaluates the bounds of the k-th variable. sign is -1 for bounds in decreasing order.
// The map is nil when the bounds are equal, and the integral 0.
func (p *nintegrateProblem) variableMap(k int) (m *nintegrateMap, sign float64, err error) {
	v := &p.variables[k]
	var ends [2]*big.Float
	for i, b := range []*nintegrateBound{&v.lower, &v.upper} {
		if b.infinite == 0 {
			if ends[i], err = p.bound(k, b); err != nil {
				return nil, 0, err
			}
		}
	}
	m, sign = &nintegrateMap{lo: ends[0], hi: ends[1]}, 1
	reversed := v.lower.infinite > v.upper.infinite
	if ends[0] != nil && ends[1] != nil {
		order := ends[0].Cmp(ends[1])
		if order == 0 {
			return nil, 0, nil
		}
		reversed = order > 0
	}
	if reversed {
		m.lo, m.hi, sign = m.hi, m.lo, -1
	}
	return newNIntegrateMap(m.lo, m.hi), sign, nil
}

// sampleSpan applies the two rules to the integral over the k-th variable on one panel. scale is the
// integral of |f| so far, or 0 for none: an inner integral may stop at the error that is its tolerance
// times scale after it is multiplied by dx/du. The same holds for the float64 value of the integrand.
func (p *nintegrateProblem) sampleSpan(k int, s *nintegrateSpan, scale float64) error {
	if err := p.ctx.Err(); err != nil {
		return err
	}
	if k == 0 && p.evaluations.Load()+21 > int64(p.maxEvaluations) {
		return errNIntegrateEvaluations
	}
	if p.edges != nil && p.work.Load() > nintegrateEdgeWork {
		return errNIntegrateEvaluations
	}
	half := (s.far - s.near) / 2
	center := s.near + half
	var samples [21]nintegrateSample // at node i/2, on the side below the centre for even i
	sample := func(p *nintegrateProblem, i int) (err error) {
		node := gk21Nodes[i/2]
		side := float64(2*(i%2) - 1)
		d, upper := center+side*half*node, s.upper
		if d > 0.5 {
			// Only on the first panel, (0, 1): the distance from the nearer end is exact there.
			d, upper = half*(1-node), true
		}
		samples[i], err = p.sample(k, s.m, d, upper, scale)
		return err
	}
	if err := p.eachSample(k, len(samples), sample); err != nil {
		return err
	}
	var kronrod nintegrateSample
	var gauss float64
	for i, v := range samples {
		weight := gk21KronrodWeights[i/2]
		kronrod.value += weight * v.value
		kronrod.err += weight * v.err
		kronrod.abs += weight * v.abs
		if i/2%2 == 1 {
			gauss += gk21GaussWeights[i/4] * v.value
		}
	}
	s.value, s.abs = half*kronrod.value, half*kronrod.abs
	s.err = math.Max(math.Abs(half*(kronrod.value-gauss)), 50*0x1p-52*s.abs) + half*kronrod.err
	if math.IsNaN(s.err) || math.IsInf(s.err, 0) || math.IsInf(s.abs, 0) {
		return fmt.Errorf("the integral over %s%s exceeds the range of float64", p.variables[k].name, p.where(k+1))
	}
	return nil
}

// sample is the integral over the variables before the k-th one at one sample of it, times dx/du.
func (p *nintegrateProblem) sample(k int, m *nintegrateMap, d float64, upper bool, scale float64) (nintegrateSample, error) {
	name := p.variables[k].name
	x, jacobian := m.at(d, upper)
	if math.IsInf(jacobian, 0) || x.IsInf() {
		return nintegrateSample{}, fmt.Errorf("the integral over %s%s needs a point beyond the range of float64", name, p.where(k+1))
	}
	p.point[name] = x
	if p.fast != nil {
		v, _ := x.Float64()
		p.rounded[k] = boundedFloat{v, floatUnit * math.Abs(v)}
	}
	if p.edges != nil {
		p.edges.point[k], _ = x.Float64()
	}
	negligible := nintegrateNegligible
	if jacobian > 0 {
		negligible = math.Max(negligible, nintegrateInnerFactor*p.tolerances[k]*scale/jacobian)
	}
	v, err := p.integral(k-1, negligible)
	return nintegrateSample{v.value * jacobian, v.err * jacobian, v.abs * jacobian}, err
}

// eachSample calls sample for 0 to n-1: on the workers for the outermost variable of several, and one
// after the other otherwise. The error is that of the lowest number that has one, so the samples, and
// the result, do not depend on the number of workers.
func (p *nintegrateProblem) eachSample(k, n int, sample func(p *nintegrateProblem, i int) error) error {
	if len(p.workers) == 0 || k != len(p.variables)-1 {
		for i := range n {
			if err := sample(p, i); err != nil {
				return err
			}
		}
		return nil
	}
	errs := make([]error, n)
	var next atomic.Int64
	var wg sync.WaitGroup
	panics := make(chan any, len(p.workers))
	for _, worker := range p.workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			defer func() {
				if r := recover(); r != nil {
					panics <- r
				}
			}()
			for i := int(next.Add(1)) - 1; i < n; i = int(next.Add(1)) - 1 {
				errs[i] = sample(worker, i)
			}
		}()
	}
	wg.Wait()
	select {
	case r := <-panics:
		panic(r) // on the caller's goroutine, where the command recovers
	default:
	}
	for _, err := range errs {
		if err != nil {
			return err
		}
	}
	return nil
}

// errNIntegrateEvaluations ends a computation that used up its evaluations.
var errNIntegrateEvaluations = errors.New("out of evaluations")

// outOfEvaluations declines the whole integral, whose outermost estimate is what matters.
func (p *nintegrateProblem) outOfEvaluations() error {
	evaluations := p.evaluations.Load()
	if p.edges == nil {
		evaluations = int64(p.maxEvaluations)
	}
	const cause = "(a singularity, or an integrand that oscillates too fast or has too many variables)"
	if p.outerTolerance == 0 {
		return fmt.Errorf("no error estimate was reached within %d evaluations of the integrand %s", evaluations, cause)
	}
	return fmt.Errorf("the error estimate %.2g did not reach the tolerance %.2g within %d evaluations of the integrand %s",
		p.outer.err, p.outerTolerance, evaluations, cause)
}

// notConverged declines the integral over the k-th variable, whose estimate is largest on s.
func (p *nintegrateProblem) notConverged(k int, s *nintegrateSpan, err, tolerance float64) error {
	name, m := p.variables[k].name, s.m
	end := func(d float64) string {
		if d == 0 {
			end := m.lo
			if s.upper {
				end = m.hi
			}
			if end == nil {
				return "infinity"
			}
			x, _ := end.Float64()
			return nsolveNumber(x)
		}
		x, _ := m.at(d, s.upper)
		v, _ := x.Float64()
		return nsolveNumber(v)
	}
	return fmt.Errorf("integrating over %s%s: the error estimate %.2g did not reach the tolerance %.2g; it is largest for %s between %s and %s and does not decrease there (the integral diverges, or has a singularity inside its bounds)",
		name, p.where(k+1), err, tolerance, name, end(s.near), end(s.far))
}
