package polynomial

// Numeric value of a definite integral over a finite interval, for the nintegrate command.
//
// METHOD. Globally adaptive Gauss-Kronrod quadrature: on each panel the 15-point Kronrod rule gives
// the value and its difference from the embedded 7-point Gauss rule gives the error estimate; the
// panel with the largest estimate is halved until the estimates add up to the tolerance. The nodes
// and weights are those of QUADPACK's QK15 (R. Piessens, E. de Doncker-Kapenga, C. W. Überhuber,
// D. K. Kahaner, QUADPACK: A Subroutine Package for Automatic Integration, Springer 1983);
// TestNIntegrateRuleExactness checks them by the degrees the two rules integrate exactly (22 and 13).
//
// The rule never evaluates the integrand at the ends of a panel, so a bound where the integrand has
// no value but the integral exists (sin(x)/x at 0, log(x) at 0, 1/sqrt(x) at 0) needs no special
// handling: the panels shrink towards it until the estimate is met, or the integral is declined.
//
// ARITHMETIC. float64. The integrand is evaluated by the 256-bit evaluator of evalf (nsolve.go,
// numericRealFunction) and each value rounded to float64; the sums are float64 sums.
//
// FUNCTIONS BY CASES. The interval is cut at the points where the case changes, when these are found
// exactly (nintegrateByCases, piecewise_numeric.go), and the parts are added. Otherwise the halving
// closes in on the changes as it does on the jump of sign(x). max, min and heaviside go the same way.
//
// THE ERROR ESTIMATE is the sum over the panels of |K15 - G7|, each raised to the rounding floor
// 50 * 2^-52 * (integral of |f| over the panel by K15). It is the plain difference of the two rules,
// without QUADPACK's (200*err/resasc)^1.5 sharpening, so for a smooth integrand it is far above the
// error of the K15 value that is returned. It is an estimate from 15 samples a panel and not a
// bound: a feature narrower than the spacing of the nodes that every sample misses is not seen.
//
// DECLINED, never a number: a node where the integrand has no real value (a pole that a node hits,
// a branch where the value is complex), and an estimate that does not reach the tolerance within
// nintegrateMaxEvaluations evaluations, or before the panel with the largest estimate is too narrow
// to halve (a pole or another non-integrable singularity inside or at the end of the interval: the
// estimate of the panel next to it does not decrease). The second rule also declines an integrable
// singularity at a point other than 0 that float64 numbers cannot resolve, such as 1/sqrt(x - 1)
// at 1.

import (
	"container/heap"
	"context"
	"fmt"
	"math"
	"strings"
)

const (
	// NIntegrateMethod is the "method" of nintegrate.
	NIntegrateMethod = "adaptive-gauss-kronrod-7-15"
	// nintegrateRelativeTolerance: the integral is accepted when the error estimate is at most
	// this times the estimate of the integral of |f|.
	nintegrateRelativeTolerance = 1e-12
	// nintegrateMaxEvaluations bounds the evaluations of the integrand.
	nintegrateMaxEvaluations = 200000
	// nintegrateMinPanelUlps: the narrowest panel that is still halved, in rounding units of its
	// larger end.
	nintegrateMinPanelUlps = 128
)

// Abscissae of the 15-point Kronrod rule on [-1, 1] (QUADPACK QK15, xgk): entries 1, 3, 5 and 7
// (counting from 0) are the abscissae of the 7-point Gauss rule.
var gk15Nodes = [8]float64{
	0.991455371120812639206854697526329,
	0.949107912342758524526189684047851,
	0.864864423359769072789712788640926,
	0.741531185599394439863864773280788,
	0.586087235467691130294144838258730,
	0.405845151377397166906606412076961,
	0.207784955007898467600689403773245,
	0.000000000000000000000000000000000,
}

// Weights of the 15-point Kronrod rule (QUADPACK QK15, wgk).
var gk15KronrodWeights = [8]float64{
	0.022935322010529224963732008058970,
	0.063092092629978553290700663189204,
	0.104790010322250183839876322541518,
	0.140653259715525918745189590510238,
	0.169004726639267902826583426598550,
	0.190350578064785409913256402421014,
	0.204432940075298892414161999234649,
	0.209482141084727828012999174891714,
}

// Weights of the 7-point Gauss rule (QUADPACK QK15, wg), for the nodes gk15Nodes[1], [3], [5], [7].
var gk15GaussWeights = [4]float64{
	0.129484966168869693270611432679082,
	0.279705391489276667901467771423780,
	0.381830050505118944950369775488975,
	0.417959183673469387755102040816327,
}

// NIntegrateResult is the value NIntegrateString computed and what it measured.
type NIntegrateResult struct {
	Value float64
	// ErrorEstimate is the absolute error estimate described in the file header.
	ErrorEstimate float64
	// Evaluations counts the evaluations of the integrand.
	Evaluations int
	Method      string
	// Rough is set when the estimate did not reach the tolerance within the evaluations allowed: a
	// multiple integral across a jump (nintegrateEdgeWork).
	Rough bool
}

// nintegratePanel is one subinterval with its Kronrod value, error estimate and integral of |f|.
type nintegratePanel struct {
	a, b            float64
	value, err, abs float64
}

// nintegrateHeap orders the panels by decreasing error estimate.
type nintegrateHeap []nintegratePanel

func (h nintegrateHeap) Len() int           { return len(h) }
func (h nintegrateHeap) Less(i, j int) bool { return h[i].err > h[j].err }
func (h nintegrateHeap) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *nintegrateHeap) Push(x any)        { *h = append(*h, x.(nintegratePanel)) }
func (h *nintegrateHeap) Pop() any {
	old := *h
	p := old[len(old)-1]
	*h = old[:len(old)-1]
	return p
}

// gk15Panel applies the two rules to f on [a, b]: 15 evaluations.
func gk15Panel(f numericRealFunc, a, b float64) (nintegratePanel, error) {
	center, half := a+(b-a)/2, (b-a)/2
	var kronrod, gauss, abs float64
	add := func(k int, v float64) {
		kronrod += gk15KronrodWeights[k] * v
		abs += gk15KronrodWeights[k] * math.Abs(v)
		if k%2 == 1 {
			gauss += gk15GaussWeights[k/2] * v
		}
	}
	for k, node := range gk15Nodes {
		offsets := []float64{-half * node, half * node}
		if node == 0 {
			offsets = offsets[:1]
		}
		for _, off := range offsets {
			x := center + off
			v, err := f(x)
			if err != nil {
				return nintegratePanel{}, &nintegratePointError{x: x, err: err}
			}
			add(k, v)
		}
	}
	p := nintegratePanel{a: a, b: b, value: half * kronrod, abs: half * abs}
	p.err = math.Max(math.Abs(half*(kronrod-gauss)), 50*0x1p-52*p.abs)
	return p, nil
}

// nintegratePointError is an integrand without a real value at a node.
type nintegratePointError struct {
	x   float64
	err error
}

func (e *nintegratePointError) Error() string { return e.err.Error() }

// nintegrateAdaptive integrates f over [a, b], a < b.
func nintegrateAdaptive(f numericRealFunc, a, b float64) (*NIntegrateResult, error) {
	first, err := gk15Panel(f, a, b)
	if err != nil {
		return nil, err
	}
	panels := &nintegrateHeap{first}
	evaluations := 15
	// The totals are summed afresh over the panels, so that the rounding of thousands of updates
	// does not enter them.
	totals := func() (value, errSum, abs float64) {
		for _, p := range *panels {
			value, errSum, abs = value+p.value, errSum+p.err, abs+p.abs
		}
		return
	}
	for {
		value, errSum, abs := totals()
		if errSum <= nintegrateRelativeTolerance*abs {
			return &NIntegrateResult{Value: value, ErrorEstimate: errSum, Evaluations: evaluations, Method: NIntegrateMethod}, nil
		}
		worst := heap.Pop(panels).(nintegratePanel)
		mid := worst.a + (worst.b-worst.a)/2
		// A panel narrower than nintegrateMinPanelUlps rounding units cannot be halved: the 15 nodes
		// of each half would no longer be distinct float64 numbers, and the two rules would then
		// agree by collapsing onto the same few samples, whatever the integrand does there.
		scale := math.Max(math.Abs(worst.a), math.Abs(worst.b))
		tooNarrow := worst.b-worst.a < nintegrateMinPanelUlps*(math.Nextafter(scale, math.Inf(1))-scale)
		if evaluations+30 > nintegrateMaxEvaluations || tooNarrow || mid <= worst.a || mid >= worst.b {
			return nil, &nintegrateNotConverged{value: value, err: errSum, tolerance: nintegrateRelativeTolerance * abs,
				evaluations: evaluations, a: worst.a, b: worst.b}
		}
		left, err := gk15Panel(f, worst.a, mid)
		if err != nil {
			return nil, err
		}
		right, err := gk15Panel(f, mid, worst.b)
		if err != nil {
			return nil, err
		}
		evaluations += 30
		heap.Push(panels, left)
		heap.Push(panels, right)
	}
}

// nintegrateNotConverged is an error estimate that did not reach the tolerance.
type nintegrateNotConverged struct {
	value, err, tolerance float64
	evaluations           int
	a, b                  float64 // the panel with the largest estimate
}

func (e *nintegrateNotConverged) Error() string {
	return fmt.Sprintf("the error estimate %.2g did not reach the tolerance %.2g in %d evaluations; it is largest between %s and %s (a singularity there, or an integrand that oscillates too fast)",
		e.err, e.tolerance, e.evaluations, nsolveNumber(e.a), nsolveNumber(e.b))
}

// NIntegrateString is the integral of expr over variable from the bound a to the bound b, both
// expressions with a finite real value, or infinite (nintegrate_multiple.go). expr must contain no
// symbol but the variable.
func NIntegrateString(expr, variable, a, b string) (*NIntegrateResult, error) {
	if NIntegrateInfiniteBound(a) || NIntegrateInfiniteBound(b) {
		return NIntegrateRanges(context.Background(), expr, []IntegrationRange{{variable, a, b}})
	}
	variable = strings.TrimSpace(variable)
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrNumericInput, err)
	}
	if _, err := numericOnlySymbol(parsed, variable); err != nil {
		return nil, err
	}
	bounds := [2]float64{}
	for i, raw := range []string{a, b} {
		if bounds[i], err = numericBoundValue("the bound", raw); err != nil {
			return nil, err
		}
	}
	if res, handled, err := nintegrateByCases(context.Background(), expr, IntegrationRange{variable, a, b}); handled {
		return res, err
	}
	f, err := numericRealFunction(expr, variable)
	if needsStepValues(parsed) {
		f, err = numericFunctionWithSteps(expr, variable)
	}
	if err != nil {
		return nil, err
	}
	lo, hi, sign := bounds[0], bounds[1], 1.0
	if lo == hi {
		return &NIntegrateResult{Method: NIntegrateMethod}, nil
	}
	if lo > hi {
		lo, hi, sign = hi, lo, -1
	}
	res, err := nintegrateAdaptive(f, lo, hi)
	if pointErr, ok := err.(*nintegratePointError); ok {
		return nil, fmt.Errorf("the integrand has no real value at %s = %s, between the bounds: %v", variable, nsolveNumber(pointErr.x), pointErr.err)
	}
	if err != nil {
		return nil, err
	}
	res.Value *= sign
	return res, nil
}
