package polynomial

// The places where a right side of ndsolve changes its form on a condition on the variable alone: where a
// comparison such as t < 1 changes its truth, floor(t) its value, or abs(t - 1), sign and heaviside the sign of
// their argument.
//
// A step of the solver must end at such a place, or its error estimate is worthless there. The places are found by
// evaluating the condition at ndBreakSamples places of the interval and bisecting between two that differ down to neighbouring
// float64 numbers. A condition that holds only between two samples is found where the quantity compared has an
// extremum there; one that oscillates faster than the samples can be missed, and the solver then meets the
// jump inside a step, which it can only shorten.

import (
	"fmt"
	"math"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/internal/f64eval"
	"ferratica/internal/odesolve"
)

const (
	ndBreakSamples = 2000
	ndMostBreaks   = 10000
	// ndSamePlace is the distance, relative to the time, of places that rounding may have separated: the
	// shortest step that the solver takes there.
	ndSamePlace = 0x1p-50
)

// ndSwitch is a quantity in the variable whose state decides the form of a right side.
type ndSwitch struct {
	value *f64eval.Program
	// state is what decides: the sign of the value, or the value itself after a step function.
	state func(v float64) float64
	sign  bool
}

func (s *ndSwitch) at(t float64) (value, state float64) {
	value = s.value.Eval([]float64{t})
	if math.IsNaN(value) || math.IsInf(value, 0) {
		return value, math.MaxFloat64 // a state of its own
	}
	return value, s.state(value)
}

func ndSign(v float64) float64 {
	switch {
	case v > 0:
		return 1
	case v < 0:
		return -1
	}
	return 0
}

// findBreaks finds the places between low and high for all right sides.
func (p *ndProblem) findBreaks(low, high float64) ([]odesolve.Break, error) {
	list := slices.Clone(p.right)
	for _, row := range p.matrix {
		list = append(list, row...)
	}
	list = append(list, p.rest...)
	switches := map[string]*ndSwitch{}
	for _, e := range list {
		p.collectSwitches(e, switches)
	}
	var out []odesolve.Break
	keys := make([]string, 0, len(switches))
	for key := range switches {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	for _, key := range keys {
		out = switches[key].breaks(low, high, out)
		if len(out) > ndMostBreaks {
			return nil, fmt.Errorf("the right side changes its form at more than %d places of the interval", ndMostBreaks)
		}
	}
	slices.SortFunc(out, func(a, b odesolve.Break) int {
		switch {
		case a.Before < b.Before:
			return -1
		case a.Before > b.Before:
			return 1
		}
		return 0
	})
	// t < 1/3 and 3*t < 1 may change at neighbouring numbers. They are one place. The length of the interval
	// has no part in this: a pulse is as wide in a long one. The solver takes a segment between two places in
	// one step, however short it is.
	merged := out[:0]
	for _, b := range out {
		if k := len(merged) - 1; k >= 0 && b.Before-merged[k].After <= ndSamePlace*math.Abs(b.Before) {
			merged[k].After = math.Max(merged[k].After, b.After)
			continue
		}
		merged = append(merged, b)
	}
	return merged, nil
}

// collectSwitches adds the quantities in the variable alone that e compares or steps on.
func (p *ndProblem) collectSwitches(e ast.Expr, out map[string]*ndSwitch) {
	add := func(quantity ast.Expr, state func(float64) float64, sign bool) {
		symbols := map[string]bool{}
		collectSymbolNames(quantity, symbols)
		if !symbols[p.variable] || len(p.tops(quantity, 0)) > 0 {
			return
		}
		key := fmt.Sprintf("%t %s", sign, ast.Format(quantity))
		if out[key] != nil {
			return
		}
		if program, err := f64eval.CompileWith(quantity, []string{p.variable}, p.elsewhere); err == nil {
			out[key] = &ndSwitch{value: program, state: state, sign: sign}
		}
	}
	itself := func(v float64) float64 { return v }
	switch n := e.(type) {
	case *ast.UnaryExpr:
		p.collectSwitches(n.Expr, out)
	case *ast.BinaryExpr:
		p.collectSwitches(n.Left, out)
		p.collectSwitches(n.Right, out)
	case *ast.CallExpr:
		if n.Callee == nil {
			return
		}
		for _, arg := range n.Args {
			p.collectSwitches(arg, out)
		}
		if _, left, right, ok := ast.ComparisonParts(e); ok {
			add(ast.NewSub(left, right), ndSign, true)
			return
		}
		switch name := strings.ToLower(n.Callee.Name); name {
		case "heaviside", "sign", "sgn", "abs", "modulus":
			if len(n.Args) == 1 {
				add(n.Args[0], ndSign, true)
			}
		case "floor", "ceil", "ceiling", "trunc", "round":
			add(e, itself, false)
		case "frac":
			add(ast.NewCall("trunc", n.Args...), itself, false)
		case "mod":
			if len(n.Args) == 2 {
				add(ast.NewCall("floor", ast.NewDiv(n.Args[0], n.Args[1])), itself, false)
			}
		case "max", "min":
			for i, a := range n.Args {
				for _, b := range n.Args[i+1:] {
					add(ast.NewSub(a, b), ndSign, true)
				}
			}
		}
	}
}

// breaks appends the places where the state changes.
func (s *ndSwitch) breaks(low, high float64, out []odesolve.Break) []odesolve.Break {
	place := func(i int) float64 {
		if i == ndBreakSamples {
			return high
		}
		return low + (high-low)*(float64(i)/ndBreakSamples)
	}
	values, states := make([]float64, ndBreakSamples+1), make([]float64, ndBreakSamples+1)
	for i := range values {
		values[i], states[i] = s.at(place(i))
	}
	for i := 0; i < ndBreakSamples; i++ {
		a, b := place(i), place(i+1)
		if states[i] != states[i+1] {
			out = s.between(a, b, states[i], states[i+1], out)
			continue
		}
		// The two states are the same. Where the quantity comes closest to 0 it may reach the other side.
		if !s.sign || math.Abs(states[i]) != 1 {
			continue
		}
		before, after := math.Inf(1), math.Inf(1)
		if i > 0 && states[i-1] == states[i] {
			before = math.Abs(values[i-1])
		}
		if i+2 <= ndBreakSamples && states[i+2] == states[i] {
			after = math.Abs(values[i+2])
		}
		here, next := math.Abs(values[i]), math.Abs(values[i+1])
		if here > before || next > after {
			continue
		}
		if t, ok := s.crossing(a, b, states[i]); ok {
			_, middle := s.at(t)
			out = s.between(a, t, states[i], middle, out)
			out = s.between(t, b, middle, states[i+1], out)
		}
		if len(out) > ndMostBreaks {
			break
		}
	}
	return out
}

// crossing looks for a place between a and b where the state is not the one at both, by a golden section search
// for the least size of the value.
func (s *ndSwitch) crossing(a, b, state float64) (float64, bool) {
	const golden = 0.6180339887498949
	x, y := b-golden*(b-a), a+golden*(b-a)
	vx, sx := s.at(x)
	vy, sy := s.at(y)
	for range 60 {
		if sx != state {
			return x, true
		}
		if sy != state {
			return y, true
		}
		if math.Abs(vx) < math.Abs(vy) {
			b, y, vy, sy = y, x, vx, sx
			x = b - golden*(b-a)
			vx, sx = s.at(x)
		} else {
			a, x, vx, sx = x, y, vy, sy
			y = a + golden*(b-a)
			vy, sy = s.at(y)
		}
	}
	return 0, false
}

// between appends the changes between a and b, where the state is not the same.
func (s *ndSwitch) between(a, b, stateA, stateB float64, out []odesolve.Break) []odesolve.Break {
	for stateA != stateB && len(out) <= ndMostBreaks {
		lo, hi, next := a, b, stateB
		for {
			middle := lo + (hi-lo)/2
			if middle <= lo || middle >= hi {
				break
			}
			if _, state := s.at(middle); state == stateA {
				lo = middle
			} else {
				hi, next = middle, state
			}
		}
		out = append(out, odesolve.Break{Before: lo, After: hi})
		a, stateA = hi, next
	}
	return out
}
