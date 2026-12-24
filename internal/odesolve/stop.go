package odesolve

import "math"

// Kind says why a solution ends before the end of the interval.
type Kind int

const (
	// Unknown: no step was short enough, for no reason that was found. A jump of f that depends on y and
	// drives the solution back to it does this.
	Unknown Kind = iota
	// Unbounded: the component grows without bound as t approaches the end.
	Unbounded
	// NotReal: f has no real value beyond the end, along the solution.
	NotReal
	// Steep: the solution stays bounded, and the derivative of the component does not.
	Steep
	// TooLarge: the component is beyond the largest float64 numbers.
	TooLarge
	// TooManySteps: the bound on the number of steps was reached.
	TooManySteps
)

// Stop is the reason why a solution ends.
type Stop struct {
	Kind Kind
	// Component is that of Unbounded, Steep and TooLarge.
	Component int
}

// look finds the reason from the solution at three distances from its end, each a small fraction of the one
// before. A component that grows without bound, be it like a logarithm, changes at least as much between
// the last two as between the first two. One that is bounded, be it with an infinite derivative like a
// root, changes much less.
func (s *Stop) look(sys *System, p *Path) {
	if s == nil || s.Kind == TooManySteps || p.Steps() == 0 {
		return
	}
	n, length := p.n, p.End-p.Start
	at := func(distance float64) (y, f []float64) {
		y, f = make([]float64, n), make([]float64, n)
		t := p.End - distance*length
		p.Eval(t, y)
		sys.F(t, y, f)
		return y, f
	}
	near := math.Max(1e-12, 64*epsilon*math.Abs(p.End/length))
	if near > 1e-6 {
		return
	}
	middle := math.Sqrt(near * 1e-4)
	y1, _ := at(1e-4)
	y2, f2 := at(middle)
	y3, f3 := at(near)
	last := make([]float64, n)
	p.Eval(p.End, last)
	for i, v := range last {
		if math.Abs(v) > 1e290 {
			*s = Stop{Kind: TooLarge, Component: i}
			return
		}
	}
	for i := range y1 {
		before, after := math.Abs(y2[i]-y1[i]), math.Abs(y3[i]-y2[i])
		if after > before/2 && after > 1e-7*math.Abs(y1[i]) && math.Abs(f3[i]) > 10*math.Abs(f2[i]) {
			*s = Stop{Kind: Unbounded, Component: i}
			return
		}
	}
	if s.Kind == NotReal {
		return
	}
	for i := range f3 {
		if math.Abs(f3[i]) > 10*math.Abs(f2[i]) {
			*s = Stop{Kind: Steep, Component: i}
			return
		}
	}
}
