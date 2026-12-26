package globalopt

import (
	"math"
	"testing"
)

// The value that the cases have on sides without points, as of x > 0 and -x > 0, is no limit of values of the function.
func TestSolveNearEmptySides(t *testing.T) {
	for _, c := range []struct {
		vars, f, ineq string
		start         []float64
		value         float64
		attained      bool
		declines      bool // the search can also say that it finds no minimum
	}{
		{"x", "piecewise(0, x > 0 and -x > 0, x^2+1)", "", []float64{0.2}, 1, true, false},
		{"x", "piecewise(0, x > 0 and -x > 0, x^2+1)", "", []float64{-0.3}, 1, true, false},
		{"x", "piecewise(0, x > 0 and -x > 0, (x+1)^2+1)", "", []float64{0.2}, 1, true, false},
		{"x", "piecewise(0, x^2 < 0, x^2+1)", "", []float64{0.2}, 1, true, false},
		{"x y", "piecewise(0, x > 0 and -x > 0, x^2+1)+y^2", "", []float64{0.2, 1}, 1, true, false},
		{"x y", "piecewise(0, x > 0 and y > 0 and x+y < 0, x^2+y^2+1)", "", []float64{0.2, 0.3}, 1, true, false},
		// Empty only because of a condition: 3*x-y <= 13 leaves no point with x >= 3 and x-2*y > 11.
		{"x y", "piecewise(0, x-2*y > 11, 800)+piecewise(0, x >= 3, 800)+(x-3)^2+(y+4)^2", "3*x-y-13", []float64{4.9, -4.4}, 800, true, true},
		// The point on the borders belongs to the first case.
		{"x", "piecewise(0, x >= 0 and -x >= 0, x^2+1)", "", []float64{0.2}, 0, true, false},
		{"x", "piecewise(0, x >= 1, (x-2)^2+5)", "x-1", []float64{0.2}, 0, true, false},
		// These have points.
		{"x y", "piecewise(x^2+y^2, x > 1 and x+y > 1, 5)", "", []float64{3, 1}, 1, false, false},
		// 0 < y < x^2 has points near 0, but no straight way leads to them.
		{"x y", "piecewise(0, y > 0 and y < x^2, 1+x^2+y^2)", "", []float64{0.2, 0.3}, 0, false, true},
	} {
		p := posed(t, c.vars, c.f, c.ineq, "")
		p.Start = c.start
		r := Solve(p)
		if c.declines && r.Outcome == Failed {
			continue
		}
		if r.Outcome != Found || math.Abs(r.Value-c.value) > 1e-9 || c.attained != (len(r.Points) > 0) {
			t.Errorf("%s with %q from %v: %+v, want %v, attained: %v", c.f, c.ineq, c.start, r, c.value, c.attained)
		}
	}
}

// A border that passes the minimum at a small distance changes nothing, also where the minimum lies on other corners.
func TestSolveNearCloseBorder(t *testing.T) {
	for _, c := range []struct {
		vars, f, ineq string
		start         []float64
		value         float64
	}{
		{"x", "abs(x)+piecewise(0, x > -1/1000, 5)", "", []float64{1}, 0},
		{"x", "x^2+piecewise(0, x > -1/1000, 5)", "", []float64{1}, 0},
		{"x y", "abs(x)+abs(y)+piecewise(0, x > -1/200, 1000)", "", []float64{1, 2}, 0},
		{"x y", "max(x, -2*x)+(y-1)^2+piecewise(0, x+y > 999/1000, 1000)", "", []float64{1, 2}, 0},
		{"x y", "abs(x)+piecewise(-y, y < 0, 2*y)+piecewise(0, x+y >= -1/500 and x-y >= -1/500, 7)", "", []float64{2, 1}, 0},
		// f has the slope -9/2 at the minimum, so that it is larger on the border.
		{"x y", "piecewise(1000, y-x^2/2 <= 9999/10000, 0)-9*(y-x^2/2-1)/2+(x-10)^2", "y-x^2/2-1", []float64{-2.899, 5.261}, 0},
	} {
		p := posed(t, c.vars, c.f, c.ineq, "")
		p.Start = c.start
		if r := Solve(p); r.Outcome != Found || math.Abs(r.Value-c.value) > 1e-9 || len(r.Points) == 0 {
			t.Errorf("%s from %v: %+v, want %v", c.f, c.start, r, c.value)
		}
	}
}

// A search that starts at a minimum stays there, however narrow the hill around it is. From a maximum or a saddle it goes on.
func TestSolveNearHill(t *testing.T) {
	for _, c := range []struct {
		vars, f string
		start   []float64
		value   float64
	}{
		{"x", "x^2-10^10*x^4+10^12*x^6", []float64{0}, 0},
		{"x", "1+x^2-10^10*x^4+10^12*x^6", []float64{0}, 1},
		{"x", "1+x^2-10^16*x^4+10^30*x^6", []float64{0}, 1},
		{"x y", "x^2+y^2-10^10*(x^4+y^4)+10^12*(x^6+y^6)", []float64{0, 0}, 0},
		{"x", "x^4-x^2", []float64{0}, -0.25},
		{"x y", "x^2-y^2+y^4", []float64{0, 0}, -0.25},
		{"x y", "x^4+y^4-3*x*y", []float64{0, 0}, -1.125},
	} {
		p := posed(t, c.vars, c.f, "", "")
		p.Start = c.start
		if r := Solve(p); r.Outcome != Found || math.Abs(r.Value-c.value) > 1e-9 {
			t.Errorf("%s from %v: %+v, want %v", c.f, c.start, r, c.value)
		}
	}
}
