package globalopt

import (
	"fmt"
	"math"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

// A search from a starting point follows the corners that it meets.
func TestSolveNearCorners(t *testing.T) {
	for _, c := range []struct {
		vars, f, inequalities, equations string
		start                            []float64
		value                            float64
		point                            []float64
	}{
		{"x y", "x^2+abs(y)", "", "", []float64{2, 1}, 0, []float64{0, 0}},
		{"x y", "5*(x-1/2)^2+abs(y-5/2)/3+1", "", "", []float64{2.556, 0.016}, 1, []float64{0.5, 2.5}},
		{"x y", "abs(y-x^2)+(1-x)^2", "", "", []float64{-1, 2}, 0, []float64{1, 1}}, // along a curve
		{"x y", "x^2+abs(y-x)+3*abs(y)", "", "", []float64{3, 1}, 0, []float64{0, 0}},
		{"x y", "abs(abs(x)-1)+abs(y-x)", "", "", []float64{3, 1}, 0, []float64{1, 1}},
		{"x y", "abs(x)+abs(y)+abs(x+y)", "", "", []float64{3, 1}, 0, []float64{0, 0}}, // more corners than variables
		{"x y", "max(x,y,-x,-y)+abs(x-y)/3", "", "", []float64{3, 1}, 0, []float64{0, 0}},
		{"x y z", "max(abs(x),abs(y-1))+z^2", "", "", []float64{2, 3, 1}, 0, []float64{0, 1, 0}},
		{"x y", "abs(log(x))+(y-x)^2+abs(y-2)", "", "", []float64{3, 1}, math.Log(1+math.Sqrt2/2) + math.Pow(1-math.Sqrt2/2, 2), []float64{1 + math.Sqrt2/2, 2}},
		{"x y z w", "abs(x-y)+abs(y-z)+abs(z-w)+(x-1)^2+(w-3)^2", "", "", []float64{0, 0, 0, 0}, 1.5, nil},
		// The tip of a cone.
		{"x y z", "sqrt(x^2+y^2)+(z-1)^2", "", "", []float64{2, 1, 4}, 0, []float64{0, 0, 1}},
		{"x y z", "sqrt((x-1/3)^2+(y+2)^2)+(z-1)^2+x*z/10", "", "", []float64{2, 1, 4}, 1.0/30 - 1.0/3600, []float64{1.0 / 3, -2, 1 - 1.0/60}},
		// Corners in the conditions, and conditions with corners in f.
		{"x y", "x^2+abs(x-y)", "1-y", "", []float64{3, 2}, 0.75, []float64{0.5, 1}},
		{"x y", "x+2*y", "abs(x)+abs(y)-1", "", []float64{0.2, 0.1}, -2, []float64{0, -1}},
		{"x y", "x+2*y", "", "max(abs(x),abs(y))-1", []float64{0.2, 1}, -3, []float64{-1, -1}},
		{"x y", "x^2+y^2", "1-abs(x)-abs(y)", "", []float64{2, 1}, 0.5, []float64{0.5, 0.5}},
		// A corner that points upward is no minimum, also when the search starts there.
		{"x", "x^2-abs(x)", "", "", []float64{0}, -0.25, nil},
		{"x y", "x^2+y^2-abs(x)-abs(y)", "", "", []float64{0, 0}, -0.5, nil},
		{"x y", "x*y", "x^2+y^2-1", "", []float64{0, 0}, -0.5, nil},
		// The slope of a cusp is not known.
		{"x y", "abs(x)^(1/2)+(y-1)^2", "", "", []float64{2, 4}, 0, []float64{0, 1}},
		{"x y", "abs(x-y)^(1/2)+(y-1)^2", "", "", []float64{2, 4}, 0, []float64{1, 1}},
		{"x y", "abs(sin(x))+(y-x)^2/4", "", "", []float64{5, 1}, 0, []float64{math.Pi, math.Pi}},
		{"x y", "x^2+abs(y)", "", "", []float64{3e8, 1e9}, 0, []float64{0, 0}},
		// Corners between the cases of piecewise.
		{"x", "piecewise(-x, x < 0, 3*x)", "", "", []float64{2}, 0, []float64{0}},
		{"x y", "piecewise(-x, x < 0, 3*x)+(y-1)^2", "", "", []float64{2, 4}, 0, []float64{0, 1}},
		{"x y", "piecewise(-x, x < 0, 3*x)*(1+y^2)+(y-1)^2", "", "", []float64{2, 4}, 0, []float64{0, 1}},
		{"x y", "piecewise(y-x^2, x^2 < y, 3*(x^2-y))+(1-x)^2", "", "", []float64{-1, 2}, 0, []float64{1, 1}}, // along a curve
		{"x y", "piecewise(x+y, x > 0 and y > 0, x-2*y, x > 0, y-2*x, y > 0, -2*x-2*y)", "", "", []float64{2, 1}, 0, []float64{0, 0}},
		{"x y", "piecewise(1-x, x < 1, 0, x <= 2, x-2)+(y-x)^2+x/10", "", "", []float64{5, 1}, 0.1, []float64{1, 1}},
		{"x y", "-piecewise(x, x < y, y)+x^2+y^2/3", "", "", []float64{2, 4}, -0.1875, []float64{0.375, 0.375}},
		{"x y", "abs(piecewise(-x, x < 0, 3*x)-y)+(y-1)^2+(x-1)^2", "", "", []float64{2, 4}, 0.4, []float64{0.4, 1.2}},
		{"x y", "x^2+y^2", "piecewise(1-x, x < y, 1-y)", "", []float64{2, 4}, 2, []float64{1, 1}},
		// A jump: the side with the smaller values ends at the border, which belongs to it.
		{"x", "piecewise(x^2, x >= 1, 5)", "", "", []float64{3}, 1, []float64{1}},
		{"x y", "piecewise(x^2+y^2, x >= 1, 5)", "", "", []float64{3, 1}, 1, []float64{1, 0}},
		{"x y", "piecewise(x^2+y^2, x >= 1 and x+y >= 3, 50)", "", "", []float64{4, 3}, 4.5, []float64{1.5, 1.5}},
		{"x y", "piecewise(x^2+y^2, x >= 2 and x+y >= 3, 50)", "", "", []float64{4, 3}, 5, []float64{2, 1}},
		{"x y", "piecewise(x^2+(y-2)^2, x+y^2 >= 5, 50)", "", "", []float64{6, 3}, 0.053061543300932, []float64{0.050510257216822, 2.224744871391589}},
		{"x y", "piecewise(x^2+y^2, x >= 1, 5)+abs(y-x)", "", "", []float64{3, 1}, 1.75, []float64{1, 0.5}},
		// The search comes to a border that is far from its start, and leaves a condition that it met on the way.
		{"x y", "(x-7/2)/2+3*(y+x^2+4/3)^2+piecewise(-2*(y+x^2+4/3), y+x^2+4/3 < 0, 0)+2*(x-7/2)^2+8/5*(y+x^2+4/3)", "13/3-2*x-2*(y+x^2)", "", []float64{-1.776, 2.654}, 0, []float64{3.5, -163.0 / 12}},
		{"x y", "piecewise(800, -x-2*y < 8/3, 0)+4*(y+7/3)^2+6*(x-2)^2+(x-2)/5-(y+7/3)/10+2*abs(x+2*y+8/3)", "y+7/3", "", []float64{-0.8, -5.706}, 0, []float64{2, -7.0 / 3}},
		// Two borders of a jump that meet at a sharp angle leave little room inside.
		{"x y", "2*(x-8/3)^2+piecewise(0, 3*(y+x^2)-x+53/3 >= 0 and -x-2*(y+x^2)-22/3 >= 0, 800)+piecewise((3*x+y+x^2-3)/2+(3*x+y+x^2-3)^2/3, 3*x+y+x^2 < 3, 3/2*(3*x+y+x^2-3)+(3*x+y+x^2-3)^2/3)+(y+x^2+5)^2/2-4*(y+x^2+5)-6*(x-8/3)+piecewise(-4*(3*x-8), 3*x < 8, 8-3*x)",
			"3*x+3*(y+x^2)+7", "", []float64{-1.431, -5.129}, 0, []float64{8.0 / 3, -109.0 / 9}},
		// More corners and tight conditions than variables.
		{"x y", "(x-(11/2))^2+piecewise((-5/2)*((-1)*x+(-1)*(y+x^2)-(-1/2)), (-1)*x+(-1)*(y+x^2)-(-1/2)<0, (-1/2)*((-1)*x+(-1)*(y+x^2)-(-1/2)))+(-8/5)*(x-(11/2))+((y+x^2)-(-5))^2+piecewise((-3)*((2)*x+(y+x^2)-(6)), 0>=(2)*x+(y+x^2)-(6), ((2)*x+(y+x^2)-(6)))+(-12/5)*((y+x^2)-(-5))",
			"(3)*x+(2)*(y+x^2)-(13/2)", "", []float64{1.388, -5.371}, 0, []float64{5.5, -35.25}},
		{"x y z", "(3/2)*abs(x+(2)*(y+x^2)+(2)*z-(20/3))+piecewise(0, x+(2)*(y+x^2)+(-1)*z-(-4/3)>=0, 1000)+(-7/20)*((y+x^2)-(-7/3))+(-23/5)*(z-(8/3))+(-31/20)*(x-(6))+(5/4)*((y+x^2)-(-7/3))^2+(3/2)*(z-(8/3))^2+(3/4)*(x-(6))^2+piecewise((-5/2)*((-1)*x-(-6)), 0>(-1)*x-(-6), 0, (-1)*x-(-6)<=5/2, ((-1)*x-(-6)-(5/2))^2)+piecewise(800, (-1)*(y+x^2)-(7/3)<0, 0)",
			"(2)*x+(3)*(y+x^2)-(5)", "", []float64{0.502, -3.049, -3.852}, 0, []float64{6, -115.0 / 3, 8.0 / 3}},
		// A curved condition is no longer tight for a moment after a step.
		{"x y z", "(x-1)^2/2-14/5*(y-x^2/2-11/3)+11/5*(x-1)+4*(y-x^2/2-11/3)^2+3*(z-11/3)^2+abs(x+y-x^2/2-14/3)/2", "2*(y-x^2/2)-2*x-16/3", "", []float64{-5.694, -0.281, -5.605}, 0, []float64{1, 25.0 / 6, 11.0 / 3}},
		// A value that belongs to the inside as well is attained there.
		{"x y", "piecewise(1, x < 1/3, 2)+(y-1)^2", "", "", []float64{1.0 / 3, 2}, 1, nil},
		{"x y", "floor(x+1/3)+100*(x-2/3)^2+(y-1)^2", "", "", []float64{0.9, 2}, 0, []float64{2.0 / 3, 1}},
		{"x", "floor(x+1/3)", "", "", []float64{2.0 / 3}, 0, nil}, // the value at 2/3 stays open, and 1/2 is none
	} {
		p := posed(t, c.vars, c.f, c.inequalities, c.equations)
		p.Start = c.start
		r := Solve(p)
		if r.Outcome != Found || r.Proved || len(r.Points) != 1 || math.Abs(r.Value-c.value) > 1e-9 {
			t.Errorf("%s from %v: %+v, want %v at %v", c.f, c.start, r, c.value, c.point)
			continue
		}
		for k, want := range c.point {
			if math.Abs(r.Points[0].X[k]-want) > 1e-7 {
				t.Errorf("%s from %v: at %v, want %v", c.f, c.start, r.Points[0].X, c.point)
				break
			}
		}
	}
}

// The side of a jump with the smaller values can end before the border, which belongs to the other side. Then no point has the value.
func TestSolveNearApproached(t *testing.T) {
	for _, c := range []struct {
		vars, f, inequalities string
		start                 []float64
		value                 float64
		point                 []float64
	}{
		{"x", "piecewise(x^2, x > 1, 5)", "", []float64{3}, 1, []float64{1}},
		{"x y", "piecewise(x^2+y^2, x > 1, 5)", "", []float64{3, 1}, 1, []float64{1, 0}},
		{"x y", "piecewise(5, x <= 1, x^2+y^2)", "", []float64{3, 1}, 1, []float64{1, 0}},
		{"x y", "piecewise(x^2+y^2, x > 1 and y >= 2, 50)", "", []float64{3, 3}, 5, []float64{1, 2}},
		{"x y", "piecewise(x^2+y^2, x > 1, 5)", "1/2-y", []float64{3, 1}, 1.25, []float64{1, 0.5}},
		{"x y z", "(5)*(x-(-5/2))^2+piecewise(0, (3)*x+y+(3)*z-(3/2)>0, 1000)+(y-(3/2))^2+piecewise((-7/2)*((-2)*x+(-1)*z-(5/2)), 0>(-2)*x+(-1)*z-(5/2), 0, (-2)*x+(-1)*z-(5/2)<=5/4, ((-2)*x+(-1)*z-(5/2)-(5/4))^2)+(-59/40)*(z-(5/2))+(-47/20)*(x-(-5/2))+piecewise(1000, (-2)*x+(-1)*y+(-2)*z-(-3/2)<=0, 0)+abs((-1)*x+(-2)*y+(-2)*z-(-11/2))+(1/2)*(z-(5/2))^2+piecewise((0)*((2)*z-(5))+((2)*z-(5))^2/3, 0>(2)*z-(5), (1/2)*((2)*z-(5))+((2)*z-(5))^2/3)+(7/10)*(y-(3/2))",
			"", []float64{-0.821, -2.965, 2.667}, 0, []float64{-2.5, 1.5, 2.5}},
		// The search ends one rounding error inside.
		{"x y", "piecewise((-7/2)*((2)*x-(-16/3)), (2)*x-(-16/3)<0, (2)*((2)*x-(-16/3)), (2)*x-(-16/3)>0, 0)+(-25/4)*(y-(1))+(5/4)*(y-(1))^2+(3)*(x-(-8/3))^2+piecewise(0, (-1)*y-(-1)>0, 1000)+(-189/20)*(x-(-8/3))",
			"(3)*x+(3)*y-(-5)", []float64{2.136, -3.12}, 0, []float64{-8.0 / 3, 1}},
		{"x y", "(-133/20)*(x-(7/3))+(5/2)*abs((2)*x+(-1)*y-(20/3))+(2)*(x-(7/3))^2+piecewise((2)*((-1)*x+(-1)*y-(-1/3))+((-1)*x+(-1)*y-(-1/3))^2/3, 0<=(-1)*x+(-1)*y-(-1/3), (-2)*((-1)*x+(-1)*y-(-1/3))+((-1)*x+(-1)*y-(-1/3))^2/3)+piecewise(0, (-1)*x+(-1)*y-(-1/3)>0 and (-1)*y-(2)>0, 1000+x^2)+(4)*(y-(-2))^2+(1/10)*(y-(-2))",
			"(3)*x+y-(5)", []float64{-4.243, -5.554}, 0, []float64{7.0 / 3, -2}},
	} {
		p := posed(t, c.vars, c.f, c.inequalities, "")
		p.Start = c.start
		r := Solve(p)
		if r.Outcome != Found || r.Proved || len(r.Points) != 0 || len(r.Approached) != len(c.point) || math.Abs(r.Value-c.value) > 1e-9 {
			t.Errorf("%s from %v: %+v, want %v approached at %v", c.f, c.start, r, c.value, c.point)
			continue
		}
		for k, want := range c.point {
			if math.Abs(r.Approached[k]-want) > 1e-7 {
				t.Errorf("%s from %v: approached at %v, want %v", c.f, c.start, r.Approached, c.point)
				break
			}
		}
	}
}

// Where the search finds no extreme, it says so.
func TestSolveNearDeclines(t *testing.T) {
	for _, c := range []struct {
		vars, f, reason string
		start           []float64
	}{
		{"x y", "x+abs(y)", "without an end", []float64{2, 1}},
		{"x", "-abs(x)", "without an end", []float64{0}},
		{"x", "-x^2", "without an end", []float64{0}},
		{"x y", "x*y", "without an end", []float64{0, 0}},
	} {
		p := posed(t, c.vars, c.f, "", "")
		p.Start = c.start
		if r := Solve(p); r.Outcome != Failed || !strings.Contains(r.Reason, c.reason) {
			t.Errorf("%s from %v: %+v, want a reason with %q", c.f, c.start, r, c.reason)
		}
	}
}

// Random functions with corners whose only local minimum is known. In u, f is the sum of w*|a.(u-c)|, of maxima, and of a strictly
// convex part, and the linear part is chosen so that 0 is in the subdifferential at c. u is x, or x bent by a polynomial with a
// polynomial inverse, which keeps the minimum the only one.
func TestSolveNearRandomCorners(t *testing.T) {
	r := rand.New(rand.NewSource(17))
	for range 300 {
		n := 2 + r.Intn(3)
		names := []string{"x", "y", "z", "w"}[:n]
		units, center, place := slices.Clone(names), make([]float64, n), make([]float64, n)
		for k := range center {
			center[k] = float64(r.Intn(33)-16) / 4
		}
		copy(place, center)
		if r.Intn(3) == 0 {
			bend := float64(1-2*r.Intn(2)) / float64(1+r.Intn(3)*r.Intn(2))
			units[1] = fmt.Sprintf("(y+(%v)*x^2)", bend)
			place[1] -= bend * center[0] * center[0]
		}
		row := func() []float64 {
			a := make([]float64, n)
			for a[r.Intn(n)] = 1; r.Intn(4) > 0; {
				a[r.Intn(n)] = float64(r.Intn(7) - 3)
			}
			if !slices.ContainsFunc(a, func(v float64) bool { return v != 0 }) {
				a[0] = 1
			}
			return a
		}
		linear := func(a []float64) string { // 0 at the center
			var parts []string
			for k, v := range a {
				parts = append(parts, fmt.Sprintf("(%v)*(%s-(%v))", v, units[k], center[k]))
			}
			return strings.Join(parts, "+")
		}
		pull := make([]float64, n)
		add := func(a []float64, factor float64) {
			for k, v := range a {
				pull[k] += factor * v
			}
		}
		f, value, inequality := []string{"0"}, 0.0, ""
		for range 1 + r.Intn(n) {
			a, b, w, slope := row(), row(), float64(1+r.Intn(8))/2, float64(r.Intn(15)-7)/8
			switch r.Intn(4) {
			case 0:
				f = append(f, fmt.Sprintf("%v*sqrt((%s)^2)", w, linear(a)))
				add(a, w*slope)
			case 1:
				f = append(f, fmt.Sprintf("%v*max(%s, %s, -1)", w, linear(a), linear(b)))
				add(a, w*(1+slope)/2)
				add(b, w*(1-slope)/2)
			case 2:
				f = append(f, fmt.Sprintf("%v*sqrt((%s)^2+4*(%s)^2)", w, linear(a), linear(b)))
				add(a, w*slope*0.7)
				add(b, w*slope*1.4)
			default:
				f = append(f, fmt.Sprintf("%v*abs(%s)", w, linear(a)))
				add(a, w*slope)
			}
		}
		if r.Intn(2) == 0 { // a corner somewhere else
			a, away := row(), float64(1+r.Intn(20))/4
			f = append(f, fmt.Sprintf("abs(%s-(%v))", linear(a), away))
			add(a, -1)
			value += away
		}
		if r.Intn(3) == 0 {
			a := row()
			inequality = linear(a)
			add(a, float64(1+r.Intn(8))/4) // its multiplier
		}
		for k, u := range units {
			f = append(f, fmt.Sprintf("%v*(%s-(%v))^2+(%v)*(%s-(%v))", float64(1+r.Intn(8))/2, u, center[k], -pull[k], u, center[k]))
		}
		text := strings.Join(f, "+")
		p := posed(t, strings.Join(names, " "), text, inequality, "")
		for range n {
			p.Start = append(p.Start, 12*r.Float64()-6)
		}
		got := Solve(p)
		if got.Outcome != Found || len(got.Points) != 1 || math.Abs(got.Value-value) > 1e-9*(1+value) || got.Points[0].Residual > 1e-6 {
			t.Errorf("%s with %q from %v: %+v, want %v at %v", text, inequality, p.Start, got, value, place)
			continue
		}
		for k, x := range got.Points[0].X {
			if math.Abs(x-place[k]) > 1e-6*(1+math.Abs(place[k])) {
				t.Errorf("%s with %q from %v: at %v, want %v", text, inequality, p.Start, got.Points[0].X, place)
				break
			}
		}
	}
}

// At the border x+y = 0 a slope for x and another for y would make up for the rest of the function, but there is one slope for both.
func TestStuck(t *testing.T) {
	for _, c := range []struct {
		f    string
		x    []float64
		want bool
	}{
		{"piecewise(-x-y, x+y < 0, x+y)+x/2+y/2", []float64{0, 0}, false},
		{"piecewise(-x-y, x+y < 0, x+y)+x/2-y/2", []float64{0, 0}, true},
		{"piecewise(-x-y, x+y < 0, x+y)+x/2+y/2", []float64{1, 1e-3 - 1}, true}, // beside it
		{"piecewise(-x-y, x+y < 0, x+y)+x/2-y/2", []float64{4, 4}, false},       // not near it
		{"piecewise(x^2+y^2, x >= 1, 5)", []float64{1, 0}, false},
		{"piecewise(x^2+y^2, x >= 1, 5)", []float64{1, 0.5}, true},
		{"piecewise(x^2+y^2, x <= 1, 5)", []float64{1, 0}, true}, // the way inside goes down
		{"x+y", []float64{0, 0}, false},
	} {
		p := posed(t, "x y", c.f, "", "")
		s := &solver{Problem: p, thin: p.Program.NewEvaluator(), bend: p.Program.NewCorners()}
		if got := s.stuck(s.describe(c.x, nil)); got != c.want {
			t.Errorf("%s at %v: %v", c.f, c.x, got)
		}
	}
}

// A multiplier of a condition that is not tight does not hold a point there.
func TestLooseMultiplier(t *testing.T) {
	p := posed(t, "x y", "x+y^2", "1-x", "")
	s := &solver{Problem: p, thin: p.Program.NewEvaluator()}
	if m := s.describe([]float64{1, 0}, []float64{1}); m.residual != 0 {
		t.Errorf("tight: %+v", m)
	}
	if m := s.describe([]float64{1.001, 0}, []float64{1}); m.residual < 0.9 {
		t.Errorf("not tight: %+v", m)
	}
}

// Next to a step the value can be open, and a number between those of the two sides is none.
func TestOffStep(t *testing.T) {
	p := posed(t, "x", "floor(x+1/3)", "", "")
	s := &solver{Problem: p, thin: p.Program.NewEvaluator()}
	if v, ok := s.settled([]float64{2.0 / 3}); ok {
		t.Errorf("settled at %v", v)
	}
	x := s.offStep([]float64{2.0 / 3})
	if x == nil || math.Abs(x[0]-2.0/3) > 1e-14 {
		t.Fatalf("%v", x)
	}
	if v, ok := s.settled(x); !ok || v != 0 {
		t.Errorf("%v at %v", v, x)
	}
	if x := s.offStep([]float64{0.5}); x != nil {
		t.Errorf("goes from 0.5 to %v", x)
	}
}

// More borders meet at the minimum 0 of these functions than there are variables, or than the search holds at first. It can decline them,
// but a value beside the minimum, or the mean of the values on the two sides of a jump, is no answer.
func TestSolveNearManyBorders(t *testing.T) {
	for _, c := range []struct {
		f, ineq string
		start   []float64
	}{
		{"piecewise(0, (2)*x+(-1)*(y+(1/2)*x^2)+(3)*z-(3)>0 and (3)*x+(-2)*(y+(1/2)*x^2)-(-27/2)>0, 1000+x^2)+(1/2)*abs((3)*x+(-1)*(y+(1/2)*x^2)+(-2)*z-(-85/6))+piecewise((-7/2)*((-2)*x+(3)*z-(11)), (-2)*x+(3)*z-(11)<0, (5/2)*((-2)*x+(3)*z-(11)))+(15/2)*(z-(10/3))+(2)*(x-(-1/2))^2+piecewise(0, (-2)*x+(3)*(y+(1/2)*x^2)+(3)*z-(29)>=0 and (-1)*x+(2)*(y+(1/2)*x^2)-(25/2)>=0, 800)+(5/2)*(z-(10/3))^2+(-419/40)*(x-(-1/2))+(3/2)*((y+(1/2)*x^2)-(6))^2+(1/20)*((y+(1/2)*x^2)-(6))+piecewise(((-1)*x+(2)*z-(43/6))+((-2)*x+(-1)*(y+(1/2)*x^2)+(-1)*z-(-25/3)), (-1)*x+(2)*z-(43/6)>=0 and (-2)*x+(-1)*(y+(1/2)*x^2)+(-1)*z-(-25/3)>=0, ((-1)*x+(2)*z-(43/6))+(-3)*((-2)*x+(-1)*(y+(1/2)*x^2)+(-1)*z-(-25/3)), (-1)*x+(2)*z-(43/6)>=0, (-7/2)*((-1)*x+(2)*z-(43/6))+((-2)*x+(-1)*(y+(1/2)*x^2)+(-1)*z-(-25/3)), (-2)*x+(-1)*(y+(1/2)*x^2)+(-1)*z-(-25/3)>=0, (-7/2)*((-1)*x+(2)*z-(43/6))+(-3)*((-2)*x+(-1)*(y+(1/2)*x^2)+(-1)*z-(-25/3)))",
			"3*x+3/2", []float64{5.74, -3.206, 4.824}},
		{"piecewise(((2)*x+(-2)*y-(-5))+((2)*x+(-2)*y-(-5))^2/3, (2)*x+(-2)*y-(-5)<0, (2)*((2)*x+(-2)*y-(-5))+((2)*x+(-2)*y-(-5))^2/3)+piecewise(0, (2)*x+(-1)*z-(-2)>0 and (-2)*x+y+(-2)*z-(-14)>0, 800)+piecewise(0, (-1)*x+(-1)*z-(-19/2)>=0 and (2)*x+(-1)*z-(-2)>=0, 1000)+(4)*(z-(7))^2+piecewise((-7)*((-2)*x+(-2)*y+(2)*z-(-1)), 0>(-2)*x+(-2)*y+(2)*z-(-1), 0, 5/4>=(-2)*x+(-2)*y+(2)*z-(-1), ((-2)*x+(-2)*y+(2)*z-(-1)-(5/4))^2)+(3/2)*(x-(5/2))^2+(81/20)*(y-(5))+(-16/5)*(x-(5/2))+(-39/5)*(z-(7))+(4)*(y-(5))^2",
			"", []float64{5.443, 1.824, 0.682}},
	} {
		p := posed(t, "x y z", c.f, c.ineq, "")
		p.Start = c.start
		if r := Solve(p); r.Outcome == Found && math.Abs(r.Value) > 1e-9 {
			t.Errorf("%s from %v: %+v", c.f, c.start, r)
		}
	}
}

// Random functions with borders between cases, whose only local minimum is known, and lies where the borders meet. Each corner has a
// slope between those of its two sides at the minimum. A jump goes up by at least 700, and the minimum is on its lower side, against
// which the rest of the function presses. With jumps the search may find the minimum of the higher side when it starts there, or say that
// it finds none, but it gives no other value.
func TestSolveNearRandomBorders(t *testing.T) {
	r := rand.New(rand.NewSource(23))
	const problems = 400
	declined, high := 0, 0
	for i := range problems {
		n := 2 + r.Intn(2)
		names := []string{"x", "y", "z"}[:n]
		units, center, place := slices.Clone(names), make([]float64, n), make([]float64, n)
		for k := range center {
			center[k] = float64(r.Intn(33)-16) / 4
		}
		copy(place, center)
		if r.Intn(4) == 0 {
			bend := float64(1-2*r.Intn(2)) / float64(1+r.Intn(3)*r.Intn(2))
			units[1] = fmt.Sprintf("(y+(%v)*x^2)", bend)
			place[1] -= bend * center[0] * center[0]
		}
		row := func() ([]float64, string) { // a linear function that is 0 at the center
			a := make([]float64, n)
			for a[r.Intn(n)] = float64(1 + r.Intn(3)); r.Intn(2) > 0; {
				a[r.Intn(n)] = float64(1 + r.Intn(3))
			}
			parts := []string{}
			for k, v := range a {
				if v *= float64(1 - 2*r.Intn(2)); v != 0 {
					parts = append(parts, fmt.Sprintf("(%v)*(%s-(%v))", v, units[k], center[k]))
				}
				a[k] = v
			}
			return a, strings.Join(parts, "+")
		}
		pull := make([]float64, n)
		add := func(a []float64, factor float64) {
			for k, v := range a {
				pull[k] += factor * v
			}
		}
		f := []string{"0"}
		for range 1 + r.Intn(2) {
			a, z := row()
			below, above := -float64(r.Intn(8))/2, float64(1+r.Intn(8))/2
			switch r.Intn(3) {
			case 0:
				f = append(f, fmt.Sprintf("piecewise((%v)*(%s), %s < 0, %v*(%s))", below, z, z, above, z))
			case 1:
				f = append(f, fmt.Sprintf("piecewise(%v*(%s), 0 <= %s, (%v)*(%s)+(%s)^2)", above, z, z, below, z, z))
			default:
				f = append(f, fmt.Sprintf("piecewise((%v)*(%s), %s < 0, %v*(%s), %s > 0, 0)", below, z, z, above, z, z))
			}
			add(a, below+(above-below)*float64(1+r.Intn(7))/8)
		}
		jump := i%2 == 1
		if jump {
			a, z := row()
			f = append(f, []string{
				fmt.Sprintf("piecewise(0, %s >= 0, 1000)", z),
				fmt.Sprintf("piecewise(800+x^2, 0 > %s, 0)", z),
			}[r.Intn(2)])
			add(a, -float64(1+r.Intn(8))/4) // presses against it
		}
		for k, u := range units {
			f = append(f, fmt.Sprintf("%v*(%s-(%v))^2+(%v)*(%s-(%v))", float64(1+r.Intn(8))/2, u, center[k], -pull[k], u, center[k]))
		}
		text := strings.Join(f, "+")
		p := posed(t, strings.Join(names, " "), text, "", "")
		for range n {
			p.Start = append(p.Start, 12*r.Float64()-6)
		}
		got := Solve(p)
		switch {
		case jump && got.Outcome == Failed:
			declined++
			continue
		case jump && got.Outcome == Found && got.Value > 700 && p.Program.NewEvaluator().Evaluate(points(p.Start), 0)[0].Range.Lo > 700:
			high++
			continue
		case got.Outcome != Found || len(got.Points) != 1 || math.Abs(got.Value) > 1e-9:
			t.Errorf("%s from %v: %+v, want 0 at %v", text, p.Start, got, place)
			continue
		}
		for k, x := range got.Points[0].X {
			if math.Abs(x-place[k]) > 1e-5*(1+math.Abs(place[k])) {
				t.Errorf("%s from %v: at %v, want %v", text, p.Start, got.Points[0].X, place)
				break
			}
		}
	}
	if declined > problems/40 || high > problems/4 {
		t.Errorf("of %d problems with jumps, %d were declined and %d ended on the higher side", problems/2, declined, high)
	}
}
