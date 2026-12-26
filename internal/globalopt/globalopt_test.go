package globalopt

import (
	"fmt"
	"math"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/internal/interval"
	"ferratica/parser"
)

// posed is a problem from texts: g <= 0 for each of the inequalities, h = 0 for each of the equations, and the box.
func posed(t *testing.T, vars, f, inequalities, equations string, box ...interval.Interval) Problem {
	t.Helper()
	names := strings.Fields(vars)
	texts := []string{f}
	split := func(list string) int {
		if list == "" {
			return 0
		}
		parts := strings.Split(list, ";")
		texts = append(texts, parts...)
		return len(parts)
	}
	n := len(names)
	p := Problem{Variables: n, Outer: make([]interval.Interval, n), Inner: make([]interval.Interval, n), StrictLow: make([]bool, n), StrictHigh: make([]bool, n)}
	p.Inequalities, p.Equations = split(inequalities), split(equations)
	var exprs []ast.Expr
	for _, text := range texts {
		e, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", text, errs)
		}
		exprs = append(exprs, e)
	}
	var err error
	if p.Program, err = interval.Compile(exprs, names, nil); err != nil {
		t.Fatal(err)
	}
	for k := range names {
		p.Outer[k], p.Inner[k] = interval.Whole, interval.Whole
		if k < len(box) {
			p.AddEnd(k, interval.Point(box[k].Lo), 1, false)
			p.AddEnd(k, interval.Point(box[k].Hi), -1, false)
		}
	}
	p.Deadline = time.Now().Add(time.Minute)
	return p
}

func TestSolve(t *testing.T) {
	wide := interval.Interval{Lo: -5, Hi: 5}
	for _, c := range []struct {
		name, vars, f, inequalities, equations string
		box                                    []interval.Interval
		value                                  float64
		points                                 [][]float64
	}{
		{"two humps", "x", "-exp(-2*(x-2)^2)-exp(-(x-4)^2)", "", "", []interval.Interval{{Lo: 0, Hi: 6}}, -1.0190337420646298, [][]float64{{2.019624476951338}}},
		{"at an end", "x", "x^3-x", "", "", []interval.Interval{{Lo: -3, Hi: 1}}, -24, [][]float64{{-3}}},
		{"two places", "x", "x^4-x^2", "", "", []interval.Interval{{Lo: -3, Hi: 2}}, -0.25, [][]float64{{-math.Sqrt2 / 2}, {math.Sqrt2 / 2}}},
		{"a corner of the function", "x", "abs(x-1)+x/3", "", "", []interval.Interval{wide}, 1.0 / 3, [][]float64{{1}}},
		{"many waves", "x", "sin(10*x)+x^2/10", "", "", []interval.Interval{wide}, -0.99753752385605, [][]float64{{-0.1567660932}}},
		{"a valley", "x y", "(1-x)^2+100*(y-x^2)^2", "", "", []interval.Interval{wide, wide}, 0, [][]float64{{1, 1}}},
		{"on a line", "x y", "x^2+y^2", "", "x+y-1", []interval.Interval{wide, wide}, 0.5, [][]float64{{0.5, 0.5}}},
		{"on a circle", "x y", "-x*y", "", "x^2+y^2-1", []interval.Interval{wide, wide}, -0.5, [][]float64{{-math.Sqrt2 / 2, -math.Sqrt2 / 2}, {math.Sqrt2 / 2, math.Sqrt2 / 2}}},
		{"in a disk", "x y", "x+2*y", "x^2+y^2-1", "", []interval.Interval{wide, wide}, -math.Sqrt(5), [][]float64{{-1 / math.Sqrt(5), -2 / math.Sqrt(5)}}},
		{"without a box", "x", "x^4-3*x+1", "", "", nil, 1 - 9.0/4*math.Cbrt(3.0/4), [][]float64{{math.Cbrt(3.0 / 4)}}},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := Solve(posed(t, c.vars, c.f, c.inequalities, c.equations, c.box...))
			if r.Outcome != Found || !r.Proved || r.TimeOut {
				t.Fatalf("%+v", r)
			}
			if math.Abs(r.Value-c.value) > 1e-9*(1+math.Abs(c.value)) || r.Bound > r.Value || r.Value-r.Bound > 1e-9*(1+math.Abs(r.Value)) {
				t.Errorf("value %v with the bound %v, want %v", r.Value, r.Bound, c.value)
			}
			if len(r.Points) != len(c.points) || !r.AllPoints {
				t.Fatalf("points %v, all %v, want %v", r.Points, r.AllPoints, c.points)
			}
			for _, want := range c.points {
				found := false
				for _, p := range r.Points {
					near := true
					for k := range want {
						near = near && math.Abs(p.X[k]-want[k]) < 1e-6
					}
					found = found || near
				}
				if !found {
					t.Errorf("points %v, want %v", r.Points, c.points)
				}
			}
		})
	}
}

func TestSolveInfeasible(t *testing.T) {
	unit := interval.Interval{Lo: -1, Hi: 1}
	for _, p := range []Problem{
		posed(t, "x y", "x", "4-x^2-y^2", "", unit, unit),
		posed(t, "x y", "x", "", "x^2+y^2+1", unit, unit),
		posed(t, "x y", "x", "x+y-1;3-x-y", "", interval.Interval{Lo: -9, Hi: 9}, interval.Interval{Lo: -9, Hi: 9}),
	} {
		if r := Solve(p); r.Outcome != Infeasible {
			t.Errorf("%+v, want infeasible", r)
		}
	}
}

// A strict end is approached, not attained.
func TestSolveStrictEnd(t *testing.T) {
	p := posed(t, "x", "x^2+x", "", "")
	p.AddEnd(0, interval.Point(1), 1, true)
	p.AddEnd(0, interval.Point(3), -1, false)
	if r := Solve(p); r.Outcome != Found || len(r.Points) != 0 || len(r.Approached) != 1 || r.Approached[0] != 1 || math.Abs(r.Value-2) > 1e-9 {
		t.Errorf("%+v", r)
	}
}

// Whether a value near the edge of a strict condition is attained depends on the function, not on the distance.
func TestSolveNearStrictEdges(t *testing.T) {
	const near = 1e-10
	for _, c := range []struct {
		vars, f, strict, equations string    // strict: inequalities g < 0
		low, high                  []float64 // strict ends of the box
		point                      []float64 // nil for a value that is approached
	}{
		{"x", "(x-1/10000000000)^2", "", "", []float64{0}, []float64{5}, []float64{near}},
		{"x", "(x-1/1000000000000000)^2", "", "", []float64{0}, []float64{5}, []float64{1e-15}},
		{"x y", "(x-1/10000000000)^2+y^2", "", "", []float64{0, -5}, []float64{5, 5}, []float64{near, 0}},
		{"x y", "1+(x-1/10000000000)^2+y^2", "", "", []float64{0, -5}, []float64{5, 5}, []float64{near, 0}}, // float64 values do not tell
		{"x y", "abs(x-1/10000000000)+y^2", "", "", []float64{0, -5}, []float64{5, 5}, []float64{near, 0}},
		{"x y", "(x-1+1/10000000000)^2+y^2", "", "", []float64{-5, -5}, []float64{1, 5}, []float64{1 - near, 0}},
		{"x y", "(x-1/10000000000)^2+(y-1/10000000000)^2", "", "", []float64{0, 0}, []float64{5, 5}, []float64{near, near}},
		{"x y", "(x-1/10000000000)^2+y^2", "-x*exp(y)", "", []float64{-1, -1}, []float64{1, 1}, []float64{near, 0}},
		{"x y", "(x+y-1-1/10000000000)^2+(x-y)^2", "1-x-y", "", []float64{-5, -5}, []float64{5, 5}, []float64{(1 + near) / 2, (1 + near) / 2}},
		{"x y", "(x-1/10000000000)^2+(y-1)^2", "", "y-exp(x)", []float64{0, -5}, []float64{5, 5}, []float64{near / 2, 1 + near/2}},
		{"x y z", "abs(x+1/2)/3+5*(y-500000003/1000000000)^2+(z+1/5000000000000)^2+7/3", "", "", []float64{-4, 0.5, -4}, []float64{0, 4.5, 0}, []float64{-0.5, 0.500000003, -2e-13}},
		// The least value belongs to the edge.
		{"x", "x", "", "", []float64{0}, []float64{5}, nil},
		{"x", "x^2", "", "", []float64{0}, []float64{5}, nil},
		{"x y", "x^2+y^2", "", "", []float64{0, -5}, []float64{5, 5}, nil},
		{"x y", "1+(x-1)^4+y^2", "", "", []float64{1, -5}, []float64{5, 5}, nil},
		{"x y", "x^2+y^2", "-x*exp(y)", "", []float64{-1, -1}, []float64{1, 1}, nil},
		{"x", "1+(x+1)^4/3", "", "", []float64{-1}, []float64{3}, nil}, // the search ends some way before the edge
		{"x y", "1+(1-x)^6+y^2", "", "", []float64{-5, -5}, []float64{1, 5}, nil},
		{"x y", "2+(x+y-1)^4+(x-y)^2", "1-x-y", "", []float64{-5, -5}, []float64{5, 5}, nil},
		{"x y", "(x+y-1)^2+(x-y)^2", "1-x-y", "", []float64{-5, -5}, []float64{5, 5}, nil},
		{"x y", "x+(y-1/10000000000)^2", "", "", []float64{0, 0}, []float64{5, 5}, nil},
		{"x y", "x*y", "", "", []float64{0, 0}, []float64{1, 1}, nil},
	} {
		p := posed(t, c.vars, c.f, c.strict, c.equations)
		p.StrictInequality = make([]bool, p.Inequalities)
		for i := range p.StrictInequality {
			p.StrictInequality[i] = true
		}
		for k := range c.low {
			p.AddEnd(k, interval.Point(c.low[k]), 1, true)
			p.AddEnd(k, interval.Point(c.high[k]), -1, true)
		}
		r := Solve(p)
		if r.Outcome != Found || !r.Proved {
			t.Errorf("%s with %q: %+v", c.f, c.strict, r)
			continue
		}
		if c.point == nil {
			if len(r.Points) != 0 || r.Approached == nil {
				t.Errorf("%s with %q: %+v, want a value that is approached", c.f, c.strict, r)
			}
			continue
		}
		if len(r.Points) != 1 || r.Approached != nil || r.Points[0].OnEdge {
			t.Errorf("%s with %q: %+v, want one point inside", c.f, c.strict, r)
			continue
		}
		for k, want := range c.point {
			within := 1e-4 * near
			if len(c.point) == 3 {
				within = 1e-8 // the values near by are the same float64
			}
			if math.Abs(r.Points[0].X[k]-want) > within {
				t.Errorf("%s with %q: at %v, want %v", c.f, c.strict, r.Points[0].X, c.point)
			}
		}
	}
}

// Where the function is constant away from a strict edge, points inside the set have the value.
func TestSolveLevelAtStrictEdges(t *testing.T) {
	for _, c := range []struct{ f, strict string }{
		{"y^2", ""}, {"abs(y)", ""}, {"x-x+y^2", ""}, {"y^2", "x^2+y^2-1"}, {"(x-y)^2", "1-x-y"}, {"x^0+y^2", ""},
	} {
		p := posed(t, "x y", c.f, c.strict, "")
		p.StrictInequality = make([]bool, p.Inequalities)
		for i := range p.StrictInequality {
			p.StrictInequality[i] = true
		}
		p.AddEnd(0, interval.Point(0), 1, true)
		p.AddEnd(0, interval.Point(3), -1, true)
		p.AddEnd(1, interval.Point(-3), 1, false)
		p.AddEnd(1, interval.Point(3), -1, false)
		r := Solve(p)
		if r.Outcome != Found || !r.Proved || len(r.Points) == 0 || r.AllPoints {
			t.Errorf("%s with %q: %+v, want some points of many", c.f, c.strict, r)
			continue
		}
		e := p.Program.NewEvaluator()
		for _, q := range r.Points {
			v := e.Evaluate(points(q.X), 0)
			if v[0].Range.Hi-r.Bound > 1e-9 || p.Inequalities > 0 && v[1].Range.Hi >= 0 || q.X[0] <= 0 || q.X[0] >= 3 {
				t.Errorf("%s with %q: %v is not in the set or has another value than %v", c.f, c.strict, q.X, r.Value)
			}
		}
	}
}

func TestSolveNear(t *testing.T) {
	p := posed(t, "x", "-exp(-2*(x-2)^2)-exp(-(x-4)^2)", "", "", interval.Interval{Lo: 0, Hi: 6})
	for start, want := range map[float64]float64{4: 3.998644440520845, 5: 3.998644440520845, 3.2: 3.998644440520845, 1: 2.019624476951338} {
		p.Start = []float64{start}
		if r := Solve(p); r.Outcome != Found || r.Proved || len(r.Points) != 1 || math.Abs(r.Points[0].X[0]-want) > 1e-7 {
			t.Errorf("from %v: %+v, want %v", start, r, want)
		}
	}
}

// Without the time to finish, there is no proof.
func TestSolveDeadline(t *testing.T) {
	five := interval.Interval{Lo: -500, Hi: 500}
	p := posed(t, "a b c d", "sin(7*a*b)*cos(7*a*b+1)+sin(5*c*d)*cos(5*c*d+2)+sin(a*d-b*c)*cos(a*d-b*c+3)+sin(a*c-b*d)*cos(a+b+c+d)", "", "", five, five, five, five)
	p.Deadline = time.Now().Add(100 * time.Millisecond)
	begin := time.Now()
	r := Solve(p)
	if r.Outcome != Found || r.Proved || !r.TimeOut || r.Bound > r.Value {
		t.Errorf("%+v", r)
	}
	if took := time.Since(begin); took > 10*time.Second {
		t.Errorf("the search went on for %v", took)
	}
}

// At random points of the box no value is below a proved bound, and the value found is one of the function.
func TestSolveRandomPolynomials(t *testing.T) {
	r := rand.New(rand.NewSource(5))
	for i := range 60 {
		var terms []string
		for a := range 5 {
			for b := range 5 - a {
				if r.Intn(3) > 0 {
					terms = append(terms, fmt.Sprintf("(%d)*x^%d*y^%d", r.Intn(21)-10, a, b))
				}
			}
		}
		if len(terms) == 0 {
			continue
		}
		f := strings.Join(terms, "+")
		box := []interval.Interval{{Lo: -float64(1 + r.Intn(3)), Hi: float64(1 + r.Intn(3))}, {Lo: -1, Hi: float64(1 + r.Intn(2))}}
		p := posed(t, "x y", f, "", "", box...)
		p.ValueOnly = i%2 == 0
		got := Solve(p)
		if got.Outcome != Found || !got.Proved {
			t.Fatalf("%s on %v: %+v", f, box, got)
		}
		e := p.Program.NewEvaluator()
		value := func(x, y float64) float64 {
			return e.Evaluate([]interval.Interval{interval.Point(x), interval.Point(y)}, 0)[0].Range.Mid()
		}
		slack := 1e-9 * (1 + math.Abs(got.Value))
		if at := got.Points[0].X; math.Abs(value(at[0], at[1])-got.Value) > slack {
			t.Errorf("%s: %v at %v is not a value", f, got.Value, at)
		}
		for range 1000 {
			x, y := box[0].Lo+r.Float64()*box[0].Width(), box[1].Lo+r.Float64()*box[1].Width()
			if v := value(x, y); v < got.Bound-slack {
				t.Fatalf("%s on %v: %v at %v, %v is below the bound %v", f, box, v, x, y, got.Bound)
			}
		}
	}
}
