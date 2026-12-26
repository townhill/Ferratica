package interval_test

import (
	"fmt"
	"math"
	"math/rand"
	"strings"
	"testing"

	. "ferratica/internal/interval"
)

var cornered = []string{
	"abs(x-y)+x^2",
	"abs(abs(x)-y)*(1+y^2)",
	"max(x, y^2, x*y+1/3)",
	"min(x, y^2, x*y+1/3)-abs(x)",
	"max(abs(x), min(y, 2*x))",
	"sqrt((x-y)^2)*x",
	"sqrt(x^2+3*(y-1/2)^2)",
	"sqrt((x-1)^2/4+y^2*2+(x+y)^2)+abs(y)",
	"exp(abs(x))/(1+abs(y))",
	// Borders between cases, where the function has a corner or a jump.
	"piecewise(-x, x < 0, 3*x)*(1+y^2)",
	"piecewise(x+y, x > 0 and y > 0, x-2*y, x > 0, y-2*x, y > 0, -2*x-2*y)",
	"piecewise(x^2, x <= y or 1 < y, 2+x*y)",
	"piecewise(1, x-y != 0, 0)*x+piecewise(y, y < x, x)",
	"piecewise(exp(x), x*y > 1/4, piecewise(y, x < y, x^2))-abs(x-y)",
	"piecewise(1-x, x < y^2, abs(y), x <= 1, 2)",
}

// A corner that is rounded off has the derivatives of its values, and is no farther from the function than the radius allows.
func TestCornersRoundedOff(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	for _, text := range cornered {
		p := compile(t, []string{"x", "y"}, text)
		usual, e, c := p.NewEvaluator(), p.NewEvaluator(), p.NewCorners()
		if c == nil {
			t.Fatalf("%s: no corners", text)
		}
		e.SetCorners(c)
		at := func(x, y float64) Value {
			v := e.Evaluate([]Interval{Point(x), Point(y)}, 2)[0]
			if !v.Total {
				t.Fatalf("%s has no value at (%v, %v)", text, x, y)
			}
			return v
		}
		for range 40 {
			x, y := 4*r.Float64()-2, 4*r.Float64()-2
			if r.Intn(3) == 0 {
				x = y // on a corner of some
			}
			plain := usual.Evaluate([]Interval{Point(x), Point(y)}, 0)[0].Range.Mid()
			c.Release()
			if got := at(x, y).Range; math.Abs(got.Mid()-plain) > 1e-12*(1+math.Abs(plain)) {
				t.Errorf("%s at (%v, %v): %v, want %v", text, x, y, got, plain)
			}
			for i := range c.Radius {
				c.Radius[i] = 0.1
			}
			v := at(x, y)
			if math.Abs(v.Range.Mid()-plain) > 3 {
				t.Errorf("%s at (%v, %v) with a radius: %v, far from %v", text, x, y, v.Range, plain)
			}
			gradient := [2]float64{v.Gradient[0].Mid(), v.Gradient[1].Mid()}
			second := [2][2]float64{}
			for k := range 2 {
				for l := range 2 {
					second[k][l] = v.SecondDerivative(k, l).Mid()
				}
			}
			const h = 1e-5
			for k, d := range [][2]float64{{h, 0}, {0, h}} {
				up := at(x+d[0], y+d[1])
				value, slopes := up.Range.Mid(), [2]float64{up.Gradient[0].Mid(), up.Gradient[1].Mid()}
				down := at(x-d[0], y-d[1])
				if got := (value - down.Range.Mid()) / (2 * h); math.Abs(got-gradient[k]) > 1e-5*(1+math.Abs(got)) {
					t.Errorf("%s at (%v, %v): derivative %d is %v, the values give %v", text, x, y, k, gradient[k], got)
				}
				for l := range 2 {
					if got := (slopes[l] - down.Gradient[l].Mid()) / (2 * h); math.Abs(got-second[k][l]) > 1e-4*(1+math.Abs(got)) {
						t.Errorf("%s at (%v, %v): second derivative %d %d is %v, the slopes give %v", text, x, y, k, l, second[k][l], got)
					}
				}
			}
		}
	}
}

func TestCornersHeld(t *testing.T) {
	p := compile(t, []string{"x", "y"}, "3*abs(x-y)+x", "sqrt(x^2+4*y^2)", "max(x, y, 2*x)")
	e, c := p.NewEvaluator(), p.NewCorners()
	e.SetCorners(c)
	if len(c.Group) != 5 || c.Group[0] != 0 || c.Group[1] != 1 || c.Group[2] != 1 || c.Group[3] != 3 || c.Group[4] != 4 {
		t.Fatalf("groups %v", c.Group)
	}
	for i, slope := range []float64{0.5, 0.25, -0.5, 1, -1} {
		c.Held[i], c.Slope[i] = true, slope
	}
	v := e.Evaluate([]Interval{Point(0), Point(0)}, 2)
	for i, want := range [][2]float64{{2.5, -1.5}, {0.25, -1}, {2, 0}} {
		if g := v[i].Gradient; math.Abs(g[0].Mid()-want[0]) > 1e-15 || math.Abs(g[1].Mid()-want[1]) > 1e-15 || g[0].Width() > 1e-14 {
			t.Errorf("gradient %d is %v, want %v", i, g, want)
		}
	}
	for i, z := range c.Z {
		if !z.Has(0) {
			t.Errorf("z of corner %d is %v", i, z)
		}
	}
	for _, text := range []string{"x^2+y", "sqrt(x^2+1)", "sqrt(x*y)", "abs(3)*x"} {
		if c := compile(t, []string{"x", "y"}, text).NewCorners(); c != nil {
			t.Errorf("%s has corners: %+v", text, c)
		}
	}
}

// At a border, the sign of z chooses the case, and a slope puts the two sides together.
func TestBordersHeld(t *testing.T) {
	p := compile(t, []string{"x", "y"}, "piecewise(-x, x < y, 3*x+1)", "piecewise(5, y < x, 7, y <= x, 9)", "y")
	e, c := p.NewEvaluator(), p.NewCorners()
	e.SetCorners(c)
	if len(c.Border) != 1 || !c.Border[0] {
		t.Fatalf("%+v, want one border for the three comparisons of x and y", c)
	}
	at := func(x, y float64) []Value { return e.Evaluate([]Interval{Point(x), Point(y)}, 2) }
	for side, want := range map[int][2]float64{0: {7, 7}, 1: {7, 5}, -1: {-2, 9}, OnBorder: {7, 7}} {
		c.Side[0] = side
		if v := at(2, 2); v[0].Range != Point(want[0]) || v[1].Range != Point(want[1]) || v[2].Range != Point(2) {
			t.Errorf("side %d: %v and %v, want %v", side, v[0].Range, v[1].Range, want)
		}
	}
	c.Release()
	if c.Side[0] != 0 {
		t.Error("Release keeps a side")
	}
	c.Held[0], c.Slope[0] = true, 0.5
	if v := at(2, 2); math.Abs(v[0].Range.Mid()-(0.75*7-0.25*2)) > 1e-14 || math.Abs(v[0].Gradient[0].Mid()-2) > 1e-14 || !v[0].Gradient[1].Has(0) {
		t.Errorf("held: %+v", v[0])
	}
	if g := c.Gradient[0]; g[0] != Point(1) || g[1] != Point(-1) || !c.Z[0].Has(0) {
		t.Errorf("z = %v with the gradient %v, want x-y", c.Z[0], g)
	}
}

// Where rounding errors leave the conditions of a piecewise open, only cases that a side of the border leads to count: the second one
// never holds, since its condition is that of the first.
func TestOpenBorderKeepsCases(t *testing.T) {
	p := compile(t, []string{"x"}, "piecewise(1, x+1/3 < 1, 2)", "piecewise(1, x+1/3 < 1, 1000, x+1/3 < 1, 2)")
	e := p.NewEvaluator()
	e.SetCorners(p.NewCorners())
	for _, v := range e.Evaluate([]Interval{Point(2.0 / 3)}, 0) {
		if v.Range.Lo != 1 || v.Range.Hi != 2 || !v.Total {
			t.Errorf("%+v, want [1, 2]", v)
		}
	}
	for x, want := range map[float64]float64{0.6: 1, 0.7: 2} {
		for _, v := range e.Evaluate([]Interval{Point(x)}, 0) {
			if v.Range != Point(want) {
				t.Errorf("at %v: %v, want %v", x, v.Range, want)
			}
		}
	}
}

// A function with very many cases has no corners, and its other corners stay.
func TestTooManyCases(t *testing.T) {
	text := "0"
	for k := range 70 {
		text = fmt.Sprintf("%d, x < %d, %s", k, 70-k, text)
	}
	many := "piecewise(" + strings.TrimSuffix(text, ", 0") + ", 0)"
	if c := compile(t, []string{"x", "y"}, many).NewCorners(); c != nil {
		t.Errorf("%d corners", len(c.Group))
	}
	p := compile(t, []string{"x", "y"}, many+"+abs(y)+piecewise(1, x < y, y)")
	e, c := p.NewEvaluator(), p.NewCorners()
	if c == nil || len(c.Group) != 2 {
		t.Fatalf("%+v, want the corners of abs(y) and x < y", c)
	}
	usual := p.NewEvaluator()
	e.SetCorners(c)
	for x := -1.5; x < 72; x += 0.5 {
		box := []Interval{Point(x), Point(3)}
		if got, want := e.Evaluate(box, 0)[0].Range, usual.Evaluate(box, 0)[0].Range; got != want {
			t.Errorf("at %v: %v, want %v", x, got, want)
		}
	}
}

// A cusp in x says nothing about the slope by y, in a term that does not hold y.
func TestCuspLeavesOtherVariables(t *testing.T) {
	v := compile(t, []string{"x", "y"}, "sqrt(abs(x))+(y-1)^2").NewEvaluator().Evaluate([]Interval{Point(0), Point(3)}, 2)[0]
	if v.Gradient[0].Finite() || !v.Gradient[1].Has(4) || v.Gradient[1].Width() > 1e-14 || !v.SecondDerivative(1, 1).Finite() || v.SecondDerivative(0, 1) != (Interval{}) {
		t.Errorf("%+v, second derivatives %v and %v", v, v.SecondDerivative(0, 1), v.SecondDerivative(1, 1))
	}
}
