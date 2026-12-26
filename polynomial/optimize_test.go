package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/internal/f64eval"
)

// optimizeRow is a problem with both of its answers, written as shownOptimum writes them.
type optimizeRow struct {
	f, vars, where string // the conditions are separated by ;
	max, min       string
}

func (r optimizeRow) problem(t *testing.T, maximize bool) OptimizeProblem {
	t.Helper()
	var statements []string
	if r.where != "" {
		statements = strings.Split(r.where, ";")
	}
	where, err := ReadOptimizeConditions(statements)
	if err != nil {
		t.Fatalf("%s: %v", r.where, err)
	}
	return OptimizeProblem{Expr: r.f, Variables: strings.Split(r.vars, ","), Where: where, Maximize: maximize}
}

// shownOptimum is "value at x, y | x, y" for a value that is attained, and "value -> x, y" for one that is approached. A
// point on the boundary has the mark ", edge", one of a periodic function ", period p". "| ..." says that there are more points.
func shownOptimum(o *Optimum, err error) string {
	if err != nil {
		return "declined: " + err.Error()
	}
	if !o.Feasible {
		return "infeasible"
	}
	out := o.Value
	if !o.Global {
		out += " (not proved)"
	}
	if !o.Attained {
		return out + " -> " + strings.Join(o.Approached, ", ")
	}
	var points []string
	for _, p := range o.Points {
		text := strings.Join(p.Coordinates, ", ")
		if p.OnBoundary {
			text += ", edge"
		}
		if p.Periodic != "" {
			text += ", period " + p.Periodic
		}
		points = append(points, text)
	}
	if !o.AllPoints {
		points = append(points, "...")
	}
	return out + " at " + strings.Join(points, " | ")
}

// checkOptimizeRows compares both answers of every row, and holds them against the values at random points.
func checkOptimizeRows(t *testing.T, rows []optimizeRow) {
	t.Helper()
	for _, r := range rows {
		for _, maximize := range []bool{true, false} {
			p, want := r.problem(t, maximize), r.min
			if maximize {
				want = r.max
			}
			got, err := p.Optimize()
			if shown := shownOptimum(got, err); shown != want && !(strings.HasPrefix(want, "declined: ") && strings.HasPrefix(shown, want)) {
				t.Errorf("%s for %q, maximize %v:\n got %s\nwant %s", r.f, r.where, maximize, shown, want)
				continue
			}
			if err != nil {
				if !errors.Is(err, ErrOptimizeDeclined) {
					t.Errorf("%s: %v is no reason of the method", r.f, err)
				}
				continue
			}
			if got.Feasible && !strings.HasSuffix(got.Value, "oo") { // nothing is beyond infinity
				value, ok := got.NumericValue()
				if !ok {
					t.Errorf("%s: the value %s is no number", r.f, got.Value)
					continue
				}
				newPointChecker(t, p).check(value, got)
			}
		}
	}
}

// pointChecker evaluates a problem with the float64 programs of the command compile, which the methods here do not use.
type pointChecker struct {
	t      *testing.T
	p      OptimizeProblem
	f      *f64eval.Program
	gaps   []*f64eval.Program // left - right of each condition
	random *rand.Rand
}

func newPointChecker(t *testing.T, p OptimizeProblem) *pointChecker {
	t.Helper()
	c := &pointChecker{t: t, p: p, random: rand.New(rand.NewSource(19))}
	compile := func(text string) *f64eval.Program {
		program, err := f64eval.CompileString(text, p.Variables)
		if err != nil {
			t.Fatalf("%s: %v", text, err)
		}
		return program
	}
	c.f = compile(p.Expr)
	for _, w := range p.Where {
		c.gaps = append(c.gaps, compile("("+w.Left+")-("+w.Right+")"))
	}
	return c
}

// allowed reports that the conditions hold at x up to the slack.
func (c *pointChecker) allowed(x []float64, slack float64) bool {
	for i, g := range c.gaps {
		gap := g.Eval(x)
		ok := false
		switch c.p.Where[i].Sign {
		case "<", "<=":
			ok = gap <= slack
		case ">", ">=":
			ok = gap >= -slack
		case "=":
			ok = math.Abs(gap) <= math.Max(slack, 1e-11)
		}
		if !ok { // a gap that is NaN included
			return false
		}
	}
	return true
}

// draw is a random point where the conditions hold. For equations, Newton steps bring it there.
func (c *pointChecker) draw() ([]float64, bool) {
	x := make([]float64, len(c.p.Variables))
	for range 4000 {
		scale := math.Pow(10, 3*c.random.Float64()-1)
		for k := range x {
			x[k] = scale * (2*c.random.Float64() - 1)
		}
		for range 30 {
			for i, g := range c.gaps {
				if c.p.Where[i].Sign != "=" {
					continue
				}
				gap, slope, square := g.Eval(x), make([]float64, len(x)), 0.0
				for k := range x {
					h, at := 1e-6*(1+math.Abs(x[k])), x[k]
					x[k] = at + h
					right := g.Eval(x)
					x[k] = at - h
					slope[k] = (right - g.Eval(x)) / (2 * h)
					x[k] = at
					square += slope[k] * slope[k]
				}
				if square > 0 {
					for k := range x {
						x[k] -= gap * slope[k] / square
					}
				}
			}
		}
		if c.allowed(x, 0) {
			return x, true
		}
	}
	return nil, false
}

// check holds a value that is proved for the whole set against its own points, and against the values at 1000 random points.
func (c *pointChecker) check(value float64, o *Optimum) {
	c.t.Helper()
	slack := 1e-9 * (1 + math.Abs(value))
	for _, p := range o.Points {
		x, period := make([]float64, len(p.Coordinates)), 0.0
		number := func(text string) float64 {
			program, err := f64eval.CompileString(text, nil)
			if err != nil {
				c.t.Fatalf("%s: %v", text, err)
			}
			return program.Eval(nil)
		}
		for k, text := range p.Coordinates {
			x[k] = number(text)
		}
		if p.Periodic != "" {
			period = number(p.Periodic)
		}
		for i := range 3 {
			x[0] += float64(i) * period
			if got := c.f.Eval(x); math.Abs(got-value) > slack || i == 0 && !c.allowed(x, 1e-9*(1+math.Abs(x[0]))) {
				c.t.Errorf("%s: the value at %v is %v, not %v, or a condition fails there", c.p.Expr, x, got, value)
			}
		}
	}
	if !o.Global {
		return
	}
	c.checkBound(value, slack)
}

func (c *pointChecker) checkBound(value, slack float64) {
	c.t.Helper()
	found := 0
	for range 1000 {
		x, ok := c.draw()
		if !ok {
			break
		}
		got := c.f.Eval(x)
		if math.IsNaN(got) { // no real value there
			continue
		}
		found++
		if c.p.Maximize && got > value+slack || !c.p.Maximize && got < value-slack {
			c.t.Errorf("%s: the value %v at %v is beyond %v", c.p.Expr, got, x, value)
			return
		}
	}
	if single := len(c.p.Variables) == 1 && strings.Contains(fmt.Sprint(c.p.Where), " = "); found < 100 && !single {
		c.t.Errorf("%s: only %d random points satisfy %v", c.p.Expr, found, c.p.Where)
	}
}

func TestOptimizeOneVariable(t *testing.T) {
	checkOptimizeRows(t, []optimizeRow{
		{"(-12*x+3*x^2+2*x^3)/10", "x", "", "oo -> oo", "-oo -> -oo"},
		{"(-12*x+3*x^2+2*x^3)/10", "x", "-3 <= x <= 2", "2 at -2", "-7/10 at 1"},
		{"x/(x^2+1)", "x", "", "1/2 at 1", "-1/2 at -1"},
		{"x^4-x^2", "x", "", "oo -> oo", "-1/4 at -sqrt(2)/2 | sqrt(2)/2"},
		{"x^4-x^2", "x", "-1/2 <= x;x <= 2", "12 at 2, edge", "-1/4 at sqrt(2)/2"},
		{"1/(x-2)", "x", "", "oo -> 2", "-oo -> 2"},
		{"exp(-2*(x-2)^2)+exp(-(x-4)^2)", "x", "0 <= x <= 6", "declined: the zeros of 8*exp(8*x - 2*x^2 - 8) - 4*x*exp(8*x - 2*x^2 - 8) - 2*x*exp(8*x - x^2 - 16) + 8*exp(8*x - x^2 - 16) could not all be found in closed form", "exp(-8)+exp(-16) at 0, edge"},
		{"x*exp(-x)", "x", "", "exp(-1) at 1", "-oo -> -oo"},
		{"x*exp(-x)", "x", "x>=0", "exp(-1) at 1", "0 at 0, edge"},
		{"sqrt(x)-x^2", "x", "", "3*2^(1/3)/8 at 4^(1/3)/4", "-oo -> oo"},
		{"x^x", "x", "", "oo -> oo", "exp(-exp(-1)) at exp(-1)"},
		{"x^x", "x", "x>0", "oo -> oo", "exp(-exp(-1)) at exp(-1)"},
		{"x^2/x", "x", "-1<=x<=1", "1 at 1, edge", "-1 at -1, edge"},
		{"sqrt(x)*sqrt(x)", "x", "", "oo -> oo", "0 at 0, edge"},
		{"sqrt(1-x^2)", "x", "", "1 at 0", "0 at -1, edge | 1, edge"},
		{"arcsin(x)+x", "x", "", "pi/2+1 at 1, edge", "-pi/2-1 at -1, edge"},
		{"arccosh(x)", "x", "", "oo -> oo", "0 at 1, edge"},
		{"log(x)/x", "x", "", "exp(-1) at e", "-oo -> 0"},
		{"x*log(x)", "x", "", "oo -> oo", "-exp(-1) at exp(-1)"},
		{"x", "x", "x>2", "oo -> oo", "2 -> 2"},
		{"x", "x", "x>=2", "oo -> oo", "2 at 2, edge"},
		{"x", "x", "x>2;x<1", "infeasible", "infeasible"},
		{"x", "x", "x>2;x<=2", "infeasible", "infeasible"},
		{"x", "x", "x^2=4", "2 at 2, edge", "-2 at -2, edge"},
		{"x", "x", "x^2=-1", "infeasible", "infeasible"},
		{"x^2", "x", "sin(x)>=1/2;0<=x;x<=7", "49 at 7, edge", "pi^2/36 at pi/6, edge"},
		{"x", "x", "sqrt(x)<=3", "9 at 9, edge", "0 at 0, edge"},
		{"x", "x", "1/x<2", "oo -> oo", "-oo -> -oo"},
		{"x^2", "x", "x^3-x<=0", "oo -> -oo", "0 at 0, edge"},
		{"sin(x)/x", "x", "", "1 -> 0", "declined: the zeros of (x*cos(x) - sin(x))/x^2 could not all be found in closed form"},
		{"exp(-x^2)", "x", "", "1 at 0", "0 -> oo"},
		{"exp(-x)*sin(x)", "x", "x>=0", "declined: the zeros of exp(-x)*cos(x) - exp(-x)*sin(x) could not all be found in closed form", "declined: the zeros of exp(-x)*cos(x) - exp(-x)*sin(x) could not all be found in closed form"},
		{"arctan(x)", "x", "", "pi/2 -> oo", "-pi/2 -> -oo"},
		{"1/x+x", "x", "x>0", "oo -> oo", "2 at 1"},
		{"x+sqrt(1-x^2)", "x", "", "sqrt(2) at sqrt(2)/2", "-1 at -1, edge"},
		{"3", "x", "", "3 at 0 | ...", "3 at 0 | ..."},
		{"3", "x", "x>2;x<1", "infeasible", "infeasible"},
		{"x^3-3*x", "x", "-10<x<10", "970 -> 10", "-970 -> -10"},
		{"x^5-x-1", "x", "-2<=x<=2", "29 at 2, edge", "-31 at -2, edge"},
		{"x^6-3*x^2+1", "x", "", "oo -> oo", "-1 at -1 | 1"},
		{"sin(1/x)", "x", "0<x<1", "declined: the function has no limit at 0", "declined: the function has no limit at 0"},
		{"x^(2/3)*(1-x)", "x", "", "3*20^(1/3)/25 at 2/5", "-oo -> oo"},
		{"x^(1/3)", "x", "x>=-1", "oo -> oo", "0 at 0, edge"},
		{"log(x^2+1)", "x", "", "oo -> oo", "0 at 0"},
		{"(x^2+1)/(x^4+3)", "x", "", "1/2 at -1 | 1", "0 -> oo"},
		{"sqrt(x^2+1)-x/2", "x", "", "oo -> oo", "sqrt(3)/2 at sqrt(3)/3"},
		{"sqrt(-1-x^2)", "x", "", "declined: the function has no real value where the conditions hold", "declined: the function has no real value where the conditions hold"},
		{"erf(x)", "x", "", "1 -> oo", "-1 -> -oo"},
		{"log(1+x)/x", "x", "x<=3", "oo -> -1", "2*log(2)/3 at 3, edge"},
		{"x*log(x)+sin(x)", "x", "0<x<=3", "declined: the zeros of log(x) + 1 + cos(x) could not all be found in closed form", "declined: the zeros of log(x) + 1 + cos(x) could not all be found in closed form"},
		{"sqrt(x)*log(x)+x^3", "x", "x<=3", "sqrt(3)*log(3)+27 at 3, edge", "declined: the zeros of (log(x) + 2 + 6*x^(5/2))/(2*sqrt(x)) could not all be found in closed form"},
		{"x^x+cos(x)", "x", "0<x<=2", "4+cos(2) at 2, edge", "declined: the zeros of x^x*log(x) + x^x - sin(x) could not all be found in closed form"},
		{"sin(x)/x", "x", "-5<=x<=5", "1 -> 0", "declined: the zeros of (x*cos(x) - sin(x))/x^2 could not all be found in closed form"},
	})
}

func TestOptimizeFunctionsByCases(t *testing.T) {
	checkOptimizeRows(t, []optimizeRow{
		{"abs(x-1)", "x", "0 <= x <= 3", "2 at 3, edge", "0 at 1"},
		{"floor(x)", "x", "0<=x<=3", "3 at 3, edge", "0 at 0, edge | ..."},
		{"x-floor(x)", "x", "0<=x<=3", "1 -> 1", "0 at 0, edge | 1 | 2 | 3, edge"},
		{"max(x,1-x)", "x", "", "oo -> oo", "1/2 at 1/2"},
		{"max(x,0)", "x", "", "oo -> oo", "0 at 0 | ..."},
		{"abs(x-1)+abs(x+1)", "x", "", "oo -> oo", "2 at -1 | 1 | ..."},
		{"piecewise(x, x<1, 3-x)", "x", "", "2 at 1", "-oo -> oo"},
		{"piecewise(x, x<1, 5)", "x", "0<=x<=2", "5 at 1 | 2, edge | ...", "0 at 0, edge"},
		{"sign(x)", "x", "", "1 at 1/2 | ...", "-1 at -1/2 | ..."},
		{"heaviside(x)", "x", "", "1 at 1/2 | ...", "0 at -1/2 | ..."},
		{"mod(x,3)", "x", "0<=x<=5", "3 -> 3", "0 at 0, edge | 3"},
	})
}

func TestOptimizePeriodic(t *testing.T) {
	checkOptimizeRows(t, []optimizeRow{
		{"sin(x)", "x", "", "1 at pi/2, period 2*pi", "-1 at -pi/2, period 2*pi"},
		{"sin(x)+sin(2*x)", "x", "", "3*sqrt(2)*sqrt(15+sqrt(33))/32+sqrt(66)*sqrt(15+sqrt(33))/32 at arccos(sqrt(33)/8-1/8), period 2*pi", "-3*sqrt(2)*sqrt(15+sqrt(33))/32-sqrt(66)*sqrt(15+sqrt(33))/32 at -arccos(sqrt(33)/8-1/8), period 2*pi"},
		{"sin(x)+cos(x)", "x", "", "sqrt(2) at pi/4, period 2*pi", "-sqrt(2) at -3*pi/4, period 2*pi"},
		{"sin(x)^2", "x", "", "1 at pi/2, period pi", "0 at 0, period pi"},
		{"abs(sin(x))", "x", "", "1 at pi/2, period pi", "0 at 0, period pi"},
		{"tan(x)", "x", "", "oo -> pi/2", "-oo -> -pi/2"},
		{"cos(x)", "x", "x>=1", "1 at 2*pi, period 2*pi", "-1 at pi, period 2*pi"},
		{"cos(x)", "x", "x>1", "1 at 2*pi, period 2*pi", "-1 at pi, period 2*pi"},
		{"sin(x)", "x", "0<=x<=10", "1 at pi/2 | 5*pi/2", "-1 at 3*pi/2"},
		{"sin(x)", "x", "x^2<=4", "1 at pi/2", "-1 at -pi/2"},
		{"cosh(x)", "x", "", "oo -> oo", "1 at 0"},
		{"sin(x)", "x", "sin(x)<=1/2", "1/2 at pi/6, edge, period 2*pi | 5*pi/6, edge, period 2*pi", "-1 at -pi/2, period 2*pi"},
		{"2*sin(3*x+1)+5", "x", "", "7 at -1/3+pi/6, period 2*pi/3", "3 at -1/3-pi/6, period 2*pi/3"},
		{"sin(x)^2+cos(x)^2", "x", "", "1 at pi/4, period pi/2 | ...", "1 at pi/4, period pi/2 | ..."},
		{"cos(x)-cos(3*x)", "x", "", "8*sqrt(3)/9 at -arcsin(sqrt(6)/3), period 2*pi | arcsin(sqrt(6)/3), period 2*pi", "-8*sqrt(3)/9 at -pi+arcsin(sqrt(6)/3), period 2*pi | pi-arcsin(sqrt(6)/3), period 2*pi"},
		{"exp(sin(x))", "x", "", "e at pi/2, period 2*pi", "exp(-1) at -pi/2, period 2*pi"},
		{"1/(1+tan(x)^2)", "x", "", "1 at 0, period pi", "0 -> -pi/2"},
		// A constant has no shortest period.
		{"sin(x)-sin(x)", "x", "", "0 at pi, period 2*pi | ...", "0 at pi, period 2*pi | ..."},
		{"cos(x)/cos(x)", "x", "", "1 at pi, period 2*pi | ...", "1 at pi, period 2*pi | ..."},
		{"tan(x)-tan(x)+3", "x", "", "3 at 0, period pi | ...", "3 at 0, period pi | ..."},
		{"sin(x)-sin(x)", "x", "cos(x)-cos(x)>=0", "0 at pi, period 2*pi | ...", "0 at pi, period 2*pi | ..."},
		{"sin(x)", "x", "cos(x)-cos(x)>=0", "1 at pi/2, period 2*pi", "-1 at -pi/2, period 2*pi"},
		{"cos(x)^4+sin(x)^4", "x", "", "1 at 0, period pi/2", "1/2 at pi/4, period pi/2"},
	})
}

func TestOptimizeLinear(t *testing.T) {
	checkOptimizeRows(t, []optimizeRow{
		{"4*x-3*y+2*z", "x,y,z", "3*x-5*y+z <= 60;x-y+2*z <= 10;x+y-z <= 20;x>=0;y>=0;z>=0", "45 at 15, 5, 0, edge", "-90 at 0, 50, 30, edge"},
		{"6*x+8*y", "x,y", "5*x+2*y <= 20;x+2*y <= 10;x>=0;y>=0", "45 at 5/2, 15/4, edge", "0 at 0, 0, edge"},
		{"20*x+10*y", "x,y", "5*x+y >= 6;2*x+2*y >= 8;x>=0;y>=0", "oo -> oo, oo", "45 at 1/2, 7/2, edge"},
		{"x+y", "x,y", "x+y<=1;x>=0;y>=0", "1 at 0, 1, edge | 1, 0, edge | ...", "0 at 0, 0, edge"},
		{"x+y", "x,y", "x+y<1;x>0;y>0", "1 -> 1, 0", "0 -> 0, 0"},
		{"x+y", "x,y", "x+y<=1;x>0;y>0", "1 at 1/2, 1/2, edge | ...", "0 -> 0, 0"},
		{"x", "x,y", "x<=1;x>=2", "infeasible", "infeasible"},
		{"x", "x,y", "x<1;x>=1", "infeasible", "infeasible"},
		{"x-y", "x,y", "x+y=2;-1<=x-y<=1", "1 at 3/2, 1/2, edge", "-1 at 1/2, 3/2, edge"},
		{"x+y", "x,y", "", "oo -> oo, oo", "-oo -> -oo, -oo"},
		{"2*x+3*y+1", "x,y", "x-y=0", "oo -> oo, oo", "-oo -> -oo, -oo"},
		{"x+y+z", "x,y,z", "x+2*y+3*z=6;x>=0;y>=0;z>=0", "6 at 6, 0, 0, edge", "2 at 0, 0, 2, edge"},
		{"3", "x,y", "x+y<=1", "3 at 0, 0 | ...", "3 at 0, 0 | ..."},
		{"x/3+y/7", "x,y", "x<=1/3;y<=1/7;x>-5;y>-5", "58/441 at 1/3, 1/7, edge", "-50/21 -> -5, -5"},
	})
}

func TestOptimizeSeveralVariables(t *testing.T) {
	checkOptimizeRows(t, []optimizeRow{
		{"x^2+y^2", "x,y", "x+y=1", "oo -> oo, -oo", "1/2 at 1/2, 1/2"},
		{"x*y", "x,y", "x^2+y^2=1", "1/2 at -sqrt(2)/2, -sqrt(2)/2 | sqrt(2)/2, sqrt(2)/2", "-1/2 at -sqrt(2)/2, sqrt(2)/2 | sqrt(2)/2, -sqrt(2)/2"},
		{"x+y", "x,y", "x^2+y^2<=1", "sqrt(2) at sqrt(2)/2, sqrt(2)/2, edge", "-sqrt(2) at -sqrt(2)/2, -sqrt(2)/2, edge"},
		{"x^2+y^2", "x,y", "x^2+y^2>=1", "oo -> oo, 0", "1 at -1, 0, edge | 1, 0, edge | ..."},
		{"x^2+x*y+y^2-3*x", "x,y", "", "oo -> oo, 0", "-3 at 2, -1"},
		{"100*(y-x^2)^2+(1-x)^2", "x,y", "", "oo -> oo, 0", "0 at 1, 1"},
		{"x+y+1/(x*y)", "x,y", "x>0;y>0", "oo -> oo, 1", "3 at 1, 1"},
		{"x*y*z", "x,y,z", "x+y+z=1;x>=0;y>=0;z>=0", "1/27 at 1/3, 1/3, 1/3", "0 at 0, 0, 1, edge | 0, 1, 0, edge | 1, 0, 0, edge | ..."},
		{"x^2-y^2", "x,y", "x^2+4*y^2<=4", "4 at -2, 0, edge | 2, 0, edge", "-1 at 0, -1, edge | 0, 1, edge"},
		{"x^2+y^2+z^2", "x,y,z", "x+2*y+3*z=6", "oo -> oo, 0, -oo", "18/7 at 3/7, 6/7, 9/7"},
		{"x", "x,y", "x^2+y^2<=-1", "infeasible", "infeasible"},
		{"x+y", "x,y", "x^2+y^2<1", "sqrt(2) -> sqrt(2)/2, sqrt(2)/2", "-sqrt(2) -> -sqrt(2)/2, -sqrt(2)/2"},
		{"exp(-x^2-y^2)", "x,y", "", "1 at 0, 0", "0 -> oo, 0"},
		{"x*exp(-x^2-y^2)", "x,y", "", "sqrt(2)*exp(-1/2)/2 at sqrt(2)/2, 0", "-sqrt(2)*exp(-1/2)/2 at -sqrt(2)/2, 0"},
		{"(x*y-1)^2+x^2", "x,y", "", "oo -> oo, 0", "declined: the best value seems to be approached at infinity, which the numeric search cannot decide"},
		{"sqrt((x-1)^2+(y-2)^2)", "x,y", "x^2+y^2=1", "sqrt(5)+1 at -sqrt(5)/5, -2*sqrt(5)/5", "sqrt(5)-1 at sqrt(5)/5, 2*sqrt(5)/5"},
		{"x^4+y^4-4*x*y", "x,y", "", "oo -> oo, 0", "-2 at -1, -1 | 1, 1"},
		{"x^2*y", "x,y", "x^2+2*y^2=6", "4 at -2, 1 | 2, 1", "-4 at -2, -1 | 2, -1"},
		{"x+2*y+3*z", "x,y,z", "x^2+y^2+z^2=1", "sqrt(14) at sqrt(14)/14, sqrt(14)/7, 3*sqrt(14)/14", "-sqrt(14) at -sqrt(14)/14, -sqrt(14)/7, -3*sqrt(14)/14"},
		{"x*y*z", "x,y,z", "x^2+2*y^2+3*z^2=6", "2*sqrt(3)/3 at -sqrt(2), -1, sqrt(6)/3 | -sqrt(2), 1, -sqrt(6)/3 | sqrt(2), -1, -sqrt(6)/3 | sqrt(2), 1, sqrt(6)/3", "-2*sqrt(3)/3 at -sqrt(2), -1, -sqrt(6)/3 | -sqrt(2), 1, sqrt(6)/3 | sqrt(2), -1, sqrt(6)/3 | sqrt(2), 1, -sqrt(6)/3"},
		{"x^2+y^2", "x,y", "x*y=1", "oo -> oo, 0", "2 at -1, -1 | 1, 1"},
		{"x^2", "x,y", "", "oo -> oo, 0", "0 at 0, 0 | ..."},
		{"log(x)+log(y)", "x,y", "x+y=10", "2*log(5) at 5, 5", "-oo -> 0, 10"},
		{"sin(x)*cos(y)", "x,y", "0<=x<=6;0<=y<=6", "declined: there are infinitely many critical points", "declined: there are infinitely many critical points"},
		{"x/(1+x^2+y^2)", "x,y", "", "1/2 at 1, 0", "-1/2 at -1, 0"},
	})
}

// The set is a single point, where the equation has no gradient. No random point of float64 numbers is near enough to it.
func TestOptimizeSinglePoint(t *testing.T) {
	r := optimizeRow{"x", "x,y", "x^2+y^2=0", "0 at 0, 0", "0 at 0, 0"}
	for _, maximize := range []bool{true, false} {
		if got := shownOptimum(r.problem(t, maximize).Optimize()); got != r.max {
			t.Errorf("maximize %v: got %s, want %s", maximize, got, r.max)
		}
	}
}

// What is known of the other symbols decides.
func TestOptimizeWithAssumptions(t *testing.T) {
	for _, r := range []struct {
		optimizeRow
		assume string
	}{
		{optimizeRow{"a*x^2+b*x+c", "x", "", "oo -> oo", "(4*a*c - b^2)/(4*a) at -b/(2*a)"}, "a>0"},
		{optimizeRow{"x*(p-x)", "x", "0<=x", "(1/4)*p^2 at (1/2)*p", "-oo -> oo"}, "p>0"},
		{optimizeRow{"x*(p-x)", "x", "0<=x<=p", "(1/4)*p^2 at (1/2)*p", "0 at 0, edge | p, edge"}, "p>0"},
		{optimizeRow{"a*x", "x", "", "declined: the sign of a is not known; say what is known with --assume", "declined: the sign of a is not known; say what is known with --assume"}, ""},
		{optimizeRow{"x^2", "x", "x<3;y>2", "declined: the sign of y - 2 is not known; say what is known with --assume", "declined: the sign of y - 2 is not known; say what is known with --assume"}, ""},
	} {
		ClearAssumptions()
		if r.assume != "" {
			if _, err := AssumeStatements(r.assume); err != nil {
				t.Fatal(err)
			}
		}
		for _, maximize := range []bool{true, false} {
			want := r.min
			if maximize {
				want = r.max
			}
			if got := shownOptimum(r.problem(t, maximize).Optimize()); got != want {
				t.Errorf("%s for %q with %q, maximize %v:\n got %s\nwant %s", r.f, r.where, r.assume, maximize, got, want)
			}
		}
	}
	ClearAssumptions()
}

// linearText is a sum such as 3*x1-1/2*x2.
func linearText(coefficients []string) string {
	var out strings.Builder
	for k, c := range coefficients {
		if k > 0 {
			out.WriteByte('+')
		}
		fmt.Fprintf(&out, "(%s)*x%d", c, k+1)
	}
	return out.String()
}

// The largest c*x for A*x <= b (or =) and x >= 0 (or free) is the smallest b*y for A'*y >= c (or =) and y >= 0 (or free): the strong duality of linear
// programs (Nocedal and Wright, Numerical Optimization, 2nd ed., Theorem 13.1).
func TestOptimizeLinearDuality(t *testing.T) {
	r := rand.New(rand.NewSource(1954))
	finite, unbounded, infeasible := 0, 0, 0
	for finite < 50 {
		n, m := 1+r.Intn(4), 1+r.Intn(4)
		number := func(lo, hi int) string {
			if r.Intn(4) == 0 {
				return fmt.Sprintf("%d/%d", lo+r.Intn(hi-lo+1), 2+r.Intn(5))
			}
			return fmt.Sprint(lo + r.Intn(hi-lo+1))
		}
		a := make([][]string, m)
		b, c := make([]string, m), make([]string, n)
		equation, free := make([]bool, m), make([]bool, n)
		for i := range a {
			a[i] = make([]string, n)
			for j := range n {
				a[i][j] = number(-2, 7)
			}
			b[i], equation[i] = number(-2, 20), r.Intn(5) == 0
		}
		for j := range n {
			c[j], free[j] = number(-5, 9), r.Intn(6) == 0
		}
		variables := func(count int) []string {
			var names []string
			for k := range count {
				names = append(names, fmt.Sprintf("x%d", k+1))
			}
			return names
		}
		var primal, dual []string
		for i := range a {
			sign := " <= "
			if equation[i] {
				sign = " = "
			} else {
				dual = append(dual, fmt.Sprintf("x%d >= 0", i+1))
			}
			primal = append(primal, linearText(a[i])+sign+b[i])
		}
		for j := range n {
			column := make([]string, m)
			for i := range a {
				column[i] = a[i][j]
			}
			sign := " >= "
			if free[j] {
				sign = " = "
			} else {
				primal = append(primal, fmt.Sprintf("x%d >= 0", j+1))
			}
			dual = append(dual, linearText(column)+sign+c[j])
		}
		solve := func(f string, count int, conditions []string, maximize bool) *Optimum {
			where, err := ReadOptimizeConditions(conditions)
			if err != nil {
				t.Fatal(err)
			}
			p := OptimizeProblem{Expr: f, Variables: variables(count), Where: where, Maximize: maximize}
			out, err := p.Optimize()
			if err != nil {
				t.Fatalf("%s for %v: %v", f, conditions, err)
			}
			return out
		}
		largest := solve(linearText(c), n, primal, true)
		smallest := solve(linearText(b), m, dual, false)
		switch {
		case !largest.Feasible:
			infeasible++
			if smallest.Feasible && smallest.Value != "-oo" {
				t.Errorf("%s for %v has no point, and its dual the value %s", linearText(c), primal, smallest.Value)
			}
		case largest.Value == "oo":
			unbounded++
			if smallest.Feasible {
				t.Errorf("%s for %v has no end, and its dual the value %s", linearText(c), primal, smallest.Value)
			}
		default:
			finite++
			if largest.Value != smallest.Value || !largest.Attained || !smallest.Attained || !largest.Global || !smallest.Global {
				t.Errorf("%s for %v: %s, and its dual %s", linearText(c), primal, shownOptimum(largest, nil), shownOptimum(smallest, nil))
			}
		}
	}
	if unbounded == 0 || infeasible == 0 {
		t.Errorf("%d problems without an end and %d without a point: both should occur", unbounded, infeasible)
	}
}

func TestReadOptimizeConditions(t *testing.T) {
	for _, c := range []struct{ statement, want string }{
		{"x<1", "x < 1"}, {"0 <= x <= 6", "0 <= x; x <= 6"}, {"1>x>=y>0", "1 > x; x >= y; y > 0"}, {"x+y = 1", "x+y = 1"},
		{"x == 2", "x = 2"}, {"x>0 and y>0", "x > 0; y > 0"}, {"max(x, y) < 3", "max(x, y) < 3"},
		{"", "error"}, {"x", "error"}, {"x <", "error"}, {"x != 1", "error"}, {"x<1 or x>2", "error"}, {"x+ < 1", "error"},
	} {
		conditions, err := ReadOptimizeConditions([]string{c.statement})
		var texts []string
		for _, w := range conditions {
			texts = append(texts, w.String())
		}
		got := strings.Join(texts, "; ")
		if err != nil {
			got = "error"
		}
		if got != c.want {
			t.Errorf("%q: %s (%v), want %s", c.statement, got, err, c.want)
		}
	}
}

// The exact and the numeric way agree wherever both have an answer.
func TestOptimizeExactAgainstNumeric(t *testing.T) {
	proved := 0
	for _, r := range []optimizeRow{
		{f: "(-12*x+3*x^2+2*x^3)/10", vars: "x", where: "-3 <= x <= 2"}, {f: "x/(x^2+1)", vars: "x", where: "-9 <= x <= 9"}, {f: "x^4-x^2", vars: "x", where: "-1/2 <= x <= 2"},
		{f: "sin(x)+sin(2*x)", vars: "x"}, {f: "x*exp(-x)", vars: "x", where: "0 <= x <= 5"}, {f: "x^x", vars: "x", where: "0 < x <= 2"},
		{f: "x-floor(x)", vars: "x", where: "0 <= x <= 3"}, {f: "max(x,1-x)", vars: "x", where: "-2 <= x <= 2"}, {f: "x^2", vars: "x", where: "sin(x) >= 1/2;0 <= x <= 7"},
		{f: "sqrt(x^2+1)-x/2", vars: "x", where: "-9 <= x <= 4"}, {f: "1/(1+tan(x)^2)", vars: "x"}, {f: "mod(x,3)", vars: "x", where: "0 <= x <= 5"},
		{f: "x*y", vars: "x,y", where: "x^2+y^2 = 1"}, {f: "x+y", vars: "x,y", where: "x^2+y^2 <= 1"}, {f: "x^2-y^2", vars: "x,y", where: "x^2+4*y^2 <= 4"},
		{f: "x*y*z", vars: "x,y,z", where: "x+y+z = 1;x >= 0;y >= 0;z >= 0"}, {f: "sqrt((x-1)^2+(y-2)^2)", vars: "x,y", where: "x^2+y^2 = 1"},
		{f: "x^2*y", vars: "x,y", where: "x^2+2*y^2 = 6"}, {f: "6*x+8*y", vars: "x,y", where: "5*x+2*y <= 20;x+2*y <= 10;x >= 0;y >= 0"},
	} {
		for _, maximize := range []bool{true, false} {
			p := r.problem(t, maximize)
			exact, err := p.Optimize()
			if err != nil {
				t.Errorf("%s: %v", r.f, err)
				continue
			}
			numeric, err := p.OptimizeNumerically(NumericOptimizeOptions{Limit: 20 * time.Second})
			if err != nil {
				t.Errorf("%s numerically: %v", r.f, err)
				continue
			}
			value, _ := exact.NumericValue()
			if exact.Attained != numeric.Attained || math.Abs(value-numeric.Value) > 1e-9*(1+math.Abs(value)) {
				t.Errorf("%s for %q, maximize %v: %s, and numerically %+v", r.f, r.where, maximize, shownOptimum(exact, nil), numeric)
			}
			if numeric.Global {
				proved++
			}
		}
	}
	if proved < 36 {
		t.Errorf("only %d of 38 numeric values were proved", proved)
	}
}
