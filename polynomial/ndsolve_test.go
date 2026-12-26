package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"strconv"
	"strings"
	"testing"
)

func ndsolved(t *testing.T, equations []string, functions, variable, from, to string, opts NDSolveOptions) *NDSolveResult {
	t.Helper()
	if opts.Points == 0 {
		opts.Points = 401
	}
	if opts.Tolerance == 0 {
		opts.Tolerance = 1e-9
	}
	res, err := NDSolveStrings(equations, strings.Split(functions, ","), variable, from, to, opts)
	if err != nil {
		t.Fatalf("%q %q: %v", equations, opts.Conditions, err)
	}
	return res
}

// TestNDSolveForms solves the same problem written in the forms that are read.
func TestNDSolveForms(t *testing.T) {
	for _, c := range []struct {
		equations  []string
		functions  string
		conditions []string
		exact      func(t float64) float64 // of the first function
		from, to   string
	}{
		{[]string{"y'' + y = 0"}, "y", []string{"y(0) = 0", "y'(0) = 1"}, math.Sin, "0", "10"},
		{[]string{"y''(t) = -y(t)"}, "y", []string{"y(0) = 0", "y'(0) = 1"}, math.Sin, "0", "10"},
		{[]string{"-y = diff(y(t), t, 2)"}, "y", []string{"y(0) = 0", "y'(0) = 1"}, math.Sin, "0", "10"},
		{[]string{"diff(diff(y, t), t) + y"}, "y", []string{"y(pi) = 0", "y'(pi) = -1"}, math.Sin, "0", "10"},
		{[]string{"(y''+y)*(2+cos(t))/3 - (y''-y'')/7 = 0"}, "y", []string{"y(0) = 0", "y'(0) = 1"}, math.Sin, "0", "10"},
		{[]string{"y'''' = y"}, "y", []string{"y(0) = 0", "y'(0) = 1", "y''(0) = 0", "y'''(0) = -1"}, math.Sin, "0", "3"},
		{[]string{"x' = y", "y' = -x"}, "x,y", []string{"x(0) = 0", "y(0) = 1"}, math.Sin, "0", "10"},
		{[]string{"y' = -x", "x' = y"}, "x,y", []string{"x(0) = 0", "y(0) = 1"}, math.Sin, "0", "10"},
		// Each equation has both derivatives, so the two are solved together.
		{[]string{"x' + y' = y - x", "x' - y' = y + x"}, "x,y", []string{"x(0) = 0", "y(0) = 1"}, math.Sin, "0", "10"},
		{[]string{"x'' + t*y' = -x - t*x", "x'' - y' = 0"}, "x,y", []string{"x(0) = 0", "x'(0) = 1", "y(0) = 1"}, math.Sin, "0", "3"},
		{[]string{"t*y' + y = t^2"}, "y", []string{"y(1) = 1/3"}, func(t float64) float64 { return t * t / 3 }, "1", "4"},
		// Not linear in y', with one solution.
		{[]string{"(y'-y)^2 = 0"}, "y", []string{"y(0) = 1"}, math.Exp, "0", "3"},
		{[]string{"y' = diff(t^2*sin(t), t)"}, "y", []string{"y(0) = 0"}, func(t float64) float64 { return t * t * math.Sin(t) }, "0", "5"},
	} {
		// diff(t^2 sin t) checks that a derivative without the function is taken.
		res := ndsolved(t, c.equations, c.functions, "t", c.from, c.to, NDSolveOptions{Conditions: c.conditions})
		worst := 0.0
		for i, x := range res.Times {
			worst = math.Max(worst, math.Abs(res.Values[0][i]-c.exact(x)))
		}
		if worst > 1e-7 || worst > 10*res.ErrorEstimate[0] {
			t.Errorf("%q: error %g, estimated %g", c.equations, worst, res.ErrorEstimate[0])
		}
	}
}

// TestNDSolveBook has the values that the book Mathematica by Example prints.
func TestNDSolveBook(t *testing.T) {
	res := ndsolved(t, []string{"x' = y", "y' = -x - 2/3*(x^2-1)*y"}, "x,y", "t", "0", "30",
		NDSolveOptions{Conditions: []string{"x(0) = 1", "y(0) = 0"}, At: []string{"1"}})
	if v := res.At[0].Values; math.Abs(v[0]-0.512848) > 5e-7 || math.Abs(v[1]+0.969204) > 5e-7 {
		t.Errorf("Van der Pol at 1: %v", v)
	}
	res = ndsolved(t, []string{"y' = (t^2-y^2)*sin(y)"}, "y", "t", "0", "1", NDSolveOptions{Conditions: []string{"y(0) = -1"}, At: []string{"1"}})
	if v := res.At[0].Values[0]; math.Abs(v+0.766013) > 5e-7 {
		t.Errorf("(t^2-y^2)*sin(y) at 1: %v", v)
	}
	// y' = sin(t)*cos(y) with y(1) = 3 is separable: sec(y)+tan(y) = C*exp(-cos(t)).
	res = ndsolved(t, []string{"y' = sin(t)*cos(y)"}, "y", "t", "0", "4*pi", NDSolveOptions{Conditions: []string{"y(1) = 3"}})
	left := func(y float64) float64 { return 1/math.Cos(y) + math.Tan(y) }
	for i, x := range res.Times {
		if want := left(3) * math.Exp(math.Cos(1)-math.Cos(x)); math.Abs(left(res.Values[0][i])-want) > 1e-6 {
			t.Fatalf("y' = sin(t)*cos(y) at %g: %g, not %g", x, left(res.Values[0][i]), want)
		}
	}
}

// TestNDSolveStiff compares a stiff problem with its solution at 20 places.
func TestNDSolveStiff(t *testing.T) {
	var at []string
	for i := 1; i <= 20; i++ {
		at = append(at, fmt.Sprintf("%d/2", i))
	}
	res := ndsolved(t, []string{"y' = -1000*(y - cos(t))"}, "y", "t", "0", "10", NDSolveOptions{Conditions: []string{"y(0) = 0"}, At: at})
	if res.Method != "radau-iia-5" {
		t.Errorf("method %s", res.Method)
	}
	for _, p := range res.At {
		want := (1e6*math.Cos(p.Time) + 1e3*math.Sin(p.Time) - 1e6*math.Exp(-1000*p.Time)) / (1e6 + 1)
		if math.Abs(p.Values[0]-want) > 1e-8 {
			t.Errorf("at %g: %.12g, not %.12g", p.Time, p.Values[0], want)
		}
	}
	res = ndsolved(t, []string{"y'' - 1000*(1-y^2)*y' + y = 0"}, "y", "t", "0", "3000", NDSolveOptions{Conditions: []string{"y(0) = 2", "y'(0) = 0"}})
	if res.Method != "radau-iia-5" || res.Reached != 3000 || res.Steps > 30000 {
		t.Errorf("Van der Pol with 1000: %s to %g in %d steps", res.Method, res.Reached, res.Steps)
	}
}

func TestNDSolveStops(t *testing.T) {
	for _, c := range []struct {
		equation, condition, reason string
		reached                     float64
	}{
		{"y' = y^2", "y(0) = 1", "the solution grows without bound: y", 1},
		{"y' = -1/y", "y(0) = 1", "the derivative of y grows without bound", 0.5},
		{"y' = sqrt(1-t)", "y(0) = 1", "the right side has no real value beyond this place", 1},
		{"y' = 1/(t-1)", "y(0) = 1", "the solution grows without bound: y", 1},
		{"y' = tan(t)*y", "y(0) = 1", "the solution grows without bound: y", math.Pi / 2},
	} {
		res := ndsolved(t, []string{c.equation}, "y", "t", "0", "2", NDSolveOptions{Conditions: []string{c.condition}, At: []string{"1/4", "7/4"}})
		if res.Stopped != c.reason || math.Abs(res.Reached-c.reached) > 1e-6 {
			t.Errorf("%s: stopped at %v, %q", c.equation, res.Reached, res.Stopped)
		}
		if n := len(res.Times); n != 401 || res.Times[n-1] != res.Reached || res.At[0].Values == nil || res.At[1].Values != nil {
			t.Errorf("%s: %d places to %v, at %v", c.equation, n, res.Times[n-1], res.At)
		}
	}
	res := ndsolved(t, []string{"y' = y^2"}, "y", "t", "-3", "1/2", NDSolveOptions{Conditions: []string{"y(1/4) = -1"}})
	if res.Stopped != "" || res.Reached != 0.5 || res.StoppedLeft == "" || math.Abs(res.ReachedLeft+0.75) > 1e-6 {
		t.Errorf("to the left: %v %q, %v %q", res.ReachedLeft, res.StoppedLeft, res.Reached, res.Stopped)
	}
}

// TestNDSolveBreaks has right sides that jump or bend at places given by conditions on t. The solutions are
// integrals, or follow from them.
func TestNDSolveBreaks(t *testing.T) {
	decayAfter := func(t float64) float64 {
		if t < 1 {
			return 1 - math.Exp(-t)
		}
		return (1 - math.Exp(-1)) * math.Exp(1-t)
	}
	for _, c := range []struct {
		equation string
		exact    func(t float64) float64
	}{
		{"y' = piecewise(1, t < 1, 0) - y", decayAfter},
		{"y' = piecewise(0, t >= 1, 1) - y", decayAfter},
		{"y' = heaviside(1-t) - y", decayAfter},
		{"y' = heaviside(3-3*t)*piecewise(1, t < 1, 0) - y", decayAfter},
		{"y' = (1-sign(t-1))/2 - y", decayAfter},
		{"y' = max(0, -floor(t-1)) - y", decayAfter},
		{"y' = abs(t-1)", func(t float64) float64 { return (1 + (t-1)*math.Abs(t-1)) / 2 }},
		{"y' = floor(10*t)", func(t float64) float64 { n := math.Floor(10 * t); return n*(n-1)/20 + n*(t-n/10) }},
		{"y' = mod(t, 1/4)", func(t float64) float64 { n := math.Floor(4 * t); r := t - n/4; return n/32 + r*r/2 }},
		// A pulse of the width 0.0004, between two of the places looked at.
		{"y' = piecewise(1000, abs(t-1.00033) < 1/5000, 0)", func(t float64) float64 {
			return 1000 * math.Max(0, math.Min(t-1.00013, 0.0004))
		}},
	} {
		res := ndsolved(t, []string{c.equation}, "y", "t", "0", "3", NDSolveOptions{Conditions: []string{"y(0) = 0"}})
		for i, x := range res.Times {
			if math.Abs(res.Values[0][i]-c.exact(x)) > 1e-8 {
				t.Errorf("%s at %g: %.12g, not %.12g", c.equation, x, res.Values[0][i], c.exact(x))
				break
			}
		}
		if res.Steps > 1000 {
			t.Errorf("%s: %d steps", c.equation, res.Steps)
		}
	}
}

func TestNDSolveBoundary(t *testing.T) {
	res := ndsolved(t, []string{"y'' + y = 0"}, "y", "t", "0", "pi/2", NDSolveOptions{Conditions: []string{"y(0) = 0", "y(pi/2) = 1"}, At: []string{"1"}})
	if v := res.At[0].Values[0]; math.Abs(v-0.8414709848) > 1e-10 || res.Method != "shooting with dormand-prince-5(4)" {
		t.Errorf("y(1) = %.12g by %s", v, res.Method)
	}
	// y'' = -exp(y) with zeros at 0 and 1 has two solutions, with the slopes 0.5493... and 10.8468... at 0.
	for start, slope := range map[string]float64{"": 0.549352, "1/2": 0.549352, "11": 10.846899, "y'=11": 10.846899} {
		res = ndsolved(t, []string{"y'' = -exp(y)"}, "y", "t", "0", "1", NDSolveOptions{Conditions: []string{"y(0) = 0", "y(1) = 0"}, Start: start})
		if v := res.Values[1][0]; math.Abs(v-slope) > 2e-6 {
			t.Errorf("--start %q: slope %g", start, v)
		}
	}
}

// TestNDSolveDeclines has the problems without an answer. input says that they cannot be read.
func TestNDSolveDeclines(t *testing.T) {
	for _, c := range []struct {
		equations  []string
		functions  string
		conditions []string
		start      string
		input      bool
		reason     string
	}{
		{[]string{"(y')^2 = 1 - y^2"}, "y", []string{"y(0) = 0"}, "", false, "more than one solution for y'"},
		{[]string{"(y')^2 = 1 - y^2"}, "y", []string{"y(0) = 0"}, "", false, "sqrt("},
		{[]string{"y' + sin(y') + exp(y')*t = y"}, "y", []string{"y(0) = 0"}, "", false, "not solved for y'"},
		{[]string{"x'*y' = 1", "x' = y"}, "x,y", []string{"x(0) = 0", "y(0) = 1"}, "", false, "not linear in the highest derivatives"},
		{[]string{"y' = y(t-1)"}, "y", []string{"y(0) = 0"}, "", false, "something other than t"},
		{[]string{"y' = y'(0)"}, "y", []string{"y(0) = 0"}, "", false, "something other than t"},
		{[]string{"y = t"}, "y", []string{"y(0) = 0"}, "", false, "derivative of y"},
		{[]string{"x' = y", "x = 1"}, "x,y", []string{"x(0) = 0"}, "", false, "derivative of y"},
		{[]string{"x' + y' = t", "2*x' + 2*y' = x"}, "x,y", []string{"x(0) = 0", "y(0) = 1"}, "", false, "cannot be solved for the highest derivatives"},
		{[]string{"t*y' + y = t^2"}, "y", []string{"y(0) = 1"}, "", false, "cannot be solved for the highest derivatives at t = 0"},
		{[]string{"y' = log(t-1)"}, "y", []string{"y(0) = 1"}, "", false, "no real value at t = 0"},
		{[]string{"y' = y"}, "y", nil, "", false, "needed: 1"},
		{[]string{"y' = y"}, "y", []string{"y(0) = 1", "y(1) = 2"}, "", false, "given: 2"},
		{[]string{"y' = y"}, "y", []string{"y(0) = 1", "y(0) = 2"}, "", false, "different values"},
		{[]string{"y' = y"}, "y", []string{"y'(0) = 1"}, "", false, "derivative that the equations give"},
		{[]string{"y' = y^2"}, "y", []string{"y(-3) = 1"}, "", false, "before the interval from 0 to 1: the solution grows without bound: y"},
		{[]string{"y' = -y^2"}, "y", []string{"y(3) = 1"}, "", false, "before the interval from 0 to 1: the solution grows without bound: y"},
		{[]string{"y'' + pi^2*y = 0"}, "y", []string{"y(0) = 0", "y(1) = 1"}, "", false, "there may be none, or infinitely many"},
		{[]string{"y'' = -5*exp(y)"}, "y", []string{"y(0) = 0", "y(1) = 0"}, "", false, "there may be one, or several"},
		{[]string{"y' = i*y"}, "y", []string{"y(0) = 1"}, "", false, ""},
		{[]string{"y' = a*y"}, "y", []string{"y(0) = 1"}, "", true, "the symbol a has no value"},
		{[]string{"y' = ("}, "y", []string{"y(0) = 1"}, "", true, "cannot read"},
		{[]string{"y' = y = 1"}, "y", []string{"y(0) = 1"}, "", true, "more than one ="},
		{[]string{"y' = y"}, "y", []string{"y = 1"}, "", true, "not of the form"},
		{[]string{"y' = y"}, "y", []string{"z(0) = 1"}, "", true, "not among the functions"},
		{[]string{"y' = y"}, "y", []string{"y(0) = b"}, "", true, "b"},
		{[]string{"y' = y"}, "y", []string{"y(0) = 1"}, "2", true, "--start"},
		{[]string{"y'' = y"}, "y", []string{"y(0) = 1", "y(1) = 1"}, "y=2", true, "--start is for y'"},
	} {
		_, err := NDSolveStrings(c.equations, strings.Split(c.functions, ","), "t", "0", "1",
			NDSolveOptions{Conditions: c.conditions, Start: c.start, Points: 2, Tolerance: 1e-9})
		if err == nil || errors.Is(err, ErrNumericInput) != c.input || !strings.Contains(err.Error(), c.reason) || strings.Contains(err.Error(), "ndv") {
			t.Errorf("%q %q: %v", c.equations, c.conditions, err)
		}
	}
	for _, bounds := range [][2]string{{"1", "1"}, {"1", "0"}, {"0", "b"}, {"0", "1e999"}} {
		if _, err := NDSolveStrings([]string{"y' = y"}, []string{"y"}, "t", bounds[0], bounds[1], NDSolveOptions{Conditions: []string{"y(1) = 1"}, Points: 2, Tolerance: 1e-9}); !errors.Is(err, ErrNumericInput) {
			t.Errorf("bounds %v: %v", bounds, err)
		}
	}
}

// TestNDSolveNumbers: 1e-3 is a number in bounds, places and conditions.
func TestNDSolveNumbers(t *testing.T) {
	res := ndsolved(t, []string{"y' = 1"}, "y", "t", "1e-3", "2e0", NDSolveOptions{Conditions: []string{"y(1e-3) = 1e-3"}, At: []string{"5e-1"}})
	if res.Times[0] != 1e-3 || res.Reached != 2 || math.Abs(res.At[0].Values[0]-0.5) > 1e-12 {
		t.Errorf("from %g to %g, %v", res.Times[0], res.Reached, res.At)
	}
}

// TestNDSolveTolerance: a smaller tolerance gives a smaller error, over the whole range.
func TestNDSolveTolerance(t *testing.T) {
	before := math.Inf(1)
	for _, tolerance := range []float64{1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12} {
		res := ndsolved(t, []string{"y'' = -400*y"}, "y", "t", "0", "10", NDSolveOptions{Conditions: []string{"y(0) = 1", "y'(0) = 0"}, Tolerance: tolerance})
		worst := 0.0
		for i, x := range res.Times {
			worst = math.Max(worst, math.Abs(res.Values[0][i]-math.Cos(20*x)))
		}
		if worst >= before || worst > 10*res.ErrorEstimate[0] {
			t.Errorf("tolerance %g: error %g, before %g, estimate %g", tolerance, worst, before, res.ErrorEstimate[0])
		}
		before = worst
	}
	if before > 1e-9 {
		t.Errorf("the smallest error is %g", before)
	}
}

// TestNDSolveAgainstDSolve solves 50 random linear problems that dsolve solves too. The true error is below ten
// times the estimate. An equation of the third order has a rational characteristic root: without one dsolve takes
// seconds for its answer in radicals.
func TestNDSolveAgainstDSolve(t *testing.T) {
	random := rand.New(rand.NewSource(18))
	number := func() int { return random.Intn(9) - 4 }
	forcing := []string{"0", "1", "t", "t^2", "sin(t)", "cos(2*t)", "exp(-t)", "t*exp(-t)", "sin(3*t)"}
	largest, solved := 0.0, 0
	for tries := 0; solved < 50 && tries < 200; tries++ {
		order := 1 + random.Intn(3)
		equation, conditions, explicit := "", []string(nil), []ODECondition(nil)
		coefficients := []int{number(), number(), number(), 0}
		coefficients[order] = 0
		coefficients[min(order, 2)] = 1 + random.Intn(3)
		if order == 3 { // times (r - root)
			root := number()
			for k := 3; k >= 0; k-- {
				coefficients[k] *= -root
				if k > 0 {
					coefficients[k] += coefficients[k-1]
				}
			}
		}
		for k := order; k >= 0; k-- {
			equation += fmt.Sprintf(" + (%d)*y%s", coefficients[k], strings.Repeat("'", k))
			if k < order {
				value := fmt.Sprint(number())
				conditions = append(conditions, fmt.Sprintf("y%s(0) = %s", strings.Repeat("'", k), value))
				explicit = append(explicit, ODECondition{Order: k, Point: "0", Value: value})
			}
		}
		equation = strings.TrimPrefix(equation, " + ") + " = " + forcing[random.Intn(len(forcing))]
		exact, err := DSolveExplicitString(equation, "y", "t", explicit)
		if err != nil || len(exact.Solutions) != 1 {
			continue
		}
		value, err := numericRealFunction(exact.Solutions[0], "t")
		if err != nil {
			continue
		}
		res := ndsolved(t, []string{equation}, "y", "t", "0", "5", NDSolveOptions{Conditions: conditions, Points: 41})
		worst := 0.0
		for i, x := range res.Times {
			want, err := value(x)
			if err != nil {
				t.Fatalf("%s: dsolve's solution %s at %g: %v", equation, exact.Solutions[0], x, err)
			}
			worst = math.Max(worst, math.Abs(res.Values[0][i]-want))
		}
		solved++
		if worst > 0 {
			largest = math.Max(largest, worst/res.ErrorEstimate[0])
		}
		if worst > 10*res.ErrorEstimate[0] {
			t.Errorf("%s, %q: error %g, estimated %g", equation, conditions, worst, res.ErrorEstimate[0])
		}
	}
	if solved < 50 {
		t.Errorf("dsolve solved %d problems only", solved)
	}
	t.Logf("the largest ratio of the error to its estimate is %.3g", largest)
}

// TestNDSolveJumpsAtEveryTolerance: the solution is 0 but for roundings at the jump t = 1 of the first
// equation, which once made the next step too short to take. The second equation jumps in y, and the short steps there
// were once taken for those of a stiff problem.
func TestNDSolveJumpsAtEveryTolerance(t *testing.T) {
	for _, tolerance := range []float64{1e-3, 1e-6, 1e-9, 1e-10, 1e-11, 1e-12} {
		options := NDSolveOptions{Conditions: []string{"y(0) = 0"}, Tolerance: tolerance}
		res := ndsolved(t, []string{"y' = t - 1/2 - floor(t)"}, "y", "t", "0", "3", options)
		for i, x := range res.Times {
			if r := x - math.Floor(x); math.Abs(res.Values[0][i]-(r*r-r)/2) > 1e-14 {
				t.Fatalf("tolerance %g, sawtooth at %g: %g", tolerance, x, res.Values[0][i])
			}
		}
		// y falls from -n to -n-1 in the time 1/(n+1).
		res = ndsolved(t, []string{"y' = floor(y) - piecewise(1, y = 0, 0)"}, "y", "t", "0", "2", options)
		time, n := 0.0, 0.0
		for time+1/(n+1) <= 2 {
			n++
			time += 1 / n
		}
		want := -n - (n+1)*(2-time)
		if e := math.Abs(res.Values[0][400] - want); res.Reached != 2 || res.Method != "dormand-prince-5(4)" || e > 10*res.ErrorEstimate[0] {
			t.Errorf("tolerance %g, stairs: %g at %g by %s, not %g; estimate %g", tolerance, res.Values[0][400], res.Reached, res.Method, want, res.ErrorEstimate[0])
		}
	}
}

// TestNDSolveLongIntervals: the length of the interval changes nothing near its lower bound. Two jumps were
// taken for one when their distance was small against it, and steps had a lower bound that grew with it.
func TestNDSolveLongIntervals(t *testing.T) {
	for _, to := range []string{"10", "1e6", "1e15", "1e30", "1e300", "1e308"} {
		for _, c := range []struct {
			equation, start string
			want            float64
		}{
			{"y' = heaviside(t-1)-heaviside(t-2)", "y(0) = 0", 1},
			{"y' = piecewise(1, 1 <= t and t < 2, 0)", "y(0) = 0", 1},
			{"y' = 1000*(heaviside(t-1)-heaviside(t-1001/1000))", "y(0) = 0", 1},
			{"y' = -y", "y(0) = 1", math.Exp(-3)},
			{"y' = y*(1-y)", "y(0) = 1/2", 1 / (1 + math.Exp(-3))},
		} {
			res := ndsolved(t, []string{c.equation}, "y", "t", "0", to, NDSolveOptions{Conditions: []string{c.start}, At: []string{"3"}})
			if v := res.At[0].Values; res.Stopped != "" || v == nil || math.Abs(v[0]-c.want) > 1e-8 {
				t.Errorf("%s to %s: y(3) = %v, not %g; %q", c.equation, to, v, c.want, res.Stopped)
			}
		}
	}
	// The solution leaves the float64 numbers. A first step about as long as the interval would take it to 0.
	for _, to := range []string{"1e3", "1e15", "1e30", "1e308"} {
		res := ndsolved(t, []string{"y' = y"}, "y", "t", "0", to, NDSolveOptions{Conditions: []string{"y(0) = 1"}})
		if res.Reached < 700 || res.Reached > 710 || !strings.Contains(res.Stopped, "largest float64") {
			t.Errorf("y' = y to %s: reached %g, %q", to, res.Reached, res.Stopped)
		}
	}
}

// TestNDSolveExtremeBounds: each of these ran without an end.
func TestNDSolveExtremeBounds(t *testing.T) {
	_, err := NDSolveStrings([]string{"y' = 0"}, []string{"y"}, "t", "-1e308", "1e308", NDSolveOptions{Conditions: []string{"y(0) = 1"}, Points: 2, Tolerance: 1e-9})
	if err == nil || errors.Is(err, ErrNumericInput) || !strings.Contains(err.Error(), "length of the interval") {
		t.Errorf("an interval of infinite length: %v", err)
	}
	for _, bounds := range [][2]string{{"0", "1e308"}, {"1e308", "1.1e308"}, {"0", "5e-324"}, {"0", "1e-320"}, {"1", "1+2^(-52)"}} {
		res := ndsolved(t, []string{"y' = heaviside(t+1)"}, "y", "t", bounds[0], bounds[1], NDSolveOptions{Conditions: []string{"y(" + bounds[0] + ") = 1"}, Points: 2})
		length := res.Times[len(res.Times)-1] - res.Times[0]
		if y := res.Values[0][len(res.Times)-1]; res.Stopped != "" || math.Abs(y-1-length) > 1e-9*(1+length) {
			t.Errorf("%v: %g after %g, %q", bounds, y, length, res.Stopped)
		}
	}
	// Many steps, all of them below the smallest normal number 2.2e-308. The exact end is (1 - cos(x))/1000 for
	// the interval 0 to x*1e-308.
	for _, x := range []float64{1, 1.0 / 64, 10} {
		to := nsolveNumber(x * 1e-308)
		res := ndsolved(t, []string{"y' = 10^305*sin(10^308*t)"}, "y", "t", "0", to, NDSolveOptions{Conditions: []string{"y(0) = 0"}, Points: 2, Tolerance: 1e-12})
		if y, want := res.Values[0][1], (1-math.Cos(x))/1000; res.Stopped != "" || math.Abs(y-want) > 1e-11 {
			t.Errorf("to %s: %g, not %g; %q", to, y, want, res.Stopped)
		}
	}
}

// lorenz are the equations of the book's 6.33. lorenzTaylor gives reference values.
var lorenz = []string{"x'=-7*x+7*y", "y'=28*x-y-x*z", "z'=x*y-3*z"}

// lorenzTaylor solves them from (3, 4, 2) at 0 by Taylor series of the order 40 in 300 bits.
func lorenzTaylor(until int) [3]float64 {
	const order, prec, parts = 40, 300, 64
	number := func(v float64) *big.Float { return new(big.Float).SetPrec(prec).SetFloat64(v) }
	zero := func() *big.Float { return new(big.Float).SetPrec(prec) }
	state := [3]*big.Float{number(3), number(4), number(2)}
	h := number(1.0 / parts)
	for range until * parts {
		var c [3][]*big.Float
		for i := range c {
			c[i] = []*big.Float{state[i]}
		}
		for k := 0; k < order; k++ {
			xz, xy := zero(), zero()
			for j := 0; j <= k; j++ {
				xz.Add(xz, zero().Mul(c[0][j], c[2][k-j]))
				xy.Add(xy, zero().Mul(c[0][j], c[1][k-j]))
			}
			next := [3]*big.Float{
				zero().Mul(number(7), zero().Sub(c[1][k], c[0][k])),
				zero().Sub(zero().Sub(zero().Mul(number(28), c[0][k]), c[1][k]), xz),
				zero().Sub(xy, zero().Mul(number(3), c[2][k])),
			}
			for i := range c {
				c[i] = append(c[i], next[i].Quo(next[i], number(float64(k+1))))
			}
		}
		for i := range c {
			sum := zero()
			for k := order; k >= 0; k-- {
				sum.Add(sum.Mul(sum, h), c[i][k])
			}
			state[i] = sum
		}
	}
	var out [3]float64
	for i := range out {
		out[i], _ = state[i].Float64()
	}
	return out
}

// TestNDSolveDigits: the digits that Digits leaves of a chaotic solution are right up to one unit of the last.
func TestNDSolveDigits(t *testing.T) {
	conditions := []string{"x(0)=3", "y(0)=4", "z(0)=2"}
	for _, until := range []int{5, 10, 15, 20, 25} {
		want := lorenzTaylor(until)
		res := ndsolved(t, lorenz, "x,y,z", "t", "0", "25", NDSolveOptions{Conditions: conditions, At: []string{strconv.Itoa(until)}, Smaller: NDSolveMinTolerance})
		p := res.At[0]
		for i, v := range p.Values {
			digits := p.Digits(i)
			unit := math.Pow(10, math.Floor(math.Log10(math.Abs(v)))-float64(digits-1))
			if digits < 1 || math.Abs(v-want[i]) > unit {
				t.Errorf("%s(%d) = %g with %d digits, want %g", res.Names[i], until, v, digits, want[i])
			}
		}
		if smaller := res.Tolerance == NDSolveMinTolerance; smaller != (until == 25) || res.CertainTo < float64(until) {
			t.Errorf("at %d: tolerance %g, certain to %g", until, res.Tolerance, res.CertainTo)
		}
	}
	// Two solutions that parted are close at some places by chance: no error decreases.
	places := make([]string, 0, 60)
	for k := 41; k < 101; k++ {
		places = append(places, strconv.Itoa(k))
	}
	res := ndsolved(t, lorenz, "x,y,z", "t", "0", "100", NDSolveOptions{Conditions: conditions, At: places, Smaller: NDSolveMinTolerance})
	for k, p := range res.At {
		for i := range p.Values {
			if p.Digits(i) != 0 || k > 0 && p.Errors[i] < res.At[k-1].Errors[i] {
				t.Errorf("%s(%g) = %g with the error %g has %d digits", res.Names[i], p.Time, p.Values[i], p.Errors[i], p.Digits(i))
			}
		}
	}
	if res.CertainTo < 25 || res.CertainTo > 40 || res.CertainFrom != 0 {
		t.Errorf("certain from %g to %g", res.CertainFrom, res.CertainTo)
	}
}

// TestNDSolveConditionsOutside: the solution starts at the conditions, and the interval asked for is given back.
func TestNDSolveConditionsOutside(t *testing.T) {
	for _, c := range []struct{ from, to, condition string }{{"3", "5", "y(0) = 1"}, {"-2", "-1", "y(0) = 1"}, {"0", "1", "y(-2) = exp(2)"}} {
		res := ndsolved(t, []string{"y'=-y"}, "y", "t", c.from, c.to, NDSolveOptions{Conditions: []string{c.condition}, Points: 11})
		from, _ := strconv.ParseFloat(c.from, 64)
		to, _ := strconv.ParseFloat(c.to, 64)
		if res.Times[0] != from || res.Times[10] != to || res.Reached != to || res.ReachedLeft != from || res.CertainTo != to || res.CertainFrom != from {
			t.Errorf("%v: from %g to %g, reached %g and %g, certain %g to %g", c, res.Times[0], res.Times[10], res.ReachedLeft, res.Reached, res.CertainFrom, res.CertainTo)
		}
		for i, x := range res.Times {
			if math.Abs(res.Values[0][i]-math.Exp(-x)) > 1e-8 {
				t.Errorf("%v: y(%g) = %g", c, x, res.Values[0][i])
			}
		}
	}
	// Boundary values on both sides of the interval.
	res := ndsolved(t, []string{"y''=-y"}, "y", "t", "1/2", "1", NDSolveOptions{Conditions: []string{"y(0) = 0", "y(pi/2) = 1"}, Points: 3})
	if math.Abs(res.Values[0][1]-math.Sin(0.75)) > 1e-8 {
		t.Errorf("y(0.75) = %g", res.Values[0][1])
	}
	// A solution that stops inside the interval, coming from the right.
	res = ndsolved(t, []string{"y'=y^2"}, "y", "t", "-3", "0", NDSolveOptions{Conditions: []string{"y(1) = -1/3"}, Points: 3})
	if math.Abs(res.ReachedLeft+2) > 1e-5 || res.StoppedLeft == "" || res.Reached != 0 || res.Stopped != "" {
		t.Errorf("reached %g %q and %g %q", res.ReachedLeft, res.StoppedLeft, res.Reached, res.Stopped)
	}
}
