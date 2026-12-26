package polynomial

import (
	"errors"
	"math"
	"strings"
	"testing"
	"time"
)

func TestOptimizeNumerically(t *testing.T) {
	humps := "exp(-2*(x-2)^2)+exp(-(x-4)^2)"
	for _, r := range []struct {
		f, vars, where string
		maximize       bool
		value          float64
		points         [][]float64 // nil for a value that is approached at the next one
		approached     []float64
		period         string
	}{
		{humps, "x", "0 <= x <= 6", true, 1.0190337420646298, [][]float64{{2.019624476951338}}, nil, ""},
		{humps, "x", "0 <= x <= 6", false, math.Exp(-8) + math.Exp(-16), [][]float64{{0}}, nil, ""},
		{humps, "x", "", true, 1.0190337420646298, [][]float64{{2.019624476951338}}, nil, ""},
		// Functions with gaps, poles and corners.
		{"1/(x-2)", "x", "0 <= x <= 6", true, math.Inf(1), nil, []float64{2}, ""},
		{"1/(x-2)", "x", "0 <= x <= 6", false, math.Inf(-1), nil, []float64{2}, ""},
		{"sin(x)/x", "x", "-5 <= x <= 5", true, 1, nil, []float64{0}, ""},
		{"sin(x)/x", "x", "-5 <= x <= 5", false, -0.21723362821122166, [][]float64{{-4.493409457909064}, {4.493409457909064}}, nil, ""},
		{"x*log(x)+sin(x)", "x", "0 < x <= 3", true, 3.436956874064283, [][]float64{{3}}, nil, ""},
		{"x-floor(x)", "x", "0 <= x <= 3", true, 1, nil, []float64{1}, ""},
		{"abs(x^2-1)+x/10", "x", "-2 <= x <= 2", false, -0.1, [][]float64{{-1}}, nil, ""},
		// Functions of package ball.
		{"besselj(0,x)", "x", "0 <= x <= 20", false, -0.402759395702553, [][]float64{{3.8317059702075125}}, nil, ""},
		{"gamma(x)", "x", "1/2 <= x <= 3", false, 0.8856031944108887, [][]float64{{1.4616321449683622}}, nil, ""},
		{"erf(x)-x^2/2", "x", "-1 <= x <= 2", true, 0.4328205378962746, [][]float64{{0.695565842209894}}, nil, ""},
		// Periodic functions are searched over one period.
		{"tan(x)^2+sin(x)", "x", "", true, math.Inf(1), nil, []float64{-math.Pi / 2}, "?"},
		{"sin(x)+cos(3*x)/2", "x", "", false, -1.3893834169803874, [][]float64{{-1.1410236607661448}}, nil, "2*pi"},
		// u^0 has a value only where u has one.
		{"log(x)^0+x", "x", "-2 <= x <= 2", false, 1, nil, []float64{0}, ""},
		{"x", "x", "-2 <= x <= 2;log(x)^0 >= 0", false, 0, nil, []float64{0}, ""},
		// To be near the edge of a strict condition is not to lie on it.
		{"(x-1/10000000000)^2", "x", "0 < x <= 5", false, 0, [][]float64{{1e-10}}, nil, ""},
		{"x^2", "x", "0 < x <= 5", false, 0, nil, []float64{0}, ""},
		{"(x-1/10000000000)^2+y^2", "x,y", "x > 0", false, 0, [][]float64{{1e-10, 0}}, nil, ""},
		{"3-(x-1+1/10000000000)^2-y^2", "x,y", "0 <= x < 1", true, 3, [][]float64{{1 - 1e-10, 0}}, nil, ""},
		{"x^2+y^2", "x,y", "x > 0", false, 0, nil, []float64{0, 0}, ""},
		// Several variables.
		{"x^2+y^2", "x,y", "x+y = 1", false, 0.5, [][]float64{{0.5, 0.5}}, nil, ""},
		{"x*y", "x,y", "x^2+y^2 = 1", true, 0.5, [][]float64{{-math.Sqrt2 / 2, -math.Sqrt2 / 2}, {math.Sqrt2 / 2, math.Sqrt2 / 2}}, nil, ""},
		{"sin(x)*cos(y)", "x,y", "0 <= x <= 3;-1 <= y <= 4", false, -1, [][]float64{{math.Pi / 2, math.Pi}}, nil, ""},
		{"4*x-3*y+2*z", "x,y,z", "3*x-5*y+z <= 60;x-y+2*z <= 10;x+y-z <= 20;x >= 0;y >= 0;z >= 0", true, 45, [][]float64{{15, 5, 0}}, nil, ""},
	} {
		row := optimizeRow{f: r.f, vars: r.vars, where: r.where}
		p := row.problem(t, r.maximize)
		begin := time.Now()
		got, err := p.OptimizeNumerically(NumericOptimizeOptions{Limit: 40 * time.Second})
		if err != nil {
			t.Errorf("%s for %q: %v", r.f, r.where, err)
			continue
		}
		if !got.Global || got.TimeOut || !got.Feasible {
			t.Errorf("%s for %q: not proved after %v: %+v", r.f, r.where, time.Since(begin), got)
			continue
		}
		same := got.Value == r.value || math.Abs(got.Value-r.value) <= 1e-7*(1+math.Abs(r.value))
		if !same || got.Attained != (r.points != nil) || len(got.Points) != len(r.points) || got.Points != nil && !got.AllPoints {
			t.Errorf("%s for %q, maximize %v: %+v, want %v at %v", r.f, r.where, r.maximize, got, r.value, r.points)
			continue
		}
		for i, point := range got.Points {
			for k, x := range point.Coordinates {
				if want := r.points[i][k]; math.Abs(x-want) > 1e-7 {
					t.Errorf("%s for %q: the point %v, want %v", r.f, r.where, point, r.points[i])
				}
			}
			if point.Residual > 1e-9 || point.Periodic != r.period {
				t.Errorf("%s for %q: the point %+v, want the period %q", r.f, r.where, point, r.period)
			}
		}
		for k, x := range got.Approached {
			if math.Abs(x-r.approached[k]) > 1e-9 {
				t.Errorf("%s for %q: approached at %v, want %v", r.f, r.where, got.Approached, r.approached)
			}
		}
		if !math.IsInf(got.Value, 0) && !strings.ContainsAny(r.f, "j") { // compile does not know every Bessel function
			newPointChecker(t, p).checkBound(got.Value, 1e-9*(1+math.Abs(got.Value)))
		}
	}
}

// Near a starting point the search finds the local extreme there, and says that it proves nothing for the whole set.
func TestOptimizeNumericallyFromStart(t *testing.T) {
	for _, r := range []struct {
		f, vars, where string
		start, point   []float64
		value          float64
	}{
		{"exp(-2*(x-2)^2)+exp(-(x-4)^2)", "x", "0 <= x <= 6", []float64{4}, []float64{3.998644440520845}, 1.000337281555304},
		{"exp(-2*(x-2)^2)+exp(-(x-4)^2)", "x", "", []float64{1}, []float64{2.019624476951338}, 1.0190337420646298},
		{"-x^4+x^2-y^2", "x,y", "", []float64{2, 1}, []float64{math.Sqrt2 / 2, 0}, 0.25},
		{"-x^4+x^2-y^2", "x,y", "x+y = 3", []float64{2, 1}, []float64{math.Cbrt(1.5), 3 - math.Cbrt(1.5)}, -3.848785908510006},
	} {
		got, err := (optimizeRow{f: r.f, vars: r.vars, where: r.where}).problem(t, true).OptimizeNumerically(NumericOptimizeOptions{Start: r.start, Limit: 20 * time.Second})
		if err != nil {
			t.Errorf("%s from %v: %v", r.f, r.start, err)
			continue
		}
		if got.Global || got.AllPoints || len(got.Points) != 1 || math.Abs(got.Value-r.value) > 1e-9 {
			t.Errorf("%s from %v: %+v, want %v", r.f, r.start, got, r.value)
			continue
		}
		for k, x := range got.Points[0].Coordinates {
			if math.Abs(x-r.point[k]) > 1e-7 {
				t.Errorf("%s from %v: %v, want %v", r.f, r.start, got.Points[0], r.point)
			}
		}
	}
}

func TestOptimizeNumericallyDeclines(t *testing.T) {
	for _, r := range []struct {
		f, vars, where, why string
		class               error
	}{
		{"a*x", "x", "0 <= x <= 1", "a numeric search needs a number for a", ErrOptimizeNeedsNumbers},
		{"f(x)", "x", "0 <= x <= 1", "does not know the function f", ErrOptimizeDeclined},
		{"x^2", "x", "", "may have no end", ErrOptimizeDeclined},
		{"(x*y-1)^2+x^2", "x,y", "", "", ErrOptimizeDeclined},
		{"log(x)^0", "x", "-2 <= x <= -1", "no real value", ErrOptimizeDeclined},
		{"sqrt(x)^0+y^2", "x,y", "-2 <= x <= -1;-1 <= y <= 1", "no real value", ErrOptimizeDeclined},
	} {
		maximize := r.vars == "x"
		got, err := (optimizeRow{f: r.f, vars: r.vars, where: r.where}).problem(t, maximize).OptimizeNumerically(NumericOptimizeOptions{Limit: 20 * time.Second})
		if err == nil || !errors.Is(err, r.class) || !strings.Contains(err.Error(), r.why) {
			t.Errorf("%s for %q: %+v, %v; want %q", r.f, r.where, got, err, r.why)
		}
	}
}

// A constant that is written with periodic functions has no shortest period. It is found nevertheless, and at once.
func TestOptimizeNumericallyPeriodicConstants(t *testing.T) {
	for _, r := range []struct {
		f, where string
		value    float64
	}{
		{"sin(x)-sin(x)", "", 0}, {"cos(x)/cos(x)", "", 1}, {"tan(x)-tan(x)+3", "", 3}, {"0*sin(x)+5", "", 5}, {"sin(x)^0", "", 1}, {"sin(x+pi)+sin(x)", "", 0},
		{"sin(x)-sin(x)", "x >= 0", 0}, {"sin(x)-sin(x)", "cos(x) >= 1/2", 0}, {"sin(x)-sin(x)", "cos(x)-cos(x) >= 0", 0}, {"sin(x)^2+cos(x)^2", "", 1},
	} {
		for _, maximize := range []bool{false, true} {
			p := (optimizeRow{f: r.f, vars: "x", where: r.where}).problem(t, maximize)
			got, err := p.OptimizeNumerically(NumericOptimizeOptions{Limit: 60 * time.Second})
			if err != nil || !got.Global || !got.Attained || got.AllPoints || got.TimeOut || math.Abs(got.Value-r.value) > 1e-9 || len(got.Points) == 0 {
				t.Errorf("%s for %q: %+v, %v; want %v", r.f, r.where, got, err, r.value)
			}
			// The preparation of the search ends with its time too.
			begin := time.Now()
			got, err = p.OptimizeNumerically(NumericOptimizeOptions{Limit: time.Millisecond})
			if err == nil && math.Abs(got.Value-r.value) > 1e-9 {
				t.Errorf("%s for %q in a millisecond: %+v, want %v", r.f, r.where, got, r.value)
			}
			if took := time.Since(begin); took > 20*time.Second {
				t.Errorf("%s for %q: a search of a millisecond took %v", r.f, r.where, took)
			}
		}
	}
}

// The exact arithmetic ends when its time is over, and goes on without such a time.
func TestDfEnvUntil(t *testing.T) {
	v := newDfEnv()
	work := func() {
		for range 1000 {
			v.tick(1)
		}
	}
	v.until = time.Now().Add(-time.Second)
	if why, ok := dfTry(work); ok || why != "the time is over" {
		t.Errorf("after the time: %q, %v", why, ok)
	}
	for _, until := range []time.Time{{}, time.Now().Add(time.Hour)} {
		v.until = until
		if why, ok := dfTry(work); !ok {
			t.Errorf("until %v: %q", until, why)
		}
	}
}

// When the time is over, the answer is the best point so far, without a proof.
func TestOptimizeNumericallyTimeLimit(t *testing.T) {
	r := optimizeRow{f: "sin(7*a*b)*cos(7*a*b+1)+sin(5*c*d)*cos(5*c*d+2)+sin(a*d-b*c)*cos(a*d-b*c+3)+sin(a*c-b*d)*cos(a+b+c+d)", vars: "a,b,c,d", where: "-50<=a<=50;-50<=b<=50;-50<=c<=50;-50<=d<=50"}
	begin := time.Now()
	got, err := r.problem(t, true).OptimizeNumerically(NumericOptimizeOptions{Limit: 200 * time.Millisecond})
	if err != nil {
		t.Fatal(err)
	}
	if got.Global || !got.TimeOut || !got.Attained || len(got.Points) == 0 {
		t.Errorf("%+v", got)
	}
	if took := time.Since(begin); took > 20*time.Second {
		t.Errorf("the search went on for %v", took)
	}
}
