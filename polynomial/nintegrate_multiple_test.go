package polynomial

import (
	"context"
	"errors"
	"math"
	"math/big"
	"math/rand"
	"runtime"
	"strings"
	"testing"
)

// nintegrateTestRanges reads "x 0 1; y 0 x": ranges separated by semicolons, bounds without spaces.
func nintegrateTestRanges(t *testing.T, text string) []IntegrationRange {
	t.Helper()
	var ranges []IntegrationRange
	for _, part := range strings.Split(text, ";") {
		f := strings.Fields(part)
		if len(f) != 3 {
			t.Fatalf("range %q", part)
		}
		ranges = append(ranges, IntegrationRange{f[0], f[1], f[2]})
	}
	return ranges
}

// The 21-point rule integrates every polynomial of degree at most 31 exactly and the 10-point rule
// those of degree at most 19, and neither does the next even degree.
func TestNIntegrateMultipleRuleExactness(t *testing.T) {
	for power := 0; power <= 32; power += 2 {
		var kronrod, gauss float64
		for k, node := range gk21Nodes {
			v := math.Pow(node, float64(power))
			if node != 0 {
				v *= 2
			}
			kronrod += gk21KronrodWeights[k] * v
			if k%2 == 1 {
				gauss += gk21GaussWeights[k/2] * v
			}
		}
		exact := 2 / float64(power+1)
		// The error of the 21-point rule at degree 32 is about 1e-13.
		if ok := math.Abs(kronrod-exact) < 2e-15; ok != (power <= 31) {
			t.Errorf("Kronrod rule on x^%d: %v, exact %v", power, kronrod, exact)
		}
		if ok := math.Abs(gauss-exact) < 2e-15; ok != (power <= 19) {
			t.Errorf("Gauss rule on x^%d: %v, exact %v", power, gauss, exact)
		}
	}
}

// absXYIntegral is the integral of |x*y-a| over the unit square: 1/4 - a, the integral of x*y-a, plus
// twice the integral of a-x*y over x*y < a, which is a^2*(3/4 - log(a)/2).
func absXYIntegral(a float64) float64 { return 1.0/4 - a + 2*a*a*(3.0/4-math.Log(a)/2) }

// Each value is within its own error estimate of the exact integral, and the estimate is within the
// tolerance.
func TestNIntegrateRangesValues(t *testing.T) {
	const ball = "z -sqrt(1-x^2-y^2) sqrt(1-x^2-y^2); y -sqrt(1-x^2) sqrt(1-x^2); x -1 1"
	cases := []struct {
		expr, ranges string
		want         float64
	}{
		// Example 3.67 of the book: checked against Simpson below.
		{"exp(sin(x*y))", "x 0 pi; y 0 pi", 15.5091557700046},
		// Bounds that use an outer variable: a triangle, both ways round, and a ball.
		{"3*x^2+y^3", "y 0 x; x 0 1", 4.0 / 5},
		{"3*x^2+y^3", "x y 1; y 0 1", 4.0 / 5},
		{"1", ball, 4 * math.Pi / 3},
		{"x^2+y^2+z^2", ball, 4 * math.Pi / 5},
		{"1/sqrt(1-x^2-y^2)", "y 0 sqrt(1-x^2); x 0 1", math.Pi / 2},
		// Decreasing bounds, and bounds that cross: the integral of y - x^2 over x.
		{"x+y", "x 1 0; y 0 1", -1},
		{"1", "y x^2 x; x 0 2", 2 - 8.0/3},
		{"x", "x 0 0; y 0 1", 0},
		// Singular at a corner, at an edge, and at every face.
		{"1/sqrt(x^2+y^2)", "x 0 1; y 0 1", 2 * math.Log(1+math.Sqrt2)},
		{"1/sqrt(x+y)", "x 0 1; y 0 1", 8.0 / 3 * (math.Sqrt2 - 1)},
		{"1/(1-x*y)", "x 0 1; y 0 1", math.Pi * math.Pi / 6},
		{"log(x)*log(1-y)", "x 0 1; y 0 1", 1},
		{"1/sqrt(x*y*z)", "x 0 1; y 0 1; z 0 1", 8},
		{"1/(1-x*y*z)", "x 0 1; y 0 1; z 0 1", 1.2020569031595942},
		// Kinks inside the domain: the two rules agree by accident on some panels.
		{"abs(x-y)", "x 0 1; y 0 1", 1.0 / 3},
		{"abs(x+y-z)", "x 0 1; y 0 1; z 0 1", 7.0 / 12},
		{"abs(x*y-1/3)", "x 0 1; y 0 1", absXYIntegral(1.0 / 3)},
		// Infinite bounds, one variable.
		{"exp(-x^2)", "x -oo oo", math.Sqrt(math.Pi)},
		{"exp(-x^2)", "x oo -infinity", -math.Sqrt(math.Pi)},
		{"exp(x)", "x -oo 1", math.E},
		{"1/(1+x^2)", "x 0 oo", math.Pi / 2},
		{"x^(-3/2)", "x 1 oo", 2},
		{"exp(-x)/sqrt(x)", "x 0 oo", math.Sqrt(math.Pi)},
		{"exp(-(x-20)^2)", "x -oo oo", math.Sqrt(math.Pi)},
		{"exp(-(x-1000)^2)", "x 0 oo", math.Sqrt(math.Pi)},
		{"erf(x)*exp(-x)", "x 0 oo", math.Exp(0.25) * math.Erfc(0.5)},
		{"exp(-x)*sin(20*x)", "x 0 oo", 20.0 / 401},
		// The denominators overflow a float64 where the integrand is far below the smallest one.
		{"x/(exp(x)+1)", "x 0 oo", math.Pi * math.Pi / 12},
		{"1/cosh(100*x)", "x -oo oo", math.Pi / 100},
		// Infinite bounds, several variables.
		{"x*y*exp(-x^2-y^2)", "x 0 oo; y 0 oo", 1.0 / 4},
		{"exp(-y)", "x 0 y; y 0 oo", 1},
		{"exp(-x^2-y^2-z^2)", "x -oo oo; y -oo oo; z -oo oo", math.Pow(math.Pi, 1.5)},
		// A cancellation that float64 loses completely: (1-cos(u))/u^2 at u = 10^-9*x is 1/2.
		{"(1-cos(10^(-9)*x*y))/(10^(-9)*x*y)^2", "x 0 1; y 0 1", 1.0 / 2},
	}
	for _, c := range cases {
		ranges := nintegrateTestRanges(t, c.ranges)
		res, err := NIntegrateRanges(context.Background(), c.expr, ranges)
		if err != nil {
			t.Errorf("%s over %s: %v", c.expr, c.ranges, err)
			continue
		}
		if diff := math.Abs(res.Value - c.want); diff > res.ErrorEstimate+1e-15*math.Abs(c.want) {
			t.Errorf("%s over %s: got %.15g, want %.15g: off by %g, estimate %g", c.expr, c.ranges, res.Value, c.want, diff, res.ErrorEstimate)
		}
		if limit := 20 * nintegrateTolerance(len(ranges)); res.ErrorEstimate < 0 || res.ErrorEstimate > limit {
			t.Errorf("%s over %s: error estimate %g", c.expr, c.ranges, res.ErrorEstimate)
		}
		method := NIntegrateMultipleMethod
		if len(ranges) == 1 {
			method = NIntegrateInfiniteMethod
		}
		if res.Method != method || res.Evaluations%21 != 0 {
			t.Errorf("%s over %s: method %q, %d evaluations", c.expr, c.ranges, res.Method, res.Evaluations)
		}
	}
}

// Example 3.67 by a composite Simpson rule on 2000 by 2000 panels, an independent rule.
func TestNIntegrateRangesAgainstSimpson(t *testing.T) {
	const n = 2000
	h := math.Pi / n
	weight := func(i int) float64 {
		switch {
		case i == 0 || i == n:
			return 1
		case i%2 == 1:
			return 4
		}
		return 2
	}
	sum := 0.0
	for i := 0; i <= n; i++ {
		row := 0.0
		for j := 0; j <= n; j++ {
			row += weight(j) * math.Exp(math.Sin(float64(i)*h*float64(j)*h))
		}
		sum += weight(i) * row
	}
	simpson := sum * h * h / 9
	res, err := NIntegrateRanges(context.Background(), "exp(sin(x*y))", nintegrateTestRanges(t, "x 0 pi; y 0 pi"))
	if err != nil {
		t.Fatal(err)
	}
	if math.Abs(res.Value-simpson) > 1e-9 {
		t.Errorf("got %.15g, Simpson gives %.15g", res.Value, simpson)
	}
}

// What has no value, or whose value the samples do not establish, is declined with a reason.
func TestNIntegrateRangesDeclines(t *testing.T) {
	for _, c := range []struct{ expr, ranges, reason string }{
		{"1/(x+y)^2", "x 0 1; y 0 1", "does not decrease there"},
		{"1/(x^2+y^2)", "x 0 1; y 0 1", "does not decrease there"},
		{"1/(x-y)", "x 0 1; y 0 1", ""},
		{"sqrt(x-y)", "x 0 1; y 0 1", "the value is not real"},
		{"1", "y 0 sqrt(x-2); x 0 1", "the bound sqrt(x-2) of y has no real value at x = "},
		// Odd integrands whose integral diverges: samples placed symmetrically would give 0.
		{"tan(x)", "x -2 2; y 0 1", "integrating over x at y = "},
		{"x", "x -oo oo", "does not decrease there"},
		{"x/(1+x^2)", "x -oo oo", "does not decrease there"},
		{"1/x", "x 1 oo", "between infinity and"},
		{"1", "x 0 oo", ""},
		// Converges, but not absolutely.
		{"sin(x)/x", "x 0 oo", ""},
		// The samples find nothing but a tail that has no float64 value, or nothing at all.
		{"exp(-(x-10^6)^2)", "x 0 oo", ""},
		{"abs(x)-x", "x 0 oo", "is 0 at each of the 21 points"},
		{"exp(-x)", "x oo oo", "both bounds of x are oo"},
		{"abs(x)*X", "x 0 1; X 0 1", "differ only in case"},
	} {
		res, err := NIntegrateRanges(context.Background(), c.expr, nintegrateTestRanges(t, c.ranges))
		if err == nil {
			t.Errorf("%s over %s: want it declined, got %+v", c.expr, c.ranges, res)
			continue
		}
		if errors.Is(err, ErrNumericInput) || !strings.Contains(err.Error(), c.reason) {
			t.Errorf("%s over %s: reason %q, want one with %q", c.expr, c.ranges, err, c.reason)
		}
	}
}

func TestNIntegrateRangesInputErrors(t *testing.T) {
	for _, c := range []struct{ expr, ranges string }{
		{"a*x*y", "x 0 1; y 0 1"},
		{"x*y", "x 0 1; y 0 x"}, // x is integrated by then
		{"x*y", "x 0 x; y 0 1"},
		{"x*y", "x 0 1; x 0 1"},
		{"x*y", "x 0 b; y 0 1"},
		{"x*y", "x 0 i; y 0 1"},
		{"x+", "x 0 1; y 0 1"},
		{"a*x", "x 0 oo"},
	} {
		if _, err := NIntegrateRanges(context.Background(), c.expr, nintegrateTestRanges(t, c.ranges)); !errors.Is(err, ErrNumericInput) {
			t.Errorf("%s over %s: want an input error, got %v", c.expr, c.ranges, err)
		}
	}
}

// The evaluations are bounded and the context ends the computation.
func TestNIntegrateRangesStops(t *testing.T) {
	ranges := nintegrateTestRanges(t, "x 0 1; y 0 1")
	p, _, err := newNIntegrateProblem(context.Background(), "sin(300*x*y)", ranges, 1e-10)
	if err != nil {
		t.Fatal(err)
	}
	p.maxEvaluations = 10000
	if _, err := p.integral(1, 0); !errors.Is(err, errNIntegrateEvaluations) {
		t.Errorf("want the evaluations used up, got %v", err)
	}
	if n := p.evaluations.Load(); n > 10000 {
		t.Errorf("%d evaluations", n)
	}
	if text := p.outOfEvaluations().Error(); !strings.Contains(text, "10000 evaluations") {
		t.Errorf("reason %q", text)
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := NIntegrateRanges(ctx, "x*y", ranges); !errors.Is(err, context.Canceled) {
		t.Errorf("want the context's error, got %v", err)
	}
}

// The result does not depend on how many goroutines compute it.
func TestNIntegrateRangesDeterministic(t *testing.T) {
	ranges := nintegrateTestRanges(t, "x 0 pi; y 0 pi")
	run := func() NIntegrateResult {
		res, err := NIntegrateRanges(context.Background(), "exp(sin(x*y))", ranges)
		if err != nil {
			t.Fatal(err)
		}
		return *res
	}
	want := run()
	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(1))
	if got := run(); got != want {
		t.Errorf("one goroutine: %+v, several: %+v", got, want)
	}
}

// The float64 value of an expression is within its bound of the 256-bit value, also where most of the
// digits cancel.
func TestBoundedFloatAgainst256Bits(t *testing.T) {
	random := rand.New(rand.NewSource(1))
	for _, text := range []string{
		"x+y-x*y", "(1-cos(x*y))/(x*y)^2", "sqrt(1-x^2-y^2)", "exp(-x^2-y^2)*sin(20*x)", "log(x/y)*tan(x)",
		"x^(1/3)-y^(1/3)", "x^y", "x^(-3)+y^7/3", "arctan(x-y)", "tanh(x)-tanh(y)", "sinh(x)-cosh(y)",
		"exp(100*x)-exp(100*y)", "sin(pi*x)+e^y", "ln(1+x)-x", "1/(x-y)", "sin(1000*x)*cos(500*y)",
	} {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatal(err)
		}
		f := compileBoundedFloat(parsed, []string{"x", "y"})
		exact, err := newNIntegrateFunction(parsed, text)
		if f == nil || err != nil {
			t.Fatalf("%s: not compiled (%v)", text, err)
		}
		known := 0
		for i := range 300 {
			x, y := random.Float64(), random.Float64()
			if i%2 == 1 {
				y = x * (1 + math.Ldexp(random.Float64(), -random.Intn(45))) // near the diagonal
			}
			got := f([]boundedFloat{{v: x}, {v: y}})
			if math.IsInf(got.err, 0) || math.IsNaN(got.err) || math.IsNaN(got.v) {
				continue
			}
			want, _, err := exact.at(map[string]*big.Float{"x": rsBFloat().SetFloat64(x), "y": rsBFloat().SetFloat64(y)})
			if err != nil {
				t.Errorf("%s at %v, %v: float64 has %v, 256 bits %v", text, x, y, got, err)
				continue
			}
			known++
			if diff, _ := rsBFloat().Sub(want, rsBFloat().SetFloat64(got.v)).Float64(); math.Abs(diff) > got.err {
				t.Errorf("%s at %v, %v: %v is off by %g, more than %g", text, x, y, got.v, diff, got.err)
			}
		}
		if known < 100 {
			t.Errorf("%s: only %d values", text, known)
		}
	}
	for _, text := range []string{"Si(x)", "x!", "arcsin(x)", "i*x", "z"} {
		if parsed, err := parseStandaloneExpr(text); err == nil && compileBoundedFloat(parsed, []string{"x"}) != nil {
			t.Errorf("%s: compiled", text)
		}
	}
}
