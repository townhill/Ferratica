package interval_test

import (
	"math"
	"math/big"
	"math/rand"
	"testing"

	"ferratica/ast"
	"ferratica/internal/ball"
	. "ferratica/internal/interval"
	"ferratica/parser"
)

// anyNumber is a number of a random size.
func anyNumber(r *rand.Rand, smallest, largest int) float64 {
	x := math.Ldexp(1+r.Float64(), smallest+r.Intn(largest-smallest+1))
	if r.Intn(2) == 0 {
		return -x
	}
	return x
}

func TestArithmeticHoldsTheExactResult(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	rat := func(x float64) *big.Rat { return new(big.Rat).SetFloat64(x) }
	holds := func(name string, a, b float64, got Interval, exact *big.Rat) {
		t.Helper()
		if math.IsInf(got.Lo, 0) || math.IsInf(got.Hi, 0) {
			t.Fatalf("%v %s %v: the end of %v is infinite", a, name, b, got)
		}
		if rat(got.Lo).Cmp(exact) > 0 || rat(got.Hi).Cmp(exact) < 0 {
			t.Fatalf("%v %s %v: %v does not hold %s", a, name, b, got, exact.FloatString(30))
		}
		nearest, isExact := exact.Float64()
		if isExact && !got.IsPoint() || !isExact && got.Hi != math.Nextafter(got.Lo, math.Inf(1)) {
			t.Fatalf("%v %s %v: %v is wider than it has to be around %v", a, name, b, got, nearest)
		}
	}
	for range 20000 {
		a, b := anyNumber(r, -60, 60), anyNumber(r, -60, 60)
		if r.Intn(4) == 0 {
			a, b = math.Trunc(a), 1+math.Trunc(math.Abs(b))
		}
		p, q := Point(a), Point(b)
		holds("+", a, b, Add(p, q), new(big.Rat).Add(rat(a), rat(b)))
		holds("-", a, b, Sub(p, q), new(big.Rat).Sub(rat(a), rat(b)))
		holds("*", a, b, Mul(p, q), new(big.Rat).Mul(rat(a), rat(b)))
		holds("/", a, b, Div(p, q), new(big.Rat).Quo(rat(a), rat(b)))
		root := Sqrt(Point(math.Abs(a)))
		if low, high := rat(root.Lo), rat(root.Hi); low.Mul(low, low).Cmp(rat(math.Abs(a))) > 0 || high.Mul(high, high).Cmp(rat(math.Abs(a))) < 0 {
			t.Fatalf("sqrt(%v): %v does not hold it", math.Abs(a), root)
		}
	}
}

func TestArithmeticOverIntervals(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	number := func() Interval {
		a, b := anyNumber(r, -3, 3), anyNumber(r, -3, 3)
		return Interval{Lo: math.Min(a, b), Hi: math.Max(a, b)}
	}
	inside := func(a Interval) float64 {
		return math.Min(a.Hi, math.Max(a.Lo, a.Lo+r.Float64()*(a.Hi-a.Lo)))
	}
	for range 20000 {
		a, b := number(), number()
		x, y := inside(a), inside(b)
		for _, c := range []struct {
			name  string
			over  Interval
			value Interval
		}{
			{"a+b", Add(a, b), Add(Point(x), Point(y))}, {"a-b", Sub(a, b), Sub(Point(x), Point(y))},
			{"a*b", Mul(a, b), Mul(Point(x), Point(y))}, {"a/b", Div(a, b), Div(Point(x), Point(y))},
			{"a^2", Sqr(a), Sqr(Point(x))}, {"|a|", Abs(a), Abs(Point(x))},
		} {
			if !c.value.Inside(c.over) {
				t.Fatalf("%s for a=%v, b=%v: %v does not hold %v, the value at %v and %v", c.name, a, b, c.over, c.value, x, y)
			}
		}
	}
	if got := Div(Point(1), Interval{Lo: 0, Hi: 2}); got.Lo != 0.5 || !math.IsInf(got.Hi, 1) {
		t.Errorf("1/[0, 2] = %v", got)
	}
	if got := Div(Point(1), Interval{Lo: -1, Hi: 2}); !math.IsInf(got.Lo, -1) || !math.IsInf(got.Hi, 1) {
		t.Errorf("1/[-1, 2] = %v", got)
	}
	if got := Meet(Point(1), Point(2)); !got.IsEmpty() {
		t.Errorf("the meet of 1 and 2 is %v", got)
	}
}

// The values of package math are moved outwards by a margin. Here they are compared with the proved enclosures of package ball.
func TestElementaryMargins(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	anywhere := func() float64 { return anyNumber(r, -30, 9) }
	unit := func() float64 { return math.Max(-1, math.Min(1, anyNumber(r, -30, -1))) }
	positive := func() float64 { return math.Abs(anyNumber(r, -30, 30)) }
	small := func() float64 { return anyNumber(r, -30, 5) }
	for _, c := range []struct {
		name string
		over func(Interval) Interval
		ball func(ball.Ctx, ball.Complex) ball.Complex
		draw func() float64
	}{
		{"exp", Exp, ball.Ctx.Exp, anywhere}, {"log", Log, ball.Ctx.Log, positive}, {"sin", Sin, ball.Ctx.Sin, anywhere},
		{"cos", Cos, ball.Ctx.Cos, anywhere}, {"tan", Tan, ball.Ctx.Tan, anywhere}, {"atan", Atan, ball.Ctx.Atan, anywhere},
		{"asin", Asin, ball.Ctx.Asin, unit}, {"acos", Acos, ball.Ctx.Acos, unit}, {"sinh", Sinh, ball.Ctx.Sinh, small},
		{"cosh", Cosh, ball.Ctx.Cosh, small}, {"tanh", Tanh, ball.Ctx.Tanh, small}, {"asinh", Asinh, ball.Ctx.Asinh, anywhere},
		{"acosh", Acosh, ball.Ctx.Acosh, func() float64 { return 1 + positive() }},
		{"atanh", Atanh, ball.Ctx.Atanh, func() float64 { return unit() * 0.999 }},
	} {
		for range 1500 {
			x := c.draw()
			got := c.over(Point(x))
			var lo, hi *big.Float
			if stopped := ball.Catch(func() {
				lo, hi, _ = c.ball(ball.NewCtx(160, 1e9), ball.Complex{Re: ball.Float(x), Im: ball.Int(0)}).Re.Ends()
			}); stopped != nil {
				t.Fatalf("%s(%v): %v", c.name, x, stopped.Reason)
			}
			if one := big.NewFloat(1); lo != nil && (c.name == "sin" || c.name == "cos" || c.name == "tanh") {
				if lo.Cmp(big.NewFloat(-1)) < 0 { // the ball around a value next to -1 or 1 goes beyond
					lo = big.NewFloat(-1)
				}
				if hi.Cmp(one) > 0 {
					hi = one
				}
			}
			low, high := big.NewFloat(got.Lo), big.NewFloat(got.Hi)
			if lo == nil || low.Cmp(lo) > 0 || high.Cmp(hi) < 0 {
				t.Fatalf("%s(%v): %v does not hold [%v, %v]", c.name, x, got, lo, hi)
			}
			if got.Width() > 1e-13*(1+got.Magnitude()) && !(c.name == "tan") {
				t.Fatalf("%s(%v): %v is wide", c.name, x, got)
			}
		}
	}
}

func compile(t *testing.T, vars []string, texts ...string) *Program {
	t.Helper()
	var exprs []ast.Expr
	for _, text := range texts {
		e, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", text, errs)
		}
		exprs = append(exprs, e)
	}
	p, err := Compile(exprs, vars, nil)
	if err != nil {
		t.Fatalf("%v: %v", texts, err)
	}
	return p
}

// The values and derivatives at the points of a box lie in what is computed for the box.
func TestProgramOverBoxes(t *testing.T) {
	r := rand.New(rand.NewSource(4))
	for _, text := range []string{
		"x^2*y - 3*x*y^2 + 1", "exp(-x^2-y^2)*(x+y)", "sin(x*y)+cos(x-y)", "(x-y)/(x^2+y^2+1)", "log(x^2+2)*atan(y)", "sqrt(x^2+y^2+1/10)",
		"abs(x-y)+abs(x)", "max(x, y^2) - min(x*y, 1)", "tanh(x)*sinh(y)", "(x^2+1)^(y/3)", "x^3*exp(y/2) + y^5", "piecewise(x^2, x<y, y^2)",
		"cosh(x)-x^4*y", "asin(x/10)*acos(y/10)", "(x^2+1)^(1/3)*(y^2+2)^(-3/2)", "2^x + 3^(x*y/4)", "atanh(x/5)+asinh(y)+acosh(x^2+2)",
	} {
		p := compile(t, []string{"x", "y"}, text)
		wide, thin := p.NewEvaluator(), p.NewEvaluator()
		for range 400 {
			box, at := make([]Interval, 2), make([]Interval, 2)
			x := make([]float64, 2)
			for k := range box {
				a, width := 4*r.Float64()-2, math.Ldexp(r.Float64(), -r.Intn(12))
				box[k] = Interval{Lo: a, Hi: a + width}
				x[k] = a + r.Float64()*width
				at[k] = Point(x[k])
			}
			over := wide.Evaluate(box, 2)[0]
			value := thin.Evaluate(at, 2)[0]
			if !over.Total || !value.Total {
				t.Fatalf("%s has a value everywhere, but it is not known over %v", text, box)
			}
			if Meet(value.Range, over.Range).IsEmpty() || value.Range.Width() > 1e-9 {
				t.Fatalf("%s over %v: %v does not hold %v, the value at %v", text, box, over.Range, value.Range, x)
			}
			if !value.Smooth {
				continue
			}
			for i := range box {
				if over.Lipschitz && Meet(value.Gradient[i], over.Gradient[i]).IsEmpty() {
					t.Fatalf("%s over %v: the derivative %d, %v, does not hold %v, that at %v", text, box, i, over.Gradient[i], value.Gradient[i], x)
				}
				for j := range box {
					if a, b := value.SecondDerivative(i, j), over.SecondDerivative(i, j); over.Smooth && Meet(a, b).IsEmpty() {
						t.Fatalf("%s over %v: the second derivative %d, %d, %v, does not hold %v, that at %v", text, box, i, j, b, a, x)
					}
				}
			}
			checkDerivatives(t, p, text, x)
		}
	}
}

// checkDerivatives compares the derivatives at a point with differences.
func checkDerivatives(t *testing.T, p *Program, text string, x []float64) {
	t.Helper()
	const h = 1e-4
	e := p.NewEvaluator()
	value := func(dx, dy float64) (Value, bool) {
		v := e.Evaluate([]Interval{Point(x[0] + dx), Point(x[1] + dy)}, 2)[0]
		v.Gradient = append([]Interval(nil), v.Gradient...)
		return v, v.Smooth
	}
	around := []Interval{{Lo: x[0] - h, Hi: x[0] + h}, {Lo: x[1] - h, Hi: x[1] + h}}
	if !e.Evaluate(around, 2)[0].Smooth {
		return
	}
	steps := [2][2]float64{{h, 0}, {0, h}}
	for i, d := range steps {
		right, _ := value(d[0], d[1])
		left, _ := value(-d[0], -d[1])
		middle := e.Evaluate([]Interval{Point(x[0]), Point(x[1])}, 2)[0]
		slope := (right.Range.Mid() - left.Range.Mid()) / (2 * h)
		if got := middle.Gradient[i].Mid(); math.Abs(got-slope) > 1e-4*(1+math.Abs(slope)) {
			t.Fatalf("%s at %v: the derivative %d is %v, and the difference gives %v", text, x, i, got, slope)
		}
		for j := range steps {
			second := (right.Gradient[j].Mid() - left.Gradient[j].Mid()) / (2 * h)
			if got := middle.SecondDerivative(i, j).Mid(); math.Abs(got-second) > 1e-3*(1+math.Abs(second)) {
				t.Fatalf("%s at %v: the second derivative %d, %d is %v, and the difference gives %v", text, x, i, j, got, second)
			}
		}
	}
}

func TestProgramKnowsWhereAFunctionIsDefined(t *testing.T) {
	for _, c := range []struct {
		text                                 string
		lo, hi                               float64
		empty                                bool
		total, continuous, lipschitz, smooth bool
	}{
		{"x^2", -1, 1, false, true, true, true, true},
		{"abs(x)", -1, 1, false, true, true, true, false},
		{"abs(x)", 1, 2, false, true, true, true, true},
		{"sqrt(x)", -1, 1, false, false, false, false, false},
		{"sqrt(x)", 0, 1, false, true, true, true, false},
		{"sqrt(x)", 1, 2, false, true, true, true, true},
		{"sqrt(x)", -2, -1, true, false, false, false, false},
		{"1/x", -1, 1, false, false, false, false, false},
		{"1/x", 1, 2, false, true, true, true, true},
		{"log(x)", 0, 1, false, false, false, false, false},
		{"log(x)", -2, -1, true, false, false, false, false},
		{"tan(x)", 1, 2, false, false, false, false, false},
		{"tan(x)", 2, 3, false, true, true, true, true},
		{"floor(x)", 0.5, 1.5, false, true, false, false, false},
		{"floor(x)", 0.25, 0.75, false, true, true, true, true},
		{"asin(x)", 0, 2, false, false, false, false, false},
		{"acosh(x)", 0, 0.5, true, false, false, false, false},
		{"piecewise(x, x<1, 2)", 0, 2, false, true, false, false, false},
		{"piecewise(x, x<1, 2)", 0, 0.5, false, true, true, true, true},
		// u^0 is 1 where u has a value, and has none elsewhere.
		{"log(x)^0", -2, -1, true, false, false, false, false},
		{"log(x)^0", -1, 1, false, false, false, false, false},
		{"log(x)^0", 1, 2, false, true, true, true, true},
		{"log(x)^(1-1)", -2, -1, true, false, false, false, false},
		{"(log(x)^2)^0", -2, -1, true, false, false, false, false},
		{"(log(x)^0)^2", -2, -1, true, false, false, false, false},
		{"(1/x)^0", -1, 1, false, false, false, false, false},
		{"1/sqrt(x)^0", -2, -1, true, false, false, false, false},
		{"0*log(x)", -2, -1, true, false, false, false, false},
		{"x^0", -1, 1, false, true, true, true, true},
		{"floor(x)^0", 0.5, 1.5, false, true, true, true, true},
		{"abs(x)^0", -1, 1, false, true, true, true, true},
		{"sqrt(x)^0", 0, 1, false, true, true, true, true},
	} {
		v := compile(t, []string{"x"}, c.text).NewEvaluator().Evaluate([]Interval{{Lo: c.lo, Hi: c.hi}}, 2)[0]
		if v.Range.IsEmpty() != c.empty || v.Total != c.total || v.Continuous != c.continuous || v.Lipschitz != c.lipschitz || v.Smooth != c.smooth {
			t.Errorf("%s on [%v, %v]: empty %v, total %v, continuous %v, Lipschitz %v, smooth %v; want %+v", c.text, c.lo, c.hi,
				v.Range.IsEmpty(), v.Total, v.Continuous, v.Lipschitz, v.Smooth, c)
		}
	}
}

// The power 0 is 1 with derivatives 0, also where those of its base have no bound.
func TestPowerZero(t *testing.T) {
	for _, text := range []string{"x^0", "sqrt(x)^0", "floor(x)^0", "(x*y+3)^0", "abs(y)^(2-2)"} {
		v := compile(t, []string{"x", "y"}, text).NewEvaluator().Evaluate([]Interval{{Lo: 0, Hi: 1}, {Lo: -1, Hi: 1}}, 2)[0]
		zero := Interval{}
		if v.Range != Point(1) || v.Gradient[0] != zero || v.Gradient[1] != zero {
			t.Errorf("%s: %v with the gradient %v", text, v.Range, v.Gradient)
		}
		for i := range 2 {
			for j := range 2 {
				if d := v.SecondDerivative(i, j); d != zero {
					t.Errorf("%s: the second derivative %v", text, d)
				}
			}
		}
	}
}

func TestCompileDeclines(t *testing.T) {
	for _, text := range []string{"x+a", "besselj(0,x)", "x+i"} {
		e, _ := parser.Parse(text)
		if _, err := Compile([]ast.Expr{e}, []string{"x"}, nil); err == nil {
			t.Errorf("%s was compiled", text)
		}
	}
}
