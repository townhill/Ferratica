package polynomial

import (
	"math"
	"testing"
)

func TestSurdFieldArithmetic(t *testing.T) {
	for _, c := range []struct {
		expr string
		want float64
		text string // "" when only the value is checked
	}{
		{"sqrt(3+2*sqrt(2))", 1 + math.Sqrt2, ""}, // a square in Q(sqrt(2))
		{"sqrt(8)-2*sqrt(2)", 0, "0"},
		{"sqrt((sqrt(5)+1)/2)*sqrt((sqrt(5)-1)/2)", 1, "1"},
		{"1/(sqrt(2)+sqrt(3))-sqrt(3)+sqrt(2)", 0, "0"},
		{"sqrt((sqrt(5)+1)/2)", math.Sqrt((math.Sqrt(5) + 1) / 2), ""},
		{"2^(1/4)*2^(3/4)", 2, "2"},
	} {
		e, err := parseStandaloneExpr(c.expr)
		if err != nil {
			t.Fatal(err)
		}
		f := &surdField{}
		a, err := f.read(e)
		if err != nil {
			t.Errorf("%s: %v", c.expr, err)
			continue
		}
		if got, _ := f.value(a).Float64(); math.Abs(got-c.want) > 1e-14 {
			t.Errorf("%s: value %v, want %v", c.expr, got, c.want)
		}
		text := f.text(a)
		if got := realValueAt(t, text, "x", 0); math.Abs(got-c.want) > 1e-12 || c.text != "" && text != c.text {
			t.Errorf("%s: %q = %v, want %q = %v", c.expr, text, got, c.text, c.want)
		}
		if a.isZero() != (c.want == 0) {
			t.Errorf("%s: isZero %v", c.expr, a.isZero())
		}
	}
	for _, expr := range []string{"sqrt(-2)", "pi", "2^(1/3)", "x"} {
		e, _ := parseStandaloneExpr(expr)
		if a, err := (&surdField{}).read(e); err == nil {
			t.Errorf("%s was read as %v", expr, a)
		}
	}
}

// Systems whose frequencies are nested square roots. The solutions of the first two have the products
// of a hyperbolic and a circular function, the third one of each.
func TestDSolveSystemsWithNestedRoots(t *testing.T) {
	conditions := []string{"x(0)=1", "x'(0)=0", "y(0)=0", "y'(0)=0"}
	for _, c := range []struct {
		equations [2]string
		want      func(t float64) (x, y float64)
	}{
		{[2]string{"x''=3*x-2*y", "y''=4*x-y"}, func(t float64) (float64, float64) {
			p, q := math.Sqrt((math.Sqrt(5)+1)/2), math.Sqrt((math.Sqrt(5)-1)/2)
			return math.Cosh(p*t)*math.Cos(q*t) + math.Sinh(p*t)*math.Sin(q*t), 2 * math.Sinh(p*t) * math.Sin(q*t)
		}},
		{[2]string{"x''=2*x-y", "y''=x+y"}, func(t float64) (float64, float64) {
			r := math.Sqrt(3)
			p, q := math.Sqrt((r+1.5)/2), math.Sqrt((r-1.5)/2)
			return math.Cosh(p*t)*math.Cos(q*t) + math.Sinh(p*t)*math.Sin(q*t)/r, 2 / r * math.Sinh(p*t) * math.Sin(q*t)
		}},
		{[2]string{"x''=x+y", "y''=x-y"}, func(t float64) (float64, float64) {
			w, r := math.Pow(2, 0.25), math.Sqrt2
			return (2+r)/4*math.Cosh(w*t) + (2-r)/4*math.Cos(w*t), r / 4 * (math.Cosh(w*t) - math.Cos(w*t))
		}},
	} {
		res, err := DSolveLinearSystemString(c.equations[:], []string{"x", "y"}, "t", conditions)
		if err != nil || len(res.Solutions) != 2 {
			t.Errorf("%v: %v %+v", c.equations, err, res)
			continue
		}
		for _, at := range []float64{0, 0.4, 1.3, 2.9} {
			x, y := c.want(at)
			for i, want := range []float64{x, y} {
				if got := realValueAt(t, res.Solutions[i], "t", at); math.Abs(got-want) > 1e-9*(1+math.Abs(want)) {
					t.Errorf("%v: %s is %v at %v, want %v", c.equations, res.Solutions[i], got, at, want)
				}
			}
		}
	}
}
