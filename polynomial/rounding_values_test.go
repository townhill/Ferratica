package polynomial

import (
	"math"
	"math/big"
	"math/rand"
	"testing"
)

func TestRoundingValuesExact(t *testing.T) {
	for in, want := range map[string]string{
		"round(5/2)": "2", "round(7/2)": "4", "round(-5/2)": "-2", "round(-1/2)": "0", "round(pi)": "3",
		"round(2.4)": "2", "round(sqrt(2)+3)": "4", "round(3)": "3",
		"trunc(5/2)": "2", "trunc(-5/2)": "-2", "trunc(-pi)": "-3", "trunc(0)": "0", "trunc(-3)": "-3",
		"frac(5/2)": "1/2", "frac(-5/2)": "-1/2", "frac(pi)": "pi-3", "frac(4)": "0",
		"mod(7,3)": "1", "mod(-7,3)": "2", "mod(7,-3)": "-2", "mod(-7,-3)": "-1", "mod(6,3)": "0",
		"mod(-1/2,1/3)": "1/6", "mod(pi,2)": "pi-2", "mod(10,pi)": "10-3*pi",
		"mod(5,0)":               "mod(5, 0)", // it has no value
		"round(x)":               "round(x)",
		"mod(x,3)":               "mod(x, 3)",
		"round(3/2)+frac(1/4)*8": "4",
	} {
		if got, err := SimplifyExactString(in); err != nil || got != want {
			t.Errorf("simplify %s: %s (%v), want %s", in, got, err, want)
		}
	}
}

// TestRoundingValuesAgree compares evalf with the exact values, at halves, integers and random fractions.
func TestRoundingValuesAgree(t *testing.T) {
	random := rand.New(rand.NewSource(1))
	points := []*big.Rat{new(big.Rat), big.NewRat(1, 2), big.NewRat(-1, 2), big.NewRat(3, 2), big.NewRat(-3, 2), big.NewRat(5, 2), big.NewRat(-7, 1), big.NewRat(6, 1)}
	for range 60 {
		points = append(points, big.NewRat(random.Int63n(4001)-2000, 128))
	}
	for _, f := range []string{"round(x)", "trunc(x)", "frac(x)", "mod(x,3)", "mod(x,-3)", "mod(x,3/4)", "abs(x)*round(x)-trunc(2*x)", "piecewise(round(x),x<1,frac(x))"} {
		ev, err := NewAnswerEvaluator(f, "x")
		if err != nil {
			t.Fatal(err)
		}
		ev.EvaluateSteps()
		for _, q := range points {
			x, _ := q.Float64()
			exact := numberIn(t, subsAt(t, f, q.RatString()))
			v := ev.Eval(map[string]complex128{"x": complex(x, 0)})
			if v.Err != "" {
				t.Errorf("%s at %v: %s", f, x, v.Err)
			} else if got, _ := v.Re.Float64(); got != exact || math.IsNaN(got) {
				t.Errorf("%s at %v: %v, want %v", f, x, got, exact)
			}
		}
	}
	for _, tc := range []struct {
		f string
		x complex128
	}{{"round(x)", 1i}, {"mod(x,0)", 1}, {"mod(x,i)", 1}} {
		ev, _ := NewAnswerEvaluator(tc.f, "x")
		ev.EvaluateSteps()
		if v := ev.Eval(map[string]complex128{"x": tc.x}); v.Err == "" {
			t.Errorf("%s at %v: %v, want no value", tc.f, tc.x, v.Re)
		}
	}
}

func TestRoundingNumericIntegral(t *testing.T) {
	for f, want := range map[string]float64{"round(x)": 4.5, "trunc(x)": 3, "mod(x,2)": 2.5, "frac(x)": 1.5} {
		if got, err := NIntegrateString(f, "x", "0", "3"); err != nil || math.Abs(got.Value-want) > 1e-10 {
			t.Errorf("%s: %+v (%v), want %v", f, got, err, want)
		}
	}
}
