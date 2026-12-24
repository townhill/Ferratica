package f64eval

import (
	"math"
	"math/big"
	"math/rand"
	"testing"
)

// TestEvalWithErrorAgainstRationals: the error of rational expressions, some with much cancellation, is
// within the bound, and the bound is not absurdly large.
func TestEvalWithErrorAgainstRationals(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	r := func(v float64) *big.Rat { return new(big.Rat).SetFloat64(v) }
	op := func() *big.Rat { return new(big.Rat) }
	for _, tc := range []struct {
		expr  string
		exact func(x *big.Rat) *big.Rat
	}{
		{"(1+x)-1", func(x *big.Rat) *big.Rat { return x }},
		{"x^3-3*x^2+3*x-1", func(x *big.Rat) *big.Rat {
			d := op().Sub(x, r(1))
			return op().Mul(d, op().Mul(d, d))
		}},
		{"1/(x-1)-1/x", func(x *big.Rat) *big.Rat {
			return op().Sub(op().Inv(op().Sub(x, r(1))), op().Inv(x))
		}},
		{"max(x,1/3)*x", func(x *big.Rat) *big.Rat {
			if third := big.NewRat(1, 3); x.Cmp(third) < 0 {
				return third.Mul(third, x)
			}
			return op().Mul(x, x)
		}},
		{"piecewise(x/3, x < 1/2, x/7)", func(x *big.Rat) *big.Rat {
			if x.Cmp(big.NewRat(1, 2)) < 0 {
				return op().Mul(x, big.NewRat(1, 3))
			}
			return op().Mul(x, big.NewRat(1, 7))
		}},
	} {
		p, err := CompileString(tc.expr, []string{"x"})
		if err != nil {
			t.Fatal(err)
		}
		for range 500 {
			x := math.Ldexp(rng.Float64()+0.5, rng.Intn(20)-18)
			v, bound := p.EvalWithError([]float64{x}, []float64{0})
			if v != p.Eval([]float64{x}) {
				t.Fatalf("%s at %v: %v is not the value of Eval", tc.expr, x, v)
			}
			wrong, _ := op().Sub(r(v), tc.exact(r(x))).Float64()
			if math.Abs(wrong) > bound {
				t.Errorf("%s at %v: error %v above the bound %v", tc.expr, x, wrong, bound)
			}
			if bound > 1e-14*(1+math.Abs(v)+math.Abs(1/(x-1))*math.Abs(1/(x-1))+1/x) {
				t.Errorf("%s at %v: value %v, bound %v", tc.expr, x, v, bound)
			}
		}
	}
}

// TestEvalWithErrorOfFunctions uses other forms of the same value that do not cancel.
func TestEvalWithErrorOfFunctions(t *testing.T) {
	for _, tc := range []struct {
		expr string
		same func(x float64) float64
	}{
		{"exp(x)-1", math.Expm1},
		{"1-cos(x)", func(x float64) float64 { s := math.Sin(x / 2); return 2 * s * s }},
		{"log(1+x)", math.Log1p},
		{"sqrt(1+x)-1", func(x float64) float64 { return x / (math.Sqrt(1+x) + 1) }},
		{"2^x-1", func(x float64) float64 { return math.Expm1(x * math.Ln2) }},
	} {
		p, err := CompileString(tc.expr, []string{"x"})
		if err != nil {
			t.Fatal(err)
		}
		for x := 1e-12; x < 2; x *= 1.7 {
			v, bound := p.EvalWithError([]float64{x}, []float64{0})
			if want := tc.same(x); math.Abs(v-want) > bound+4*unitRoundoff*math.Abs(want) || bound > 2e-15*(1+math.Abs(v)) {
				t.Errorf("%s at %v: %v with the bound %v, but %v", tc.expr, x, v, bound, want)
			}
		}
	}
	// The error of an argument: 1e-10 in x changes exp(-3x) by 3e-10 exp(-3x).
	p, _ := CompileString("exp(-3*x)", []string{"x"})
	if v, bound := p.EvalWithError([]float64{2}, []float64{1e-10}); bound < 2.99e-10*v || bound > 3.1e-10*v {
		t.Errorf("value %v, bound %v", v, bound)
	}
	p, _ = CompileString("1/x+sqrt(x)", []string{"x"})
	if _, bound := p.EvalWithError([]float64{0}, []float64{1e-10}); !math.IsInf(bound, 1) {
		t.Errorf("1/x at 0: bound %v", bound)
	}
}
