package f64eval

import (
	"math"
	"testing"
)

func TestCases(t *testing.T) {
	nan := math.NaN()
	for _, tc := range []struct {
		expr string
		x    []float64
		want []float64
	}{
		{"piecewise(x^2,x<0,1-x,0<x<3)", []float64{-2, 0, 1, 3}, []float64{4, nan, 0, nan}},
		{"piecewise(1,x>1,2,x>0,3)", []float64{2, 1, 0}, []float64{1, 2, 3}},
		{"piecewise(sqrt(x),x>=0,0)", []float64{4, -4}, []float64{2, 0}}, // the other case has no value
		{"piecewise(1/x,x!=0,7)", []float64{2, 0}, []float64{0.5, 7}},
		{"piecewise(1,sqrt(x)>1,2)", []float64{4, 0.5, -1}, []float64{1, 2, nan}},
		{"piecewise(1,1/x>0,2)", []float64{1, 0}, []float64{1, nan}},
		{"piecewise(1,x<0 or sqrt(x)>1,2)", []float64{-1, 4, 0}, []float64{1, 1, 2}}, // decided by one part
		{"piecewise(1,x>0 and sqrt(x)>1,2)", []float64{-1, 4}, []float64{2, 1}},
		{"piecewise(1,x=2,x)", []float64{2, 3}, []float64{1, 3}},
		{"piecewise(1,2>1,x)+piecewise(5,2<1,6)", []float64{0}, []float64{7}},
		{"2*piecewise(1,2<1)", []float64{0}, []float64{nan}},
		{"max(x,1,3-x)", []float64{0, 5}, []float64{3, 5}},
		{"min(x,1,3-x)", []float64{0, 5}, []float64{0, -2}},
		{"max(x)", []float64{4}, []float64{4}},
		{"max(sqrt(x),1/0)", []float64{-1}, []float64{nan}},
		{"sign(x)", []float64{-2, 0, 3}, []float64{-1, 0, 1}},
		{"heaviside(x)", []float64{-2, 0, 3}, []float64{0, nan, 1}},
		{"floor(x)+ceiling(x)", []float64{-1.5, 2}, []float64{-3, 4}},
	} {
		p, err := CompileString(tc.expr, []string{"x"})
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		for i, x := range tc.x {
			got := p.Eval([]float64{x})
			if got != tc.want[i] && !(math.IsNaN(got) && math.IsNaN(tc.want[i])) {
				t.Errorf("%s at %v: %v, want %v", tc.expr, x, got, tc.want[i])
			}
		}
	}
}

// TestCasesFold: decided cases leave one constant, and a NaN argument stays one through the steps.
func TestCasesFold(t *testing.T) {
	p, err := CompileString("piecewise(max(1,2),3>2 and 1!=2,5)", []string{"x"})
	if err != nil || p.Len() != 1 || p.Eval([]float64{0}) != 2 {
		t.Errorf("not folded: %v %+v", err, p)
	}
	for _, f := range []string{"sign", "heaviside", "floor", "ceil"} {
		p, err := CompileString(f+"(sqrt(x))", []string{"x"})
		if err != nil || !math.IsNaN(p.Eval([]float64{-1})) {
			t.Errorf("%s of NaN: %v", f, err)
		}
	}
}
