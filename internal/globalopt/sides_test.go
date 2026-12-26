package globalopt

import (
	"math"
	"testing"
)

func TestInward(t *testing.T) {
	for _, c := range []struct {
		rows  [][]float64
		by    []float64
		equal []bool
		want  []float64 // nil when there is no such direction
	}{
		{[][]float64{{1, 0}, {0, 1}}, []float64{1, 2}, []bool{false, false}, []float64{1, 2}},
		{[][]float64{{1, 0}, {1, 1}}, []float64{1, 0.5}, []bool{false, false}, []float64{1, 0}},
		{[][]float64{{1, 0}, {1, 1}}, []float64{1, 0}, []bool{false, true}, []float64{1, -1}},
		{[][]float64{{0, 1}, {1, -1e4}}, []float64{1, 1}, []bool{false, false}, []float64{10001, 1}}, // a sharp angle
		{[][]float64{{1, 0}, {-1, 0}}, []float64{1, 1}, []bool{false, false}, nil},
		{[][]float64{{1, 0}, {1, -2}, {-3, 1}}, []float64{1, 1, 0}, []bool{false, false, false}, nil},
		{[][]float64{{0, 0}}, []float64{1}, []bool{false}, nil},
	} {
		d, weights := inward(c.rows, c.by, c.equal, 2)
		if c.want == nil {
			if d != nil {
				t.Errorf("%v: %v, want none", c.rows, d)
				continue
			}
			sum, by := make([]float64, 2), 0.0
			for j, w := range weights {
				subtractScaled(sum, c.rows[j], -w)
				by += w * c.by[j]
				if w < 0 && !c.equal[j] {
					t.Errorf("%v: weights %v", c.rows, weights)
				}
			}
			if math.Hypot(sum[0], sum[1]) > 1e-12 || math.Abs(by-1) > 1e-12 {
				t.Errorf("%v: the weights %v give %v and %v, want 0 and 1", c.rows, weights, sum, by)
			}
			continue
		}
		if d == nil || math.Hypot(d[0]-c.want[0], d[1]-c.want[1]) > 1e-6*math.Hypot(c.want[0], c.want[1]) {
			t.Errorf("%v: %v, want %v", c.rows, d, c.want)
		}
	}
}
