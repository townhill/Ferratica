package polynomial

import (
	"context"
	"fmt"
	"math"
	"math/rand"
	"strings"
	"testing"
)

func edgeRanges(text string) []IntegrationRange {
	f := strings.Fields(text)
	var out []IntegrationRange
	for i := 0; i < len(f); i += 3 {
		out = append(out, IntegrationRange{f[i], f[i+1], f[i+2]})
	}
	return out
}

// TestNIntegrateEdges has integrands with a jump whose place depends on the outer variables. Each value
// is within its estimate of the exact one, and takes few evaluations.
func TestNIntegrateEdges(t *testing.T) {
	for _, c := range []struct {
		expr, ranges string
		want         float64
		evaluations  int
	}{
		{"piecewise(1, x < y, 0)", "x 0 1 y 0 1", 0.5, 2000},
		{"piecewise(1, x^2+y^2 < 1, 0)", "x -1 1 y -1 1", math.Pi, 5000},
		{"piecewise(1, x^2+y^2 < 1, 0)", "x -2 2 y -2 2", math.Pi, 5000},
		{"piecewise(1, x^2+y^2 < 1, 0)", "x 1 -1 y -1 1", -math.Pi, 5000},
		{"heaviside(y-x)", "x 0 1 y 0 1", 0.5, 2000},
		{"piecewise(1, abs(x)+abs(y) < 1, 0)", "x -1 1 y -1 1", 2, 10000},
		{"piecewise(1, x < y, 2, x > y)", "x 0 1 y 0 1", 1.5, 2000}, // no value on x = y
		{"piecewise(x, x < y and y < 1/2, y)", "x 0 1 y 0 1", 1.0/48 + 1.0/2 - 1.0/24, 10000},
		{"sign(x-y)*x", "x 0 1 y 0 1", 1.0 / 6, 2000},
		{"floor(3*x+y)", "x 0 1 y 0 1", 1.5, 5000},
		{"mod(x+y,1)", "x 0 1 y 0 1", 0.5, 2000},
		{"frac(x)*trunc(2*y)", "x 0 2 y 0 1", 0.5, 5000},
		{"round(x+y)", "x 0 1 y 0 1", 1, 5000},
		// 1 - 2*K_1(2). The edge x = 1/y goes to infinity.
		{"heaviside(1-x*y)*exp(-x-y)", "x 0 oo y 0 oo", 0.72026823636696, 1000000},
		{"heaviside(1-x*y)*exp(-x-y)", "x oo 0 y 0 oo", -0.72026823636696, 1000000},
		{"heaviside(x-y)*exp(-x^2-y^2)", "x -oo oo y -oo oo", math.Pi / 2, 200000},
		{"heaviside(sin(4*x*y)-1/3)", "x 0 3 y 0 3", 4.1107860902146, 100000},
		// More than two variables, and bounds with variables.
		{"piecewise(1, x^2+y^2+z^2 < 1, 0)", "x -1 1 y -1 1 z -1 1", 4 * math.Pi / 3, 200000},
		{"heaviside(y-x)*heaviside(z-y)", "x 0 1 y 0 1 z 0 1", 1.0 / 6, 100000},
		{"piecewise(1, x+y < 1, 0)", "x 0 y y 0 1", 0.25, 2000},
	} {
		res, err := NIntegrateRanges(context.Background(), c.expr, edgeRanges(c.ranges))
		if err != nil {
			t.Errorf("%s over %s: %v", c.expr, c.ranges, err)
			continue
		}
		if gap := math.Abs(res.Value - c.want); gap > res.ErrorEstimate+1e-11 || res.Evaluations > c.evaluations || res.Rough {
			t.Errorf("%s over %s = %v +- %.1g in %d evaluations, want %v", c.expr, c.ranges, res.Value, res.ErrorEstimate, res.Evaluations, c.want)
		}
	}
}

// Half planes at random: the integral of the condition over the unit square is the area of the polygon.
func TestNIntegrateEdgesRandomLines(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	for range 40 {
		a, b, c := rng.Intn(9)-4, rng.Intn(9)-4, rng.Intn(9)-4
		if a == 0 && b == 0 {
			continue
		}
		expr := fmt.Sprintf("piecewise(1, %d*x+%d*y < %d/3, 0)", a, b, c)
		res, err := NIntegrateRanges(context.Background(), expr, edgeRanges("x 0 1 y 0 1"))
		want := halfPlaneArea(float64(a), float64(b), float64(c)/3)
		if err != nil {
			// Every sample is 0: the command says so and gives no number.
			if want != 0 {
				t.Errorf("%s: %v", expr, err)
			}
			continue
		}
		if math.Abs(res.Value-want) > res.ErrorEstimate+1e-12 {
			t.Errorf("%s = %v +- %.1g, want %v", expr, res.Value, res.ErrorEstimate, want)
		}
	}
}

// halfPlaneArea is the area of the part of the unit square with a*x + b*y < c, by clipping.
func halfPlaneArea(a, b, c float64) float64 {
	square := [][2]float64{{0, 0}, {1, 0}, {1, 1}, {0, 1}}
	var out [][2]float64
	for i, p := range square {
		q := square[(i+1)%4]
		gp, gq := a*p[0]+b*p[1]-c, a*q[0]+b*q[1]-c
		if gp < 0 {
			out = append(out, p)
		}
		if gp < 0 != (gq < 0) {
			s := gp / (gp - gq)
			out = append(out, [2]float64{p[0] + s*(q[0]-p[0]), p[1] + s*(q[1]-p[1])})
		}
	}
	area := 0.0
	for i, p := range out {
		q := out[(i+1)%len(out)]
		area += (p[0]*q[1] - p[1]*q[0]) / 2
	}
	return math.Abs(area)
}

// A region without a value is no single point, and a pole at an edge is not a jump.
func TestNIntegrateEdgesDeclined(t *testing.T) {
	for _, c := range []struct{ expr, reason string }{
		{"piecewise(1, x < y)", "no case applies"},
		{"heaviside(x-y)/(x-y)", "diverges"},
	} {
		if res, err := NIntegrateRanges(context.Background(), c.expr, edgeRanges("x 0 1 y 0 1")); err == nil || !strings.Contains(err.Error(), c.reason) {
			t.Errorf("%s: %v, %v", c.expr, res, err)
		}
	}
}

// When the work is used up, the value comes with the estimate that was reached, and is marked.
func TestNIntegrateEdgesRough(t *testing.T) {
	const expr = "heaviside(y-x)*sin(1/(x+1/1000))"
	exact, err := NIntegrateRanges(context.Background(), expr, edgeRanges("x 0 1 y 0 1"))
	if err != nil || exact.Rough {
		t.Fatalf("%v, %v", exact, err)
	}
	p, _, err := newNIntegrateProblem(context.Background(), expr, edgeRanges("x 0 1 y 0 1"), 1e-10)
	if err != nil {
		t.Fatal(err)
	}
	p.work.Store(nintegrateEdgeWork - 3000000)
	res, err := p.result(true)
	if err != nil {
		t.Fatal(err)
	}
	if !res.Rough || res.ErrorEstimate <= exact.ErrorEstimate || math.Abs(res.Value-exact.Value) > res.ErrorEstimate {
		t.Errorf("rough %+v, exact %+v", res, exact)
	}
}

// The roots of a polynomial on a line are all found, however close, and those of a level function.
func TestPolynomialEdges(t *testing.T) {
	rng := rand.New(rand.NewSource(5))
	for range 200 {
		c := []float64{1}
		var roots []float64
		for range 1 + rng.Intn(5) {
			r := float64(rng.Intn(41)-20) / 8
			roots = append(roots, r)
			next := make([]float64, len(c)+1)
			for i, a := range c {
				next[i] -= r * a
				next[i+1] += a
			}
			c = next
		}
		count := map[float64]int{}
		for _, r := range roots {
			count[r]++
		}
		found := polynomialEdges(c, -3, 3, false)
		for r, n := range count {
			if n%2 == 0 {
				continue // the sign does not change there
			}
			near := false
			for _, x := range found {
				near = near || math.Abs(x-r) < 1e-4
			}
			if !near {
				t.Errorf("the root %v of %v is missing: %v", r, roots, found)
			}
		}
	}
	if got := polynomialEdges([]float64{0, 0, 1}, -2, 2, true); len(got) < 6 {
		t.Errorf("x^2 is an integer inside (-2, 2) at %v", got)
	}
}
