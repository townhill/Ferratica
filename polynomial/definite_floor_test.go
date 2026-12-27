package polynomial

import (
	"math"
	"strconv"
	"testing"
)

func TestDefiniteStepFunctions(t *testing.T) {
	for _, c := range []struct{ expr, lower, upper, want string }{
		{"floor(x)", "0", "2", "1"}, // as before
		{"ceiling(x)", "0", "2", "3"},
		{"ceil(x)", "0", "2", "3"},
		{"round(x)", "0", "2", "2"},
		{"trunc(x)", "0", "2", "1"},
		{"frac(x)", "0", "2", "1"},
		{"mod(x, 2)", "0", "5", "9/2"},
		{"ceiling(x)", "2", "0", "-3"},
		{"a*ceiling(x)", "0", "2", "3*a"},
		{"round(x)", "0", "pi", "3*pi - 9/2"},
		{"ceiling(x)/x", "0", "1", "oo"},
		{"mod(x, pi)", "0", "7", "3*pi^2 + 49/2 - 14*pi"},
	} {
		got, err := DefiniteIntegrateReport(c.expr, "x", c.lower, c.upper)
		if err != nil || got.Value != c.want {
			t.Errorf("%s from %s to %s: %+v, %v, want %s", c.expr, c.lower, c.upper, got, err, c.want)
		}
	}
}

func TestDefiniteStepFunctionsDeclined(t *testing.T) {
	for _, expr := range []string{"ceiling(x^2)", "round(sin(x))", "ceiling(ceiling(x)/2)", "mod(5, x)", "mod(x, 0)"} {
		if got, err := DefiniteIntegrateReport(expr, "x", "0", "3"); err == nil {
			t.Errorf("%s: %+v", expr, got)
		}
	}
}

// Each function times each factor, against the midpoint rule on panels that have the jumps at their ends.
func TestDefiniteStepFunctionsAgainstSums(t *testing.T) {
	steps := []struct {
		text string
		f    func(float64) float64
	}{
		{"ceiling(x)", math.Ceil},
		{"round(x)", math.RoundToEven},
		{"trunc(x)", math.Trunc},
		{"frac(x)", func(x float64) float64 { return x - math.Trunc(x) }},
		{"mod(x, 3/2)", func(x float64) float64 { return x - 1.5*math.Floor(x/1.5) }},
		{"ceiling(1/2 - 2*x)", func(x float64) float64 { return math.Ceil(0.5 - 2*x) }},
		{"round(abs(x))", func(x float64) float64 { return math.RoundToEven(math.Abs(x)) }},
	}
	factors := []struct {
		text string
		f    func(float64) float64
	}{
		{"1", func(float64) float64 { return 1 }},
		{"x", func(x float64) float64 { return x }},
		{"exp(x)", math.Exp},
		{"sin(x)", math.Sin},
	}
	for _, step := range steps {
		for _, factor := range factors {
			for _, bounds := range [][2]float64{{0, 2}, {-2.5, 1.5}, {-3, -1}, {0.25, 0.375}, {1.75, 0}} {
				panels := int(math.Abs(bounds[1]-bounds[0]) * (1 << 13))
				h, sum := (bounds[1]-bounds[0])/float64(panels), 0.0
				for k := range panels {
					x := bounds[0] + (float64(k)+0.5)*h
					sum += step.f(x) * factor.f(x) * h
				}
				expr := factor.text + "*" + step.text
				_, value := definiteReportValue(t, expr, strconv.FormatFloat(bounds[0], 'f', -1, 64), strconv.FormatFloat(bounds[1], 'f', -1, 64))
				if math.Abs(value-sum) > 1e-7*(1+math.Abs(sum)) {
					t.Errorf("%s from %v to %v: %v, want %v", expr, bounds[0], bounds[1], value, sum)
				}
			}
		}
	}
}

func TestStepsAsFloor(t *testing.T) {
	for expr, want := range map[string]string{
		"ceiling(x)":        "(-1)*floor((-1)*x)",
		"round(2*x-1)":      "floor(2*x - 1 + 1/2)",
		"mod(x, a)":         "x - a*floor(x/a)",
		"trunc(x)":          "sign(x)*floor(abs(x))",
		"floor(x)":          "",
		"ceiling(a)":        "", // a constant
		"mod(5, x)":         "",
		"round(a*x)":        "", // a may be 0
		"round(floor(x)/2)": "", // 1/2 for 1 < x < 2, where the even neighbour is 0
	} {
		got, ok := stepsAsFloor(mustParse(t, expr), "x")
		if ok != (want != "") || ok && formatExpr(got) != want {
			t.Errorf("%s: %s, %v, want %q", expr, formatExpr(got), ok, want)
		}
	}
	if report, err := DefiniteIntegrateReport("round(floor(x)/2)", "x", "0", "2"); err == nil && report.Value != "0" {
		t.Errorf("round(floor(x)/2): %s", report.Value)
	}
}
