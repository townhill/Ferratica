package polynomial

import (
	"errors"
	"math"
	"slices"
	"testing"

	"ferratica/internal/f64eval"
)

func TestStepLimits(t *testing.T) {
	for _, tc := range []struct{ expr, point, dir, want string }{
		{"floor(x)", "2", "", limitDoesNotExist}, {"floor(x)", "2", "left", "1"}, {"floor(x)", "2", "right", "2"},
		{"floor(x)", "1/2", "", "0"}, {"floor(x)", "pi", "", "3"},
		{"ceiling(x)", "2", "", limitDoesNotExist}, {"ceiling(x)", "2", "left", "2"}, {"ceiling(x)", "2", "right", "3"}, {"ceiling(x)", "1/2", "", "1"},
		{"round(x)", "5/2", "", limitDoesNotExist}, {"round(x)", "5/2", "left", "2"}, {"round(x)", "5/2", "right", "3"}, {"round(x)", "2", "", "2"},
		{"round(5/2+0*x)", "0", "", "2"}, // constantly at a half
		{"trunc(x)", "0", "", "0"}, {"trunc(x)", "2", "left", "1"}, {"trunc(x)", "2", "right", "2"},
		{"trunc(x)", "-2", "left", "-2"}, {"trunc(x)", "-2", "right", "-1"},
		{"frac(x)", "1", "left", "1"}, {"frac(x)", "1", "right", "0"}, {"mod(x,3)", "3", "left", "3"}, {"mod(x,3)", "3", "right", "0"}, {"mod(x,3)", "4", "", "1"},
		{"floor(x^2)", "0", "", "0"}, {"floor(-x^2)", "0", "", "-1"}, {"x*floor(x)", "0", "", "0"},
		{"floor(1/x)", "oo", "", "0"}, {"floor(-1/x)", "oo", "", "-1"}, {"floor(x)", "oo", "", limitPositiveInfinity}, {"ceiling(x)", "-oo", "", limitNegativeInfinity},
		{"floor(x)+ceiling(-x)", "1", "", "0"}, {"piecewise(floor(x), x<1, 0)", "1", "", "0"}, {"floor(cos(x))", "0", "", "0"},
		{"floor(1/x)", "0", "", limitDoesNotExist}, {"floor(1/x)", "0", "right", limitPositiveInfinity},
	} {
		if got, err := LimitString(tc.expr, "x", tc.point, tc.dir); err != nil || got != tc.want {
			t.Errorf("limit of %s at %s %s: %s (%v), want %s", tc.expr, tc.point, tc.dir, got, err, tc.want)
		}
	}
	for _, tc := range [][2]string{{"floor(x)", "a"}, {"x*floor(1/x)", "0"}, {"floor(x)/x", "oo"}} {
		if got, err := LimitString(tc[0], "x", tc[1]); err == nil {
			t.Errorf("limit of %s at %s: %s, want a refusal", tc[0], tc[1], got)
		}
	}
}

// TestStepLimitsAgreeWithValues compares the one-sided limits with values next to the point.
func TestStepLimitsAgreeWithValues(t *testing.T) {
	for _, expr := range []string{"floor(x)", "ceil(x)", "floor(2*x)-x", "floor(x^2-x)", "ceil(sin(x))", "floor(3-x)*x"} {
		program, err := f64eval.CompileString(expr, []string{"x"})
		if err != nil {
			t.Fatal(err)
		}
		for _, p := range []string{"-2", "-1", "-1/2", "0", "1/3", "1", "3/2", "2"} {
			x := numberIn(t, p)
			for dir, near := range map[string]float64{"left": x - 1e-7, "right": x + 1e-7} {
				got, err := LimitString(expr, "x", p, dir)
				if err != nil {
					t.Errorf("limit of %s at %s from the %s: %v", expr, p, dir, err)
				} else if want := program.Eval([]float64{near}); math.Abs(numberIn(t, got)-want) > 1e-5 {
					t.Errorf("limit of %s at %s from the %s: %s, but the value next to it is %v", expr, p, dir, got, want)
				}
			}
		}
	}
}

// TestLimitsPrincipalBranch: to the left of 0, log(x) is log(-x) + i*pi and sqrt(x) is i*sqrt(-x).
func TestLimitsPrincipalBranch(t *testing.T) {
	for expr, point := range map[string]string{
		"x*log(x)": "0", "sqrt(x)*log(x)": "0", "x^2*log(x)": "0", "(x-1)*log(x-1)": "1", "x*log(3*x)": "0",
	} {
		for _, dir := range []string{"", "left", "right"} {
			if got, err := LimitString(expr, "x", point, dir); err != nil || got != "0" {
				t.Errorf("limit of %s at %s %s: %s (%v), want 0", expr, point, dir, got, err)
			}
		}
	}
	for _, expr := range []string{"log(x)", "log(x)/x", "a*log(x)"} { // unbounded
		if got, err := LimitString(expr, "x", "0"); err == nil {
			t.Errorf("limit of %s at 0: %s, want a refusal", expr, got)
		}
	}
}

func TestStepDerivatives(t *testing.T) {
	for _, tc := range []struct {
		expr, want string
		excluded   []string
	}{
		{"floor(x)", "0", []string{"floor(x) = x"}},
		{"ceiling(2*x)", "0", []string{"ceiling(2*x) = 2*x"}},
		{"round(x)", "0", []string{"floor(x) = x-1/2"}},
		{"trunc(x)", "0", []string{"trunc(x) = x and x != 0"}},
		{"mod(x,3)", "1", []string{"mod(x, 3) = 0"}},
		{"frac(x)", "1", []string{"frac(x) = 0 and x != 0"}},
		{"x*floor(x)", "floor(x)", []string{"floor(x) = x"}},
		{"floor(a)*x", "floor(a)", nil},
		{"piecewise(floor(x),x<1/2,x^2)", "piecewise(0, x < 1/2, 2*x, x > 1/2)", []string{"floor(x) = x", "x = 1/2"}},
		{"floor(x+floor(x))", "0", []string{"floor(x) = x", "floor(x+floor(x)) = x+floor(x)"}},
	} {
		got, err := DiffPartialString(tc.expr, []string{"x"})
		if err != nil || got.Text != tc.want || !slices.Equal(got.Excluded, tc.excluded) {
			t.Errorf("diff %s: %s, excluded %q (%v); want %s, excluded %q", tc.expr, got.Text, got.Excluded, err, tc.want, tc.excluded)
		}
	}
	if got, err := DiffPartialString("floor(heaviside(x))", []string{"x"}); err == nil {
		t.Errorf("a jump inside floor: %+v, want a refusal", got)
	}
}

func TestStepIntegralDeclined(t *testing.T) {
	for _, f := range []string{"floor(x)", "x*ceiling(x)", "round(x)", "trunc(x)", "mod(x,3)"} {
		if got, err := IntegrateString(f, "x"); !errors.Is(err, ErrFunctionNotIntegrated) {
			t.Errorf("integrate %s: %s (%v), want ErrFunctionNotIntegrated", f, got, err)
		}
	}
}
