package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// Regression tests for the CLI correctness audit of 2026-12-19 (Ferratica-m4m55):
// definite integration across a jump of the primitive (jv44s), the derivative and limits of a
// power of an even power (jarcl), and series or Laurent data on the wrong branch (1u0k4). The
// division-by-zero and solver findings are in undefined_input_test.go and
// solve_inverse_trig_endpoints_test.go.

func TestDefiniteIntegralAcrossJumpOfPrimitive(t *testing.T) {
	exact := []struct{ expr, lower, upper, want string }{
		// |x - 1| and its spellings: the primitive is sign(x - 1)*(x^2/2 - x), which jumps at 1.
		{"sqrt((x-1)^2)", "0", "2", "1"},
		{"sqrt(x^2-2*x+1)", "0", "2", "1"},
		{"sqrt((x-1)^2)", "2", "0", "-1"},
		{"sqrt((x-1)^2)", "0", "3", "5/2"},
		{"sqrt((x-1)^2)", "0", "1", "1/2"},
		{"sqrt((x-1)^2)", "1", "2", "1/2"},
		{"sqrt((2*x-3)^2)", "0", "3", "9/2"},
		// Two jumps inside the interval, and a jump beside a smooth factor.
		{"sqrt((x-1)^2*(x-2)^2)", "0", "3", "11/6"},
		{"x*sqrt(x^2)", "-1", "2", "7/3"},
		// Controls: the primitive of sqrt(x^2) is continuous at 0 (a removable singularity).
		{"sqrt(x^2)", "-1", "1", "1"},
		{"sqrt(x^2)", "-2", "-1", "3/2"},
		{"sqrt((x-1)^2)", "2", "2", "0"},
		// Exact values of sin and cos at the bounds, not sin(pi)/(1 + cos(pi)).
		{"sin(x)", "0", "pi", "2"},
		{"sin(x)", "0", "2*pi", "0"},
		{"x*cos(x)", "0", "pi", "-2"},
		{"sin(3*x)", "0", "pi", "2/3"},
	}
	for _, tc := range exact {
		got, err := DefiniteIntegrateAliasString(tc.expr, "x", tc.lower, tc.upper)
		if err != nil {
			t.Errorf("int(%s, x, %s, %s): %v", tc.expr, tc.lower, tc.upper, err)
			continue
		}
		if strings.ReplaceAll(got, " ", "") != tc.want {
			t.Errorf("int(%s, x, %s, %s) = %q, want %q", tc.expr, tc.lower, tc.upper, got, tc.want)
		}
	}
	// A primitive through tan or a half-angle quotient is discontinuous somewhere on these
	// intervals and its jumps are not located: declined, never F(b) - F(a). The values in the
	// comments are the integrals; every one of these used to come out as 0 or as 0/0.
	declined := []struct{ expr, lower, upper string }{
		{"sqrt(cos(x)^2)", "0", "pi"},      // 2
		{"sqrt(1+cos(x))", "0", "2*pi"},    // 4*sqrt(2)
		{"sqrt(1+cos(x))", "pi", "2*pi"},   // 2*sqrt(2)
		{"sqrt(1+cos(x))", "2*pi", "4*pi"}, // 4*sqrt(2)
		{"sqrt(1+cos(x))", "0", "4*pi"},    // 8*sqrt(2)
		{"sqrt(1+cos(2*x))", "0", "pi"},    // 2*sqrt(2)
		{"sqrt(1-cos(x))", "0", "2*pi"},    // 4*sqrt(2)
		{"sqrt(2+2*cos(x))", "0", "2*pi"},  // 8
		{"sqrt(sin(x)^2)", "0", "2*pi"},    // 4
		{"sqrt((x^2-2)^2)", "0", "2"},      // jump at sqrt(2), not rational
		{"sqrt((x-1)^2)*sqrt(x^2)/x", "-1", "2"},
	}
	for _, tc := range declined {
		got, err := DefiniteIntegrateAliasString(tc.expr, "x", tc.lower, tc.upper)
		if err == nil {
			// An answer is acceptable only if it is right; none of these is expected today.
			t.Errorf("int(%s, x, %s, %s) = %q, want a declined integral", tc.expr, tc.lower, tc.upper, got)
		}
	}
}

func TestDefiniteRationalZerosOnInterval(t *testing.T) {
	cases := []struct {
		expr         string
		lower, upper string
		want         string
		ok           bool
	}{
		{"x-1", "0", "2", "1", true},
		{"2*x-3", "0", "3", "3/2", true},
		{"x", "-1", "1", "0", true},
		{"x^2*(x-1)", "-1", "1", "0 1", true},
		{"(x-1)*(x-2)*(x^2+1)", "0", "3", "1 2", true},
		{"x-5", "0", "2", "", true},
		{"x^2+1", "0", "2", "", true},
		{"x^2-2", "0", "2", "", false}, // sqrt(2) is in the interval and not rational
		{"(x-1)*(x^2-2)", "0", "2", "", false},
		{"sin(x)", "0", "2", "", false},
		{"3", "0", "2", "", true},
	}
	for _, tc := range cases {
		parsed, err := parseStandaloneExpr(tc.expr)
		if err != nil {
			t.Fatal(err)
		}
		lo, _ := parseStringAsRat(tc.lower)
		hi, _ := parseStringAsRat(tc.upper)
		zeros, ok := definiteRationalZerosOnInterval(parsed, "x", lo, hi)
		var texts []string
		for _, z := range zeros {
			texts = append(texts, z.RatString())
		}
		// The order of discovery is not specified; compare as sets.
		got := map[string]bool{}
		for _, s := range texts {
			got[s] = true
		}
		want := map[string]bool{}
		for _, s := range strings.Fields(tc.want) {
			want[s] = true
		}
		same := len(got) == len(want)
		for s := range want {
			same = same && got[s]
		}
		if ok != tc.ok || (ok && !same) {
			t.Errorf("zeros of %s on [%s, %s] = %v, %v; want %q, %v", tc.expr, tc.lower, tc.upper, texts, ok, tc.want, tc.ok)
		}
	}
}

func TestDerivativeOfPowerOfEvenPowerOnPrincipalBranch(t *testing.T) {
	// The derivative of (x^2)^(3/2) = |x|^3 is 3*x*|x|: -3 at x = -1, where 3*x^2 is 3.
	cases := []struct {
		expr string
		at   map[float64]float64
	}{
		{"(x^2)^(3/2)", map[float64]float64{-1: -3, 2: 12, -2: -12}},
		{"(x^2)^(5/2)", map[float64]float64{-1: -5, 1: 5}},
		{"((x-1)^2)^(3/2)", map[float64]float64{0: -3, 3: 12}},
		{"sqrt(x^2)", map[float64]float64{-3: -1, 3: 1}},
		{"sqrt(x^2)^3", map[float64]float64{-1: -3, 1: 3}},
		{"sqrt(1-sin(x)^2)", map[float64]float64{3: 0.1411200080598672}}, // |cos x|' = sin x for cos x < 0
		// Controls with no branch question.
		{"x^3", map[float64]float64{-1: 3, 2: 12}},
		{"sqrt(x^2+1)", map[float64]float64{0: 0}},
	}
	for _, tc := range cases {
		got, err := DifferentiateFunctionString(tc.expr, "x")
		if err != nil {
			t.Errorf("diff(%s): %v", tc.expr, err)
			continue
		}
		ev, err := NewAnswerEvaluator(got, "x")
		if err != nil {
			t.Errorf("diff(%s) = %q does not evaluate: %v", tc.expr, got, err)
			continue
		}
		for x, want := range tc.at {
			v := ev.Eval(map[string]complex128{"x": complex(x, 0)})
			if v.Err != "" {
				t.Errorf("diff(%s) = %q at x = %v: %s", tc.expr, got, x, v.Err)
				continue
			}
			re, _ := v.Re.Float64()
			im, _ := v.Im.Float64()
			if d := re - want; d > 1e-9 || d < -1e-9 || im > 1e-9 || im < -1e-9 {
				t.Errorf("diff(%s) = %q is %v%+vi at x = %v, want %v", tc.expr, got, re, im, x, want)
			}
		}
	}
}

func TestLimitOfPowerOfEvenPowerQuotient(t *testing.T) {
	cases := []struct{ expr, point, dir, want string }{
		{"(x^2)^(3/2)/x^3", "0", "-", "-1"},
		{"(x^2)^(3/2)/x^3", "0", "+", "1"},
		{"(x^2)^(3/2)/x^3", "0", "", limitDoesNotExist},
		{"(x^2)^(5/2)/x^5", "0", "-", "-1"},
		{"((x-1)^2)^(3/2)/(x-1)^3", "1", "-", "-1"},
		{"((x-1)^2)^(3/2)/(x-1)^3", "1", "+", "1"},
		{"x^3/(x^2)^(3/2)", "0", "-", "-1"},
		{"(x^2)^(-3/2)*x^3", "0", "-", "-1"},
		{"(x^2)^(3/2)/x^3", "2", "", "1"},
		{"(x^2)^(3/2)/x^3", "-2", "", "-1"},
		{"(x^2)^(3/2)/x^2", "0", "", "0"},
		// Controls.
		{"sqrt(x^2)/x", "0", "-", "-1"},
		{"sin(x)/x", "0", "", "1"},
		{"cos(x)", "pi", "", "-1"},
	}
	for _, tc := range cases {
		var got string
		var err error
		if tc.dir == "" {
			got, err = LimitString(tc.expr, "x", tc.point)
		} else {
			got, err = LimitString(tc.expr, "x", tc.point, tc.dir)
		}
		if err != nil || got != tc.want {
			t.Errorf("limit(%s, x, %s, %q) = %q, %v; want %q", tc.expr, tc.point, tc.dir, got, err, tc.want)
		}
	}
	// 0/sqrt(0) is not a value: sin(x)/sqrt(1 + cos(x)) tends to sqrt(2) on the left of pi, and
	// direct substitution answered 0. Declining is right; 0 is not.
	for _, tc := range []struct{ expr, point, dir string }{
		{"sin(x)/sqrt(1 + cos(x))", "pi", "-"},
		{"sin(x)/sqrt(1 + cos(x))", "pi", "+"},
		{"4*sin(x)/sqrt(2 + 2*cos(x))", "pi", "-"},
		{"cos(x)/sqrt(1 - sin(x))", "pi/2", "-"},
	} {
		if got, err := LimitString(tc.expr, "x", tc.point, tc.dir); err == nil && got == "0" {
			t.Errorf("limit(%s, x, %s, %s) = 0: the quotient is 0/0 at the point", tc.expr, tc.point, tc.dir)
		}
	}
}

func TestSeriesOnPrincipalBranch(t *testing.T) {
	exact := []struct{ expr, point, order, want string }{
		{"sqrt(x^2)", "-1", "3", "1 - (x + 1)"},
		{"sqrt(x^2)", "1", "3", "1 + (x - 1)"},
		{"(x^2)^(3/2)", "-1", "4", "1 - 3*(x + 1) + 3*(x + 1)^2 - (x + 1)^3"},
		// One-sided expansions that agree: sqrt(x^4) = x^2 on the reals.
		{"sqrt(x^4)", "0", "4", "x^2"},
		{"sqrt(x^2)^2", "0", "4", "x^2"},
		{"sqrt(cos(x)^2)", "0", "4", "1 - 1/2*x^2 + 1/24*x^4"},
		// Controls.
		{"sqrt(1+x)", "0", "3", "1 + 1/2*x - 1/8*x^2 + 1/16*x^3"},
		{"sin(x)/x", "0", "4", "1 - 1/6*x^2 + 1/120*x^4"},
	}
	for _, tc := range exact {
		for name, f := range map[string]func(string, string, string, string) (string, error){"SeriesString": SeriesString, "SeriesExprString": SeriesExprString} {
			got, err := f(tc.expr, "x", tc.point, tc.order)
			if err != nil || got != tc.want {
				t.Errorf("%s(%s, x, %s, %s) = %q, %v; want %q", name, tc.expr, tc.point, tc.order, got, err, tc.want)
			}
		}
	}
	// |x|-like functions have no two-sided Taylor series where the argument vanishes.
	for _, tc := range []struct{ expr, point string }{
		{"sqrt(x^2)", "0"}, {"sqrt((x-1)^2)", "1"}, {"sqrt((x+2)^2)", "-2"}, {"(x^2)^(3/2)", "0"},
		{"1/sqrt(x^2)", "0"}, {"x*sqrt(x^2)", "0"}, {"sqrt(x^2*(x+1))", "0"},
	} {
		for name, f := range map[string]func(string, string, string, string) (string, error){"SeriesString": SeriesString, "SeriesExprString": SeriesExprString} {
			if got, err := f(tc.expr, "x", tc.point, "4"); !errors.Is(err, ErrSeriesBranchDeclined) {
				t.Errorf("%s(%s, x, %s, 4) = %q, %v; want ErrSeriesBranchDeclined", name, tc.expr, tc.point, got, err)
			}
		}
	}
}

func TestLaurentDataOfMultivaluedRadicalIsDeclined(t *testing.T) {
	// 1/sqrt(z^2) is 1/z on the positive real axis and -1/z on the negative one: no Laurent
	// expansion on a punctured disk, so no residue and no pole order.
	for _, tc := range []struct{ expr, point string }{{"1/sqrt(z^2)", "0"}, {"1/sqrt((z-1)^2)", "1"}, {"1/(z^2)^(3/2)", "0"}} {
		if got, err := LaurentSeriesString(tc.expr, "z", tc.point, "2", "2"); !errors.Is(err, ErrSeriesBranchDeclined) {
			t.Errorf("laurent_series(%s) = %q, %v", tc.expr, got, err)
		}
		if got, err := ResidueString(tc.expr, "z", tc.point); !errors.Is(err, ErrSeriesBranchDeclined) {
			t.Errorf("residue(%s) = %q, %v", tc.expr, got, err)
		}
		if got, err := PoleOrderString(tc.expr, "z", tc.point); !errors.Is(err, ErrSeriesBranchDeclined) {
			t.Errorf("pole_order(%s) = %q, %v", tc.expr, got, err)
		}
	}
	for _, tc := range []struct{ expr, point, want string }{
		{"1/z", "0", "1"}, {"exp(z)/(z-1)^3", "1", "(1/2)*exp(1)"}, {"1/(z^2+1)", "0", "0"},
	} {
		if got, err := ResidueString(tc.expr, "z", tc.point); err != nil || got != tc.want {
			t.Errorf("residue(%s, z, %s) = %q, %v; want %q", tc.expr, tc.point, got, err, tc.want)
		}
	}
}

func TestSimplifyReadsExactCircularValues(t *testing.T) {
	// 1 + cos(pi) was printed as 2/((sin(pi)/(1 + cos(pi)))^2 + 1), which has no value.
	for expr, want := range map[string]string{
		"1+cos(pi)": "0", "cos(pi)": "-1", "sin(pi/2)+cos(3*pi)": "0", "cos(2*pi)": "1",
		"sin(-pi/2)": "-1", "sin(5*pi/2)": "1", "sin(3*pi/2)": "-1", "cos(-3*pi)": "-1",
	} {
		if got, err := SimplifyStringWithRenderMode(expr, "x", OutputSyntaxText); err != nil || got != want {
			t.Errorf("simplify(%s) = %q, %v; want %q", expr, got, err, want)
		}
	}
}
