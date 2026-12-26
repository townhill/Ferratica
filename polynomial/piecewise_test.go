package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"
	"testing"

	"ferratica/internal/f64eval"
)

// The function of section 3.2 of the textbook the feature was asked for with.
const bookCases = "piecewise(x^2+x, x<0, 1-x, 0<x<3, 2*x^2-15*x+25, 3<=x<=5, 15-2*x, x>5)"

// caseFunctions are functions of x whose cases change at points that are found exactly.
var caseFunctions = []string{
	bookCases,
	"piecewise(-x, x<0, x)",
	"piecewise(x, x>0)",
	"piecewise(x^2, x<=1, 2*x-1)",
	"piecewise(1, x^2<2, x)",
	"piecewise(1, x>1, 2, x>0, 3)",
	"piecewise(sin(x), x<0 or x>2, exp(x))",
	"piecewise(1, x>-1 and x<1, 0)*x+1",
	"piecewise(piecewise(1, x>1, 2), x>0, piecewise(3, x<-1, 4))",
	"piecewise(7, x=1, x)",
	"piecewise(x, x!=1, 5)",
	"piecewise(x+1, 2*x+3>=sqrt(2), -x)",
	"max(x, 0)", "min(x^2, 1, x+1)", "max(x, 1-x)+heaviside(x-1)",
	"abs(x)*piecewise(1, x<1, 2)",
	"abs(x)+max(x, 1)", "x*max(x, abs(x-3))", "min(x, 0)*sin(x)", "heaviside(x)*sign(x-2)",
}

func subsAt(t *testing.T, expr, x string) string {
	t.Helper()
	got, err := SubsArithmeticString(expr, map[string]string{"x": x})
	if err != nil {
		t.Fatalf("subs %s at x = %s: %v", expr, x, err)
	}
	return got
}

// numberIn is the value of a text without variables, NaN for "undefined".
func numberIn(t *testing.T, text string) float64 {
	t.Helper()
	if text == UndefinedText {
		return math.NaN()
	}
	p, err := f64eval.CompileString(text, nil)
	if err != nil {
		t.Fatalf("%q is not a number: %v", text, err)
	}
	return p.Eval(nil)
}

// definiteValue is the value defint prints.
func definiteValue(expr, variable, a, b string) (string, error) {
	report, err := DefiniteIntegrateReport(expr, variable, a, b)
	if err != nil {
		return "", err
	}
	return report.Value, nil
}

func near(a, b, tolerance float64) bool {
	return math.IsNaN(a) && math.IsNaN(b) || math.Abs(a-b) <= tolerance*math.Max(1, math.Abs(b))
}

func TestCasesSubstitute(t *testing.T) {
	for _, tc := range []struct{ expr, x, want string }{
		{bookCases, "-1", "0"}, {bookCases, "4", "-3"}, {bookCases, "6", "3"}, {bookCases, "0", "undefined"},
		{bookCases, "3", "-2"}, {bookCases, "5", "0"},
		{"piecewise(x^2,x<0,x)", "2", "2"},
		{"piecewise(x^2,x<0,x)", "a+1", "piecewise((a+1)^2, a+1 < 0, a+1)"},
		{"piecewise(1,x>3,2)", "pi", "1"},
		{"piecewise(1,x>3,2)", "e", "2"},
		{"piecewise(1,x=2,3)", "sqrt(4)", "1"},
		{"piecewise(1,x<2<3,3)", "1", "1"},
		{"piecewise(1/x,x!=0,0)", "0", "0"},        // the case that does not apply is not evaluated
		{"piecewise(1,x>0,2)", "i", "undefined"},   // i > 0 has no truth value
		{"piecewise(1,1/x>0,2)", "0", "undefined"}, // nor has 1/0 > 0
		{"piecewise(1,x>0)+piecewise(2,x<0)", "1", "undefined"},
	} {
		if got := subsAt(t, tc.expr, tc.x); got != tc.want {
			t.Errorf("%s at x = %s: %s, want %s", tc.expr, tc.x, got, tc.want)
		}
	}
}

func TestCasesSimplify(t *testing.T) {
	for in, want := range map[string]string{
		"piecewise(1,pi>3,2)":            "1",
		"piecewise(1,2<1)":               "undefined",
		"piecewise(1,2<1,x,x>0,5,3>2,7)": "piecewise(x, x > 0, 5)",
		"piecewise(x+x,x>0 and 2>1,0)":   "piecewise(2*x, x > 0, 0)",
		"piecewise(1,x>0 or 2>1,0)":      "1",
		"abs(-3)":                        "3",
		"sign(-3)":                       "-1",
		"max(1,2)":                       "2",
		"min(pi,3,4)":                    "3",
		"floor(5/2)":                     "2",
		"floor(-5/2)":                    "-3",
		"ceiling(5/2)":                   "3",
		"floor(-pi)":                     "-4",
		"heaviside(2)":                   "1",
		"heaviside(-2)":                  "0",
		"heaviside(0)":                   "heaviside(0)", // its value is a convention
		"sign(0)":                        "0",
		"sign(sqrt(2)-3/2)":              "-1",
	} {
		got, err := SimplifyExactString(in)
		if err != nil || got != want {
			t.Errorf("simplify %s: %s (%v), want %s", in, got, err, want)
		}
	}
}

// TestCasesPrintedTextReadsBack: what simplify prints is a fixed point of simplify.
func TestCasesPrintedTextReadsBack(t *testing.T) {
	for _, f := range caseFunctions {
		once, err := SimplifyExactString(f)
		if err != nil {
			t.Errorf("simplify %s: %v", f, err)
			continue
		}
		if twice, err := SimplifyExactString(once); err != nil || twice != once {
			t.Errorf("%s prints %q, which prints %q (%v)", f, once, twice, err)
		}
	}
}

// TestCasesValuesAgree compares the three ways to a value: exact (subs), 256 bits (evalf) and float64
// (compile), at the points where the cases change, next to them and away from them.
func TestCasesValuesAgree(t *testing.T) {
	for _, f := range caseFunctions {
		program, err := f64eval.CompileString(f, []string{"x"})
		if err != nil {
			t.Errorf("compile %s: %v", f, err)
			continue
		}
		ev, err := NewAnswerEvaluator(f, "x")
		if err != nil {
			t.Errorf("evalf %s: %v", f, err)
			continue
		}
		ev.EvaluateSteps()
		for k := int64(-24); k <= 48; k++ {
			q := big.NewRat(k, 8)
			x, _ := q.Float64()
			exact := numberIn(t, subsAt(t, f, q.RatString()))
			if got := program.Eval([]float64{x}); !near(got, exact, 1e-13) {
				t.Errorf("%s at %v: compile %v, subs %v", f, x, got, exact)
			}
			v, got := ev.Eval(map[string]complex128{"x": complex(x, 0)}), math.NaN()
			if v.Err == "" {
				got, _ = v.Re.Float64()
			}
			if !near(got, exact, 1e-13) {
				t.Errorf("%s at %v: evalf %v (%s), subs %v", f, x, got, v.Err, exact)
			}
		}
	}
}

// TestCasesEvaluateTies: a comparison that rounding could decide is decided exactly.
func TestCasesEvaluateTies(t *testing.T) {
	for _, tc := range []struct {
		expr string
		x    float64
		want float64
	}{
		{"piecewise(1,x=1/10,2)", 0.1, 1},
		{"piecewise(1,x>1/10,2)", math.Nextafter(0.1, 1), 1},
		{"piecewise(1,x>1/10,2)", 0.1, 2},
		{"piecewise(1,sin(pi)=x,2)", 0, 1},
		{"piecewise(1,sin(pi)+1/10^60>x,2)", 0, 1},
		{"sign(sin(pi))+x", 0, 0},
		{"sign(sin(pi)-1/10^60)+x", 0, -1},
		{"heaviside(sin(pi)+1/10^60)+x", 0, 1},
	} {
		ev, err := NewAnswerEvaluator(tc.expr, "x")
		if err != nil {
			t.Fatal(err)
		}
		ev.EvaluateSteps()
		v := ev.Eval(map[string]complex128{"x": complex(tc.x, 0)})
		if v.Err != "" {
			t.Errorf("%s at %v: %s", tc.expr, tc.x, v.Err)
		} else if got, _ := v.Re.Float64(); got != tc.want {
			t.Errorf("%s at %v: %v, want %v", tc.expr, tc.x, got, tc.want)
		}
	}
}

func TestCasesDerivative(t *testing.T) {
	for _, tc := range []struct {
		expr, want string
		excluded   []string
	}{
		{bookCases, "piecewise(2*x+1, x < 0, -1, 0 < x < 3, 4*x-15, 3 < x < 5, -2, x > 5)", []string{"x = 3", "x = 5"}},
		{"piecewise(-x,x<0,x)", "piecewise(-1, x < 0, 1, x > 0)", []string{"x = 0"}},
		{"max(x,0)", "piecewise(0, x < 0, 1, x > 0)", []string{"x = 0"}},
		{"heaviside(x)", "dirac(x)", nil},
		{"sign(x)", "2*dirac(x)", nil},
	} {
		got, err := DiffPartialString(tc.expr, []string{"x"})
		if err != nil || got.Text != tc.want || !slices.Equal(got.Excluded, tc.excluded) {
			t.Errorf("diff %s: %s, excluded %q (%v); want %s, excluded %q", tc.expr, got.Text, got.Excluded, err, tc.want, tc.excluded)
		}
	}
	// Where the value and the slope of two cases agree, the point has a derivative.
	got, err := DiffPartialString("piecewise(x^2,x<=1,2*x-1)", []string{"x"})
	if err != nil || len(got.Excluded) != 0 {
		t.Fatalf("smooth join: %+v (%v)", got, err)
	}
	if at := subsAt(t, got.Text, "1"); at != "2" {
		t.Errorf("the derivative at the smooth join is %s, want 2", at)
	}
}

// TestCasesDerivativeAgreesWithDifferences: where the printed derivative has a value, the one-sided difference
// quotients on both sides approach it; where it has none, they do not agree.
func TestCasesDerivativeAgreesWithDifferences(t *testing.T) {
	for _, f := range caseFunctions {
		if strings.Contains(f, "heaviside") {
			continue // its derivative holds delta
		}
		d, err := DiffPartialString(f, []string{"x"})
		if err != nil {
			t.Errorf("diff %s: %v", f, err)
			continue
		}
		value, err := f64eval.CompileString(f, []string{"x"})
		if err != nil {
			t.Fatal(err)
		}
		slope, err := f64eval.CompileString(d.Text, []string{"x"})
		if err != nil {
			t.Errorf("the derivative of %s, %s, does not compile: %v", f, d.Text, err)
			continue
		}
		const h = 1e-6
		for k := -24; k <= 48; k++ {
			x := float64(k) / 8
			at := value.Eval([]float64{x})
			left := (at - value.Eval([]float64{x - h})) / h
			right := (value.Eval([]float64{x + h}) - at) / h
			got := slope.Eval([]float64{x})
			differentiable := near(left, right, 1e-3) && !math.IsNaN(left)
			switch {
			case differentiable && !near(got, left, 1e-3):
				t.Errorf("%s at %v: derivative %v (%s), difference quotient %v", f, x, got, d.Text, left)
			case !differentiable && !math.IsNaN(got):
				t.Errorf("%s at %v: derivative %v (%s), but the quotients are %v and %v", f, x, got, d.Text, left, right)
			}
		}
	}
}

func TestCasesLimit(t *testing.T) {
	for _, tc := range []struct{ expr, point, dir, want string }{
		{bookCases, "0", "left", "0"}, {bookCases, "0", "right", "1"}, {bookCases, "0", "", limitDoesNotExist},
		{bookCases, "3", "", "-2"}, {bookCases, "5", "left", "0"}, {bookCases, "5", "right", "5"},
		{bookCases, "1", "", "0"}, {bookCases, "oo", "", "-Infinity"}, {bookCases, "-oo", "", "Infinity"},
		{"piecewise(-x,x<0,x)", "0", "", "0"}, {"piecewise(-x,x<0,x)", "-oo", "", "Infinity"},
		{"piecewise(5,x=1,x)", "1", "", "1"}, // the value at the point does not count
		{"max(x,0)", "0", "", "0"},
		{"heaviside(x)", "0", "right", "1"},
		{"piecewise(x,x>0)", "0", "", limitDoesNotExist},
		{"piecewise(sin(x)/x,x!=0,7)", "0", "", "1"},
	} {
		got, err := LimitString(tc.expr, "x", tc.point, tc.dir)
		if err != nil || got != tc.want {
			t.Errorf("limit of %s at %s %s: %s (%v), want %s", tc.expr, tc.point, tc.dir, got, err, tc.want)
		}
	}
}

func TestCasesDefinite(t *testing.T) {
	for _, tc := range []struct{ expr, a, b, want string }{
		{bookCases, "-1", "0", "-1/6"}, {bookCases, "0", "3", "-3/2"},
		{"piecewise(-x,x<0,x)", "-1", "2", "5/2"}, {"abs(x)", "-1", "2", "5/2"},
		{"heaviside(x)", "-1", "2", "2"}, {"max(x,0)", "-1", "2", "2"}, {"max(x,0)", "2", "-1", "-2"},
		{"piecewise(exp(-x),x>0,exp(x))", "-oo", "oo", "2"},
		{"piecewise(1,x>=pi,0)", "0", "4", "4-pi"},
	} {
		got, err := definiteValue(tc.expr, "x", tc.a, tc.b)
		if err != nil {
			t.Errorf("%s from %s to %s: %v", tc.expr, tc.a, tc.b, err)
			continue
		}
		if difference, err := SimplifyExactString("(" + got + ")-(" + tc.want + ")"); err != nil || difference != "0" {
			t.Errorf("%s from %s to %s: %s, want %s", tc.expr, tc.a, tc.b, got, tc.want)
		}
	}
	for _, tc := range []struct{ expr, a, b string }{
		{"piecewise(x,x>0)", "-1", "1"},         // undefined on part of the range
		{"piecewise(1,x>0,2)", "-1", "a"},       // a may lie on either side of 0
		{"piecewise(1,x>a,2)", "-1", "1"},       // and so may the break point
		{"piecewise(1,sin(1/x)>0,2)", "0", "1"}, // infinitely many break points
	} {
		if got, err := definiteValue(tc.expr, "x", tc.a, tc.b); err == nil {
			t.Errorf("%s from %s to %s: %s, want a refusal", tc.expr, tc.a, tc.b, got)
		}
	}
}

// TestCasesIntegralsAgree: the exact integral, the numeric one and the difference of the antiderivative agree,
// and the antiderivative is continuous where the integrand has a value.
func TestCasesIntegralsAgree(t *testing.T) {
	for _, f := range caseFunctions {
		if f == "piecewise(x, x>0)" {
			continue // undefined for x <= 0
		}
		t.Run(f, func(t *testing.T) {
			F, err := IntegrateString(f, "x")
			if err != nil {
				t.Fatal(err)
			}
			primitive, err := f64eval.CompileString(F, []string{"x"})
			if err != nil {
				t.Fatalf("the antiderivative %s does not compile: %v", F, err)
			}
			integrand, err := f64eval.CompileString(f, []string{"x"})
			if err != nil {
				t.Fatal(err)
			}
			for k := -24; k <= 48; k++ {
				x := float64(k) / 8
				if math.IsNaN(integrand.Eval([]float64{x})) {
					continue // the antiderivative may be undefined there too
				}
				at := primitive.Eval([]float64{x})
				for _, side := range []float64{x - 1e-9, x + 1e-9} {
					if v := primitive.Eval([]float64{side}); !near(v, at, 1e-6) || math.IsNaN(at) {
						t.Errorf("the antiderivative %s jumps at %v: %v, %v", F, x, at, v)
					}
				}
			}
			for _, r := range [][2]string{{"-3", "6"}, {"-1/2", "5/4"}, {"4", "-2"}} {
				value, err := definiteValue(f, "x", r[0], r[1])
				if err != nil {
					t.Errorf("from %s to %s: %v", r[0], r[1], err)
					continue
				}
				exact := numberIn(t, value)
				numeric, err := NIntegrateString(f, "x", r[0], r[1])
				if err != nil || !near(numeric.Value, exact, 1e-9) {
					t.Errorf("from %s to %s: %s = %v, numerically %+v (%v)", r[0], r[1], value, exact, numeric, err)
				}
				a, b := numberIn(t, r[0]), numberIn(t, r[1])
				if d := primitive.Eval([]float64{b}) - primitive.Eval([]float64{a}); !near(d, exact, 1e-9) {
					t.Errorf("from %s to %s: %v, but %s gives %v", r[0], r[1], exact, F, d)
				}
			}
		})
	}
}

func TestCasesIntegrateDeclines(t *testing.T) {
	for _, f := range []string{
		"piecewise(1,sin(x)>0,0)",       // infinitely many break points
		"piecewise(exp(x)/x,x>1,x^x)",   // a case without an antiderivative
		"piecewise(1/(2+cos(x)),x>0,0)", // the antiderivative of the case jumps at each odd multiple of pi
		"piecewise(1,sin(a)*x>0,0)",     // the order of the cases depends on a
	} {
		if got, err := IntegrateString(f, "x"); !errors.Is(err, ErrCasesDeclined) {
			t.Errorf("integrate %s: %s (%v), want a refusal", f, got, err)
		}
	}
	// Next to 0 the integrand is unbounded, and its antiderivatives have no value to join.
	if got, err := IntegrateString("piecewise(1/x,x>0,0)", "x"); err != nil || got != "piecewise(0, x < 0, log(x), x > 0)" {
		t.Errorf("a case with a pole at its end: %s (%v)", got, err)
	}
}

func TestCasesNumericIntegral(t *testing.T) {
	for _, tc := range []struct {
		expr, a, b string
		want       float64
	}{
		{bookCases, "0", "6", -13.0 / 6},
		{"heaviside(x)", "-1", "2", 2},
		{"max(x,0)", "-1", "2", 2},
		{"max(x,0)", "2", "-1", -2},
		{"piecewise(exp(-x),x>0,exp(x))", "-oo", "oo", 2},
		{"piecewise(1,cos(x)>x,0)", "0", "1", 0.7390851332151607}, // a break point without a closed form
		{"piecewise(1,x<max(1,1/2),0)", "0", "max(1,2)", 1},
	} {
		got, err := NIntegrateString(tc.expr, "x", tc.a, tc.b)
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if math.Abs(got.Value-tc.want) > math.Max(got.ErrorEstimate, 1e-13) {
			t.Errorf("%s from %s to %s: %v ± %v, want %v", tc.expr, tc.a, tc.b, got.Value, got.ErrorEstimate, tc.want)
		}
	}
	if got, err := NIntegrateString("piecewise(1,x>0)", "x", "-1", "1"); err == nil {
		t.Errorf("an integrand undefined on half the interval: %+v", got)
	}
}

func TestHoldsCasesString(t *testing.T) {
	for text, want := range map[string]bool{
		"piecewise(1,x>0,2)": true, "y' = 3*if(x>0,1,2)": true, "[[1,piecewise(1,x=2)],[0,1]]": true,
		"x^2": false, "if": false, "gif(x)": false, "x = 1": false, "piecewise(": false,
	} {
		if got := HoldsCasesString(text); got != want {
			t.Errorf("HoldsCasesString(%q) = %v", text, got)
		}
	}
}

// TestStepsAsCasesOfManyArguments: the text grows with the square of the number of arguments, not exponentially.
func TestStepsAsCasesOfManyArguments(t *testing.T) {
	args := make([]string, 12)
	for i := range args {
		args[i] = fmt.Sprintf("x-%d", i)
	}
	e, ok := stepsRoute("max(" + strings.Join(args, ",") + ")")
	if !ok || !holdsCases(e) {
		t.Fatal("max was not written by cases")
	}
}
