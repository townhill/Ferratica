package polynomial

import (
	"math"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-g9bqr: sqrt(c*Q^2) with numeric radicals in Q changes its sign against Q at every real root of Q, also at
// one the fixed samples of the real-axis checks do not reach.

func numericComponentsParse(t *testing.T, text string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %s: %v", text, errs)
	}
	return parsed
}

// widelyRealSamples reach past every kink of the tests below.
var widelyRealSamples = []complex128{-97.3, -55.1, -31.7, -19.9, -17.2, -12.4, -7.7, -4.3, -2.2, -1.1, -0.3, 0.23, 1.31, 2.17, 6.6, 11.9, 17.1, 19.7, 33.3, 71.9}

// checkOnTheRealLine requires D(answer) = integrand at every one of widelyRealSamples.
func checkOnTheRealLine(t *testing.T, expr, answer string, binding map[string]complex128) {
	t.Helper()
	for _, x := range widelyRealSamples {
		v, err := verifyByComplexADAtRealAxis(answer, expr, "x", binding, []complex128{x})
		if err != nil || v.checked != 1 || v.worst > 1e-6 {
			t.Errorf("%s at x=%v, %v: checked %d, worst %g, %v: %s", expr, real(x), binding, v.checked, v.worst, err, answer)
			return
		}
	}
}

func TestSquaresWithNumericRadicalsAreSplitIntoComponents(t *testing.T) {
	for _, c := range []struct {
		expr   string
		params []string
	}{
		{"1/(x+sqrt((x+sqrt(2))^2))", nil},
		{"1/(x+sqrt(x^2+2*sqrt(2)*x+2))", nil},
		{"1/(x-sqrt((x-13*sqrt(2))^2))", nil},
		{"1/(x+sqrt((x+13*sqrt(2))^2))", nil},
		{"1/(x-sqrt(x^2-26*sqrt(2)*x+338))", nil},
		{"1/(x-sqrt(sqrt(2)*(x-13)^2))", nil},
		{"1/(sqrt((x+sqrt(2))^2)+sqrt((x-sqrt(3))^2))", nil},
		{"1/(x+sqrt(x^2+2*(1+sqrt(2))*x+3+2*sqrt(2)))", nil},
		{"1/(x+sqrt(x^2+2*sqrt(2+sqrt(2))*x+2+sqrt(2)))", nil},
		{"1/(x+sqrt((x+sqrt(2)*a)^2))", []string{"a"}},
		{"1/(x+sqrt(x^2+2*sqrt(2)*a*x+2*a^2))", []string{"a"}},
		{"log(x+25+sqrt((x-13*sqrt(2))^2))", nil},
		{"sin(sqrt((x+sqrt(2))^2))", nil},
	} {
		t.Run(c.expr, func(t *testing.T) {
			out := g9bqrIntegrateWithParams(t, c.expr, c.params)
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
				t.Fatalf("status %s, %s: %s", out.Status, out.Semantics, out.Formatted)
			}
			if out.Certificate == nil || out.Certificate.Method != "function-algebra-components-numeric-radicals" {
				t.Errorf("certificate %+v", out.Certificate)
			}
			if c.params == nil {
				checkOnTheRealLine(t, c.expr, out.Formatted, nil)
				return
			}
			for _, a := range []complex128{1.7, -0.6} {
				checkOnTheRealLine(t, c.expr, out.Formatted, map[string]complex128{"a": a})
			}
		})
	}
}

// An answer in special functions is no proof that there is no elementary one, and its label says who checked it.
func TestSquaresWithNumericRadicalsSpecialFunctionAnswer(t *testing.T) {
	for _, expr := range []string{
		"exp(-x^2)*sqrt((x+sqrt(2))^2)",
		"exp(-x^2)*sqrt((x-2*sqrt(2))^2)", // at the far samples the integrand is below 1e-8 and the rounding above the tolerance
		"exp(-x^2)*sqrt((x-13*sqrt(2))^2)",
		"sqrt((x+sqrt(2))^2)/sqrt(x^3+1)",
		"sqrt((x-13*sqrt(2))^2)*sqrt(1+x^4)", // the check of a component answer is skipped, that of the combination is not
		"sqrt((x-13)^2)*sqrt(1+x^4)",
	} {
		out := g9bqrIntegrateWithParams(t, expr, nil)
		if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticCertifiedSpecialFunction ||
			!CertifiesSpecialFunctionAntiderivative(expr, out.Formatted, "x") {
			t.Errorf("%s: %s, %s: %s", expr, out.Status, out.Semantics, out.Formatted)
		}
	}
}

// No verdict is taken over from the image, and an integrand without such a square is left alone.
func TestComponentsWithNumericRadicalsDecline(t *testing.T) {
	for _, expr := range []string{
		"exp(-x^2)/(1+sqrt((x+sqrt(2))^2))", // the image is proved non-elementary for a free parameter
		"1/(x+sqrt((x+2)^2))",
		"sqrt(2)/(x+sqrt((x+2)^2))",
		"1/sqrt(x^2+2*sqrt(2)*x+3)",
		"1/(x-((x-13*sqrt(2))^3)^(1/3))",
		"x+sqrt(2)",
	} {
		if out, ok := integrateOverComponentsWithNumericRadicals(expr, "x", nil); ok {
			t.Errorf("%s: %s", expr, out.Formatted)
		}
	}
}

func TestParametrizeNumericRadicals(t *testing.T) {
	for _, c := range []struct {
		expr, want string // "" when there is no square with a numeric radical
		radicals   int
	}{
		{"1/(x+sqrt((x+sqrt(2))^2))", "1/(x + sqrt((x + kq1)^2))", 1},
		{"sqrt(2)+sqrt((x+sqrt(2))^2)", "kq1 + sqrt((x + kq1)^2)", 1},
		{"sqrt(3)+sqrt((x+sqrt(2))^2)", "kq1 + sqrt((x + kq2)^2)", 2},
		{"kq1+sqrt((x+sqrt(2))^2)", "kq1 + sqrt((x + kq2)^2)", 1},
		{"sqrt(3)+sqrt((x+2)^2)", "", 0},
		{"sqrt(x^2+sqrt(2))", "", 0},
		{"sqrt((x+1)^2)", "", 0},
	} {
		image, radicals, ok := parametrizeNumericRadicals(numericComponentsParse(t, c.expr), "x", nil)
		if ok != (c.want != "") || len(radicals) != c.radicals {
			t.Errorf("%s: %v, %v", c.expr, radicals, ok)
			continue
		}
		if ok && formatExpr(image) != c.want {
			t.Errorf("%s: %s, want %s", c.expr, formatExpr(image), c.want)
		}
	}
}

func TestIsNumericRadical(t *testing.T) {
	for text, want := range map[string]bool{
		"sqrt(2)": true, "cbrt(5)": true, "2^(1/3)": true, "sqrt(2+sqrt(2))": true, "(1+sqrt(3))^(2/3)": true,
		"sqrt(a)": false, "sqrt(pi)": false, "2^3": false, "2^x": false, "sqrt(x)": false, "sin(2)": false, "2": false,
	} {
		if got := isNumericRadical(numericComponentsParse(t, text)); got != want {
			t.Errorf("%s: %v", text, got)
		}
	}
}

func TestRealRootsOfAFactor(t *testing.T) {
	for _, c := range []struct {
		factor string
		want   []float64
	}{
		{"x-13*sqrt(2)", []float64{13 * math.Sqrt2}},
		{"x-13*2^(1/3)", []float64{13 * math.Cbrt(2)}},
		{"x^2-sqrt(3)", []float64{-math.Sqrt(math.Sqrt(3)), math.Sqrt(math.Sqrt(3))}},
		{"(x-1)/(x+sqrt(5))", []float64{1, -math.Sqrt(5)}}, // a zero and a pole
		{"x-a*sqrt(2)", []float64{1.5 * math.Sqrt2}},
		{"x^2+1", nil},
		{"x-i", nil},
		{"exp(x)-2", nil},
		{"x-b", nil}, // b has no value
		{"sqrt(2)", nil},
		{"(x+sqrt(2))*(x+sqrt(3))*(x-sqrt(5))", []float64{-math.Sqrt2, -math.Sqrt(3), math.Sqrt(5)}},
		{"x^3+(sqrt(2)+sqrt(3)-sqrt(5))*x^2+(sqrt(6)-sqrt(10)-sqrt(15))*x-sqrt(30)", []float64{-math.Sqrt(3), -math.Sqrt2, math.Sqrt(5)}}, // expanded
		{"-(x+13*sqrt(2))^24*(2*x-sqrt(7))^(-3)", []float64{-13 * math.Sqrt2, math.Sqrt(7) / 2}},
		{"(x^2+sqrt(2))*(x^2-2*x+1)", nil}, // no sign changes
	} {
		got := realRootsOf(numericComponentsParse(t, c.factor), "x", map[string]complex128{"a": 1.5})
		if len(got) != len(c.want) {
			t.Errorf("%s: %v, want %v", c.factor, got, c.want)
			continue
		}
		for i := range got {
			if math.Abs(got[i]-c.want[i]) > 1e-9 {
				t.Errorf("%s: %v, want %v", c.factor, got, c.want)
			}
		}
	}
	if got := realRootsOf(nil, "x", nil); got != nil {
		t.Errorf("nil: %v", got)
	}
}

// Between two neighbouring real roots lies one interval of samples, and one beyond each outermost root. The computed copies
// of a multiple root are one root.
func TestRealLineSamples(t *testing.T) {
	for _, c := range []struct {
		factors   []string
		intervals int
	}{
		{[]string{"x-13*sqrt(2)"}, 2},
		{[]string{"x+sqrt(2)", "x-sqrt(3)"}, 3},
		{[]string{"(x-1)^4*(x+sqrt(2))^3"}, 3},
		{[]string{"(x+sqrt(2))*(x+sqrt(3))*(x-sqrt(5))"}, 4},
		{[]string{"x^2+sqrt(2)"}, 0},
		{nil, 0},
	} {
		var factors []ast.Expr
		var roots []float64
		for _, f := range c.factors {
			factors = append(factors, numericComponentsParse(t, f))
			roots = append(roots, realRootsOf(factors[len(factors)-1], "x", nil)...)
		}
		intervals := realLineSamples(factors, "x", nil)
		if len(intervals) != c.intervals {
			t.Errorf("%v: %v, want %d intervals", c.factors, intervals, c.intervals)
		}
		for _, interval := range intervals {
			below := 0
			for i, x := range interval {
				count := 0
				for _, root := range roots {
					if root < x {
						count++
					}
				}
				if i > 0 && count != below {
					t.Errorf("%v: a root inside %v", c.factors, interval)
				}
				below = count
			}
			r, ok := shortestRationalInside(interval)
			if v, _ := r.Float64(); !ok || v <= math.Min(interval[0], interval[2]) || v >= math.Max(interval[0], interval[2]) {
				t.Errorf("%v: %v is not inside %v", c.factors, r, interval)
			}
		}
	}
}

// The wrong answers are those earlier builds certified: each is right on one side of its kink.
func TestSignBlindAnswersAreFoundOnTheRealLine(t *testing.T) {
	for _, c := range []struct {
		expr, answer string
		blind        bool
	}{
		{"1/(x-sqrt((x-13*sqrt(2))^2))", "(sqrt(2)/26)*x", true},
		{"1/(x-sqrt((x-13*sqrt(2))^2))", "(1/2)*log(2*x-13*sqrt(2))", true},
		{"1/(x+sqrt((x+13*sqrt(2))^2))", "atanh(x/sqrt((x+13*sqrt(2))^2))", true},
		{"sin(sqrt((x+sqrt(2))^2))", "-cos(sqrt((x+sqrt(2))^2))", true},
		{"sin(sqrt((x+sqrt(2))^2))", "-cos(x+sqrt(2))*sqrt((x+sqrt(2))^2)/(x+sqrt(2))", false},
		{"sqrt((x-13*sqrt(2))^2)", "(x-13*sqrt(2))*sqrt((x-13*sqrt(2))^2)/2", false},
		{"1/(x-sqrt((x-20)^2))", "x/20", false}, // no numeric radical: guardBranchBlindAnswer looks after it
		{"1/(x^2+sqrt(2))", "x", false},         // no root of a square
	} {
		parsed := numericComponentsParse(t, c.expr)
		if why := signBlindOnTheRealLine(c.answer, c.expr, parsed, "x", nil); (why != "") != c.blind {
			t.Errorf("%s, %s: %q, want blind=%v", c.expr, c.answer, why, c.blind)
		}
		outcome := &IntegrationOutcome{Expr: c.expr, Variable: "x", Formatted: c.answer, Status: IntegrationStatusSuccess}
		guarded := guardSignBlindAnswer(c.expr, "x", nil, outcome, nil)
		if !c.blind {
			if guarded != outcome {
				t.Errorf("%s: %s was withheld", c.expr, c.answer)
			}
			continue
		}
		if guarded.Status != IntegrationStatusUnsupported || guarded.Semantics != IntegrationSemanticUnsupported || guarded.Formatted != UndecidedIntegralText {
			t.Errorf("%s: %s was shipped as %+v", c.expr, c.answer, guarded)
		}
	}
	if guardSignBlindAnswer("x", "x", nil, nil, nil) != nil {
		t.Error("no outcome")
	}
}

// A radical of another index has no component route. The constant-ratio answer divides by lambda-1, and lambda = 1 beyond
// the kink, so it is no success, wherever the kink lies.
func TestConstantRatioAnswerUndefinedBeyondAFarKink(t *testing.T) {
	for _, expr := range []string{
		"1/(x-((x+sqrt(2))^3)^(1/3))",
		"1/(x-((x-13*sqrt(2))^3)^(1/3))",
		"1/(x-((x-13*2^(1/3))^3)^(1/3))",
		"1/(x-((x-20)^3)^(1/3))",
		"1/(x+((x-13*sqrt(2))^4)^(1/4))",
	} {
		if out := g9bqrIntegrateWithParams(t, expr, nil); out.Status == IntegrationStatusSuccess || out.Status == IntegrationStatusNonElementary {
			t.Errorf("%s: %s: %s", expr, out.Status, out.Formatted)
		}
	}
}
