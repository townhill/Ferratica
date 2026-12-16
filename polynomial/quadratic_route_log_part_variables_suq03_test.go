package polynomial_test

// Ferratica-suq03: PolyOverField.Add/Sub/Mul refuse two genuine polynomials in different
// variables instead of relabelling one as the other. The Rioboo conversion check
// (riobooConversionPreservesDerivative) differentiates the source log parts of an algebraic result
// whose arguments are written in the base variable x for one part and in the algebraic generator
// y1 for another; adding those D(v)/v fractions as polynomials in one variable panicked
// ("incompatible field variables \"x\" and \"y1\"") on every integrand below, through IntegrateString.
//
// (1+x*sqrt(2*x^2+3))/x, the seventh integrand of algebraic's TestQuadraticPolynomialRouteGeneralRadicand_hryqo,
// is left to that test: its derivative has a (2*x^2+3)^(3/2) the string evaluator here does not support.
//
// The oracle is independent of the integrator and its verifier: the printed answer is differentiated
// by the string differentiator and compared with the integrand at sample points.

import (
	"math"
	"regexp"
	"strconv"
	"strings"
	"testing"

	_ "ferratica/algebraic" // register the algebraic integrator
	"ferratica/polynomial"
)

var suq03BareX = regexp.MustCompile(`\bx\b`)

// suq03EvalAt evaluates a string expression in x at the point xv with the repo's numeric evaluator.
func suq03EvalAt(t *testing.T, expr string, xv float64) float64 {
	t.Helper()
	point := "(" + strconv.FormatFloat(xv, 'f', -1, 64) + ")"
	text, ok, err := polynomial.TryEvaluateNumericString(suq03BareX.ReplaceAllString(expr, point), 14)
	if err != nil || !ok {
		t.Fatalf("could not evaluate %q at x=%v: ok=%v err=%v", expr, xv, ok, err)
	}
	v, perr := strconv.ParseFloat(strings.TrimSpace(text), 64)
	if perr != nil {
		t.Fatalf("evaluating %q at x=%v gave %q, not a real number", expr, xv, text)
	}
	return v
}

func TestQuadraticRouteLogPartsOverDifferentVariables_suq03(t *testing.T) {
	cases := []struct {
		integrand string
		samples   []float64
	}{
		{"(1+x*sqrt(4*x^2+1))/x", []float64{0.3, 0.7, 1.9}},
		{"(1+x*sqrt(9*x^2+4))/x", []float64{0.3, 0.7, 1.9}},
		{"(1+(x-1)*sqrt(4*x^2+1))/(x-1)", []float64{1.3, 1.7, 2.9}},
		{"(1+x*sqrt(x^2+2*x+2))/x", []float64{0.3, 0.7, 1.9}},
		{"(1+x*sqrt(4*x^2+4*x+5))/x", []float64{0.3, 0.7, 1.9}},
		{"(1+x*sqrt(x^2+1))/x", []float64{0.3, 0.7, 1.9}},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			res, err := polynomial.IntegrateString(c.integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if polynomial.IsNoElementaryAnswerOutput(res) || strings.TrimSpace(res) == "" {
				t.Fatalf("expected an elementary primitive, got %q", res)
			}
			if !strings.Contains(res, "log") {
				t.Fatalf("the primitive of %s has a logarithmic part, got %q", c.integrand, res)
			}
			derivative, err := polynomial.DifferentiateString(res, "x")
			if err != nil {
				t.Fatalf("differentiating the answer %q failed: %v", res, err)
			}
			for _, xv := range c.samples {
				got := suq03EvalAt(t, derivative, xv)
				want := suq03EvalAt(t, c.integrand, xv)
				if math.Abs(got-want) > 1e-9*(1+math.Abs(want)) {
					t.Fatalf("D(answer)(%v) = %.12g, integrand = %.12g\nanswer: %s", xv, got, want, res)
				}
			}
		})
	}
}
