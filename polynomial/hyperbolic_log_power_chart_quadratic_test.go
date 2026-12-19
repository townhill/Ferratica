package polynomial

import (
	"strings"
	"testing"
)

// TestHyperbolicLogPowerChartQuadraticArgument: sinh and cosh of d*(a+b*log(c*x^n))^2 (RUBI 6.7.9, casbench bench H
// rubi_6_7_9_r91..r94) were undecided: the chart's exponential-carrier step needs an argument affine in w = log(c*x^n),
// and the image exp(lam*w)*sinh(d*(a+b*w)^2) now goes to the pipeline in w, which answers it in erf and erfi.
// Variations: no constant c, an integer and a symbolic power of x, a reciprocal power, and both signs of d.
func TestHyperbolicLogPowerChartQuadraticArgument(t *testing.T) {
	set1 := map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "m": 2.5, "n": 1.5}
	set2 := map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "m": 0.6, "n": 1.5}
	for _, integrand := range []string{
		"sinh(d*(a+b*log(c*x^n))^2)",
		"cosh(d*(a+b*log(c*x^n))^2)",
		"sinh(d*(a+b*log(x))^2)/x^2",
		"x^3*cosh(d*(a+b*log(c*x^2))^2)",
		"(par_e*x)^m*sinh(d*(a+b*log(c*x^n))^2)",
		"cosh(-d*(a+b*log(c*x^n))^2)",
	} {
		answer := benchStyleVerified(t, integrand, set1, set2)
		if !strings.Contains(answer, "erf") {
			t.Errorf("%s: want an answer in erf/erfi, got %s", integrand, answer)
		}
	}
}

// The pipeline fallback takes only images whose hyperbolic argument is not affine in w: an affine argument the
// carrier declined (tanh(a+b*w)^p) belongs to the AppellF1 route of RUBI batch 16 (tanh_log_power_appell_b16_test.go).
func TestHyperbolicArgumentNotAffineIn(t *testing.T) {
	for _, c := range []struct {
		expr string
		want bool
	}{
		{"exp(lam*w)*sinh(d*(a+b*w)^2)", true},
		{"cosh(w^2)", true},
		{"sinh(exp(w))*w", true},
		{"tanh(a+b*w)^p", false},
		{"exp(lam*w)*cosh(d*(a+b*w))", false},
		{"sinh(a)*w^2", false},
		{"tanh(a+b*w)^p*cosh(w^2)", true},
	} {
		if got := hyperbolicArgumentNotAffineIn(mustParseExpr(t, c.expr), "w"); got != c.want {
			t.Errorf("%s: got %v, want %v", c.expr, got, c.want)
		}
	}
}
