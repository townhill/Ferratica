package polynomial

import (
	"math"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for Ferratica-coil: polynomial-weighted exponential-times-trig
// products such as d^x*x^3*sin(x) used to drive the hyperexponential RDE /
// hypertangent cancellation-verification path into a symbolic-coefficient blow-up
// (an effective hang) for symbolic carriers like d^x. They are now integrated by the
// exact undetermined-coefficients ansatz (Bronstein §5.9, Thm 5.9.1), which returns
// the exact elementary primitive immediately.

// numericVerifyDerivative checks d/dx(result) ≈ integrand at several points via a
// centered finite difference, binding free constants to fixed positive values.
func numericVerifyDerivative(t *testing.T, integrand, result, variable string) bool {
	t.Helper()
	ri, _ := parser.Parse(result)
	ii, _ := parser.Parse(integrand)
	if ri == nil || ii == nil {
		return false
	}
	consts := map[string]float64{"d": 1.7, "a": 1.3, "b": 0.9, "c": 2.1}
	const h = 1e-6
	checked := 0
	for _, x0 := range []float64{0.4, 1.1, -0.7} {
		bp := map[string]float64{}
		bm := map[string]float64{}
		bz := map[string]float64{}
		for k, v := range consts {
			bp[k], bm[k], bz[k] = v, v, v
		}
		bp[variable] = x0 + h
		bm[variable] = x0 - h
		bz[variable] = x0
		fp, e1 := evalNumericExprFloat64(ri, bp)
		fm, e2 := evalNumericExprFloat64(ri, bm)
		g, e3 := evalNumericExprFloat64(ii, bz)
		if e1 != nil || e2 != nil || e3 != nil {
			continue
		}
		if math.Abs((fp-fm)/(2*h)-g) > 1e-3*(1+math.Abs(g)) {
			return false
		}
		checked++
	}
	return checked > 0
}

var expPolyTrigCases = []string{
	"d^x*x^3*sin(x)",              // the originally reported hang
	"d^x*x^2*sin(x)",              // lower-degree neighbour
	"d^x*x^2*cos(2*x)",            // cosine with a scaled argument
	"d^x*x^3*cos(x)",              // cosine, cubic weight
	"2^x*x^2*sin(x)",              // numeric symbolic base
	"exp(2*x)*x^3*sin(x)",         // numeric exponential rate
	"d^x*(x^2+1)*sin(x)",          // genuine polynomial (not a bare power)
	"d^x*x^2*sin(x)+d^x*x*cos(x)", // top-level sum (linearity)
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
func init() {
	for _, expr := range expPolyTrigCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("exp-poly-trig", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if !numericVerifyDerivative(t, expr, got, "x") {
				t.Fatalf("primitive does not differentiate back to integrand: %q -> %q", expr, got)
			}
		})
	}
}

func TestIntegrateExpPolyTrig_NoHangExactPrimitive(t *testing.T) {
	for _, expr := range expPolyTrigCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("exp-poly-trig", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
