package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for the user-reported hang on
//
//	1/2*(-2*sqrt(1+x^3)+5*x^4*sqrt(1+x^3)-3*x^2*sqrt(1-2*x+x^5))/(sqrt(1+x^3)*sqrt(1-2*x+x^5))
//
// which simplifies to (5x^4-2)/(2 sqrt(1-2x+x^5)) - 3x^2/(2 sqrt(1+x^3)) =
// d/dx[sqrt(1-2x+x^5) - sqrt(1+x^3)]. The two independent radicals previously drove the
// engine into the degree-4 compositum algebraic integrator (Riemann-Roch), which hung.
// tryIntegrateSeparableRadicalSum now decomposes it radical-by-radical (linearity).
var separableRadicalSumCases = []string{
	"1/2*(-2*sqrt(1+x^3)+5*x^4*sqrt(1+x^3)-3*x^2*sqrt(1-2*x+x^5))/(sqrt(1+x^3)*sqrt(1-2*x+x^5))",
	"x^2/sqrt(1+x^3)+x/sqrt(1+x^2)",
	"(5*x^4-2)/(2*sqrt(1-2*x+x^5)) - 3*x^2/(2*sqrt(1+x^3))",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
func init() {
	for _, expr := range separableRadicalSumCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("separable-radical-sum", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
			}
			if !derivativeMatchesIntegrandNumeric(t, got, expr, "x") {
				t.Fatalf("primitive does not differentiate back to integrand: %q -> %q", expr, got)
			}
		})
	}
}

func TestSeparableRadicalSum_NoHangCorrectPrimitive(t *testing.T) {
	for _, expr := range separableRadicalSumCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("separable-radical-sum", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func derivativeMatchesIntegrandNumeric(t *testing.T, result, integrand, variable string) bool {
	t.Helper()
	ri, e1 := parser.Parse(result)
	ii, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || ri == nil || ii == nil {
		return false
	}
	const h = 1e-6
	checked := 0
	for _, x0 := range []float64{0.3, -0.5, 0.1, -0.8} {
		bp := map[string]float64{variable: x0 + h}
		bm := map[string]float64{variable: x0 - h}
		bz := map[string]float64{variable: x0}
		fp, ep := evalNumericExprFloat64(ri, bp)
		fm, em := evalNumericExprFloat64(ri, bm)
		g, eg := evalNumericExprFloat64(ii, bz)
		if ep != nil || em != nil || eg != nil {
			continue
		}
		d := (fp - fm) / (2 * h)
		if math.IsNaN(d) || math.IsNaN(g) {
			continue
		}
		if math.Abs(d-g) > 1e-3*(1+math.Abs(g)) {
			return false
		}
		checked++
	}
	return checked > 0
}

// TestSeparableRadicalSum_CrossTermKeepsOriginalRadicals: the Phase-1 full sign-graded basis
// decomposition (Ferratica-uukm) re-formed each cross term sqrt(g_i)*sqrt(g_j) into
// the single radical sqrt(g_i*g_j). That moves the branch -- sqrt(x)*sqrt(1+x) is
// -sqrt(x^2+x) for x < -1 -- and this pin only sampled 0 < x < 2, where the two agree. The
// candidate now declines cross terms (Ferratica-feyj); the pipeline must still
// integrate the product, correctly on BOTH sides of the branch point x = -1.
func TestSeparableRadicalSum_CrossTermKeepsOriginalRadicals(t *testing.T) {
	const expr = "sqrt(x)*sqrt(1+x)"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed")
	}
	if res, ok := tryIntegrateSeparableRadicalSum(parsed, "x"); ok {
		t.Fatalf("the separable candidate must decline the cross term, got %q", res)
	}
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 60*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) || containsExposedInternalVar(res, "x") {
		t.Fatalf("%s: expected an elementary answer, got %q", expr, res)
	}
	xs := []complex128{complex(0.4, 0.1), complex(1.4, 0.1), complex(-0.5, 0.1), complex(-1.6, 0.1), complex(-2.7, 0.1)}
	v, err := verifyByComplexADAtRootSumAware(res, expr, "x", nil, xs)
	if err != nil || v.checked < len(xs)-1 || v.worst >= 1e-8 {
		t.Fatalf("%s: %q does not verify on both sides of x = -1 (checked=%d worst=%v err=%v excluded=%v)", expr, res, v.checked, v.worst, err, v.excluded)
	}
}
