package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// trigFDmatches checks d/dx(answer) ≈ integrand at several real points (trig is entire).
func trigFDmatches(t *testing.T, answer, integrand string) bool {
	t.Helper()
	fa, e1 := parser.Parse(answer)
	ga, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || fa == nil || ga == nil {
		return false
	}
	const h = 1e-6
	checked := 0
	for _, x0 := range []float64{0.3, 0.7, 1.1, 1.9, 2.3, -0.4, -1.2} {
		fp, ep := evalNumericExprFloat64(fa, map[string]float64{"x": x0 + h})
		fm, em := evalNumericExprFloat64(fa, map[string]float64{"x": x0 - h})
		g, eg := evalNumericExprFloat64(ga, map[string]float64{"x": x0})
		if ep != nil || em != nil || eg != nil {
			continue
		}
		d := (fp - fm) / (2 * h)
		if math.IsNaN(d) || math.IsNaN(g) {
			continue
		}
		if math.Abs(d-g) > 1e-4*(1+math.Abs(g)) {
			return false
		}
		checked++
	}
	return checked >= 4
}

// TestTrigProductToSumSign is the regression for Ferratica-fvtm: the product-to-sum
// integrator conflated sin(a)cos(b)=½[sin(a+b)+sin(a−b)] with cos(a)sin(b)=½[sin(a+b)−sin(a−b)]
// (the diff term is negated for cos·sin, not symmetric), shipping wrong answers (e.g. cos(3x)sin(x),
// and the cos·sin step of sin(x)sin(2x)sin(3x)). Fixed in both the 2-factor and 3-factor paths.
func TestTrigProductToSumSign(t *testing.T) {
	cases := []string{
		"sin(x)*sin(2*x)*sin(3*x)", "cos(3*x)*sin(x)", "sin(x)*cos(3*x)",
		"cos(2*x)*sin(5*x)", "sin(5*x)*cos(2*x)", "cos(5*x)*sin(3*x)",
		"sin(2*x)*sin(3*x)", "cos(x)*cos(4*x)", "sin(x)*sin(2*x)*cos(3*x)",
		"cos(x)*cos(2*x)*cos(3*x)", "cos(2*x)*cos(3*x)*sin(5*x)", "sin(7*x)*cos(2*x)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil || strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q (err %v)", expr, got, err)
			}
			if !trigFDmatches(t, got, expr) {
				t.Fatalf("primitive for %q does not differentiate back to the integrand: %q", expr, got)
			}
		})
	}
}

// TestVerifyByDifferentiationCatchesWrongTrig pins the verifier-blind-spot half of fvtm: the
// dependent-trig-reduction skip path used to return Valid (skip-as-valid), blessing wrong answers.
// It now does a real-axis numeric finite difference there, refuting a wrong primitive while still
// confirming a correct one.
func TestVerifyByDifferentiationCatchesWrongTrig(t *testing.T) {
	integ := "sin(x)*sin(2*x)*sin(3*x)"
	correct := "(-1/8)*cos(2*x) + (-1/16)*cos(4*x) + (1/24)*cos(6*x)"
	wrong := "(-1/8)*cos(2*x) + (1/16)*cos(4*x) + (1/24)*cos(6*x)"
	if v := VerifyByDifferentiation(integ, correct, "x"); v == nil || !v.Valid || v.IsSkipped() {
		t.Fatalf("expected the correct trig primitive to verify (non-skipped), got %+v", v)
	}
	if v := VerifyByDifferentiation(integ, wrong, "x"); v == nil || v.Valid {
		t.Fatalf("expected the WRONG trig primitive to be refuted, got %+v", v)
	}
}

var trigProductToSumShiftedAffineCases = []struct {
	expr     string
	expected string
}{
	{"cos(x)*sin(a+x)", "-1/4*cos(a+2*x)+1/2*x*sin(a)"},
	{"sin(a+x)*cos(x)", "-1/4*cos(a+2*x)+1/2*x*sin(a)"},
	{"cos(a+x)*sin(x)", "-1/4*cos(a+2*x)-1/2*x*sin(a)"},
	{"sin(x)*cos(a+x)", "-1/4*cos(a+2*x)-1/2*x*sin(a)"},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range trigProductToSumShiftedAffineCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("trig-product-to-sum-shifted-affine", tc.expr), func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", []string{"a"})
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateStringWithParams(%q) = %q, want elementary product-to-sum primitive", tc.expr, got)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.expected) {
				t.Fatalf("IntegrateStringWithParams(%q) = %q, want equivalent to %q", tc.expr, got, tc.expected)
			}
		})
	}
}

func TestTrigProductToSumShiftedAffineParameter(t *testing.T) {
	for _, tc := range trigProductToSumShiftedAffineCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("trig-product-to-sum-shifted-affine", tc.expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
