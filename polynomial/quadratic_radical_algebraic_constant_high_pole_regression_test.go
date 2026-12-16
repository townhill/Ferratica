package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

var quadraticRadicalHighPoleCases = []string{
	"x^4/(-x^2+sqrt(10))^(9/2)",
	"(1+3*x^2+x^6)/(sqrt(7)-2*x^2)^(7/2)",
	"x^3/(sqrt(5)+3*x^2)^(5/2)",
	"2*x^4*(sqrt(10)-x^2)^(-9/2)",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, integrand := range quadraticRadicalHighPoleCases {
		integrand := integrand
		BLRegisterSubprocCase(blPolySubprocKey("quadratic-radical-high-pole", integrand), func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("integration declined: %q", got)
			}
			verification := VerifyByDifferentiation(integrand, got, "x")
			if verification == nil || !verification.Valid || verification.IsSkipped() {
				if !quadraticHighPoleNumericallyVerifies(t, integrand, got) {
					if verification == nil {
						t.Fatal("differentiation verification returned nil")
					}
					t.Fatalf("differentiation verification failed: %s", verification.Details)
				}
			}
		})
	}
}

func TestQuadraticRadicalAlgebraicConstantHighPole(t *testing.T) {
	for _, integrand := range quadraticRadicalHighPoleCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			// The parent only waits on a child process here, so keeping t.Parallel costs
			// nothing and preserves the original concurrency of this file.
			t.Parallel()
			BLRunBounded(t, blPolySubprocKey("quadratic-radical-high-pole", integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func quadraticHighPoleNumericallyVerifies(t *testing.T, integrand, primitive string) bool {
	t.Helper()
	integrandAST, integrandErrs := parser.Parse(integrand)
	primitiveAST, primitiveErrs := parser.Parse(primitive)
	if len(integrandErrs) != 0 || len(primitiveErrs) != 0 {
		return false
	}
	const step = 1e-6
	for _, x := range []float64{0.1, 0.3, 0.7} {
		want, wantErr := evalNumericExprFloat64(integrandAST, map[string]float64{"x": x})
		plus, plusErr := evalNumericExprFloat64(primitiveAST, map[string]float64{"x": x + step})
		minus, minusErr := evalNumericExprFloat64(primitiveAST, map[string]float64{"x": x - step})
		if wantErr != nil || plusErr != nil || minusErr != nil {
			return false
		}
		got := (plus - minus) / (2 * step)
		tolerance := 2e-6 * math.Max(1, math.Abs(want))
		if math.IsNaN(got) || math.IsInf(got, 0) || math.Abs(got-want) > tolerance {
			return false
		}
	}
	return true
}
