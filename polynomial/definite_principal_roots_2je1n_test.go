package polynomial

import (
	"math"
	"math/cmplx"
	"testing"
)

// Definite integrals of fractional powers across x = 0 use principal roots at the endpoints
// (Ferratica-2je1n): int(x^(1/3), x, -8, 8) was 0, the real-cube-root value, while the
// antiderivative (3/4)*x*cbrt(x) gives 12 + 6*cbrt(-8) = 18 + 6*sqrt(3)*i. The expected values are
// F(b) - F(a) for F = x^(p+1)/(p+1) with the principal power, computed here independently.
func TestDefiniteIntegralOfFractionalPowerUsesPrincipalRoots2je1n(t *testing.T) {
	principalPower := func(x, p float64) complex128 { return cmplx.Pow(complex(x, 0), complex(p, 0)) }
	powerIntegral := func(p, a, b float64) complex128 {
		return (principalPower(b, p+1) - principalPower(a, p+1)) / complex(p+1, 0)
	}
	cases := []struct {
		expr, lower, upper string
		want               complex128
	}{
		{"x^(1/3)", "-8", "8", powerIntegral(1.0/3, -8, 8)}, // 18 + 6*sqrt(3)*i
		{"x^(1/3)", "-1", "1", powerIntegral(1.0/3, -1, 1)},
		{"cbrt(x)", "-8", "8", powerIntegral(1.0/3, -8, 8)},
		{"x^(1/3)", "-8", "1", powerIntegral(1.0/3, -8, 1)},
		{"x^(5/3)", "-1", "1", powerIntegral(5.0/3, -1, 1)},
		{"x^(2/3)", "-8", "8", powerIntegral(2.0/3, -8, 8)},
		{"x^(1/5)", "-32", "0", powerIntegral(1.0/5, -32, 0)},
		{"sqrt(x)", "-1", "1", powerIntegral(0.5, -1, 1)},
		{"x^(1/3)+1", "-8", "8", powerIntegral(1.0/3, -8, 8) + 16},
		// Controls: nothing negative under a root, or no root at all.
		{"x^(1/3)", "0", "8", 12},
		{"x^3", "-2", "2", 0},
		{"sqrt(x)", "0", "4", complex(16.0/3, 0)},
		{"x^(1/3)", "1", "8", complex(45.0/4, 0)},
	}
	for _, tc := range cases {
		t.Run(tc.expr+" on ["+tc.lower+","+tc.upper+"]", func(t *testing.T) {
			got, err := DefiniteIntegrateAliasString(tc.expr, "x", tc.lower, tc.upper)
			if err != nil {
				// A decline is acceptable; a wrong value is not.
				t.Logf("declined: %v", err)
				return
			}
			value, ok := erEvalConstantExpr(got)
			if !ok {
				t.Fatalf("result %q does not evaluate", got)
			}
			if cmplx.Abs(value-tc.want) > 1e-9*(1+cmplx.Abs(tc.want)) {
				t.Fatalf("got %q = %v, want %v", got, value, tc.want)
			}
		})
	}
	// The headline row must not decline, and must not be the real-root value 0.
	got, err := DefiniteIntegrateAliasString("x^(1/3)", "x", "-8", "8")
	if err != nil {
		t.Fatalf("int(x^(1/3), x, -8, 8) declined: %v", err)
	}
	if value, ok := erEvalConstantExpr(got); !ok || cmplx.Abs(value-complex(18, 6*math.Sqrt(3))) > 1e-9 {
		t.Fatalf("int(x^(1/3), x, -8, 8) = %q (%v), want 18 + 6*sqrt(3)*i", got, value)
	}
}
