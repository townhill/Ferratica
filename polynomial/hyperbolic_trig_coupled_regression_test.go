package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

// Regression for coupled-DE scalar ODE solving in coefficient fields where D(E)=E.
// Previously this path could incorrectly return non-elementary for mixed hyperbolic/trig inputs.
func TestRegression_CoupledDESolver_WithExpDerivationCoefficientField(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name      string
		integrand string
	}{
		// Same-argument cases (a=b=1)
		{"sinh_sin_same", "sinh(x)*sin(x)"},
		{"sinh_cos_same", "sinh(x)*cos(x)"},
		{"cosh_sin_same", "cosh(x)*sin(x)"},
		{"cosh_cos_same", "cosh(x)*cos(x)"},
		// Different affine arguments
		{"sinh_sin_2x", "sinh(x)*sin(2*x)"},
		{"sinh_cos_2x", "sinh(x)*cos(2*x)"},
		{"cosh_sin_2x", "cosh(x)*sin(2*x)"},
		{"cosh_cos_2x", "cosh(x)*cos(2*x)"},
		// Both coefficients non-unit
		{"sinh2x_sin3x", "sinh(2*x)*sin(3*x)"},
		{"cosh3x_cos_x", "cosh(3*x)*cos(x)"},
		// With outer constant
		{"coeff_sinh_sin2x", "3*sinh(x)*sin(2*x)"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			result, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(result) {
				t.Fatalf("IntegrateString(%q) = %q; want elementary antiderivative", tc.integrand, result)
			}
			// Verify correctness by differentiating the result.
			ver := VerifyByDifferentiation(tc.integrand, result, "x")
			if ver == nil {
				t.Fatalf("VerifyByDifferentiation(%q, %q) returned nil", tc.integrand, result)
			}
			if !ver.Valid {
				t.Fatalf("VerifyByDifferentiation(%q, %q) failed: %s", tc.integrand, result, ver.Details)
			}
		})
	}
}

func TestTryIntegrateMixedCircularHyperbolicProduct_CaseInsensitiveNames(t *testing.T) {
	t.Parallel()

	parsed, errs := parser.Parse("Sin(x)*Sinh(x)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	result, ok := tryIntegrateMixedCircularHyperbolicProduct(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateMixedCircularHyperbolicProduct rejected case-variant names")
	}
	if !strings.Contains(result, "sin(x)*cosh(x)") || !strings.Contains(result, "cos(x)*sinh(x)") {
		t.Fatalf("unexpected case-variant mixed trig/hyperbolic result: %q", result)
	}
}
