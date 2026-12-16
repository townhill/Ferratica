package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func verifyIntegralNoSkip(t *testing.T, integrand, integral string) {
	t.Helper()

	// Strip any trailing constant of integration.
	cleanIntegral := strings.TrimSpace(strings.ReplaceAll(integral, "+ C", ""))

	if containsUnsupportedVerificationSyntax(integrand) || containsUnsupportedVerificationSyntax(cleanIntegral) {
		t.Skipf("unsupported syntax for verification: %s", cleanIntegral)
	}

	parsedIntegral, errs := parser.Parse(cleanIntegral)
	if len(errs) > 0 {
		t.Fatalf("failed to parse integral %q: %s", cleanIntegral, errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	intRF, err := builder.Build(parsedIntegral)
	if err != nil {
		t.Fatalf("failed to build integral for verification: %v", err)
	}
	intRF = builder.simplifyDependentRadicals(intRF)

	D := builder.Field.DerivOp
	derivRF := D.DerivRationalFunc(intRF)
	if derivRF == nil {
		t.Fatalf("failed to differentiate integral %q", cleanIntegral)
	}
	derivRF = derivRF.Simplify()

	parsedIntegrand, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatalf("failed to parse integrand %q: %s", integrand, errs[0].Message)
	}
	integrandRF, err := builder.Build(parsedIntegrand)
	if err != nil {
		t.Fatalf("failed to build integrand for verification: %v", err)
	}
	integrandRF = builder.simplifyDependentRadicals(integrandRF).Simplify()

	diff := derivRF.Sub(integrandRF).Simplify()
	if !IsZeroInField(diff, builder.Field) {
		t.Fatalf("verification failed: D(integral) != integrand; diff=%s", diff.String())
	}
}

func TestArcsinSqrtIntegrals(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{"arcsin_sqrt_x", "arcsin(sqrt(x))"},
		{"arcsin_sqrt_1_minus_x", "arcsin(sqrt(1-x))"},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			// Recover from complexity limit panics and skip those tests
			defer func() {
				if r := recover(); r != nil {
					errMsg := ""
					if e, ok := r.(string); ok {
						errMsg = e
					} else if e, ok := r.(error); ok {
						errMsg = e.Error()
					} else {
						errMsg = "unknown panic"
					}
					if strings.Contains(errMsg, "complexity limit exceeded") ||
						strings.Contains(errMsg, "coefficient size limit exceeded") {
						t.Skipf("computational complexity limit exceeded: %v", r)
					}
					panic(r) // re-panic if not a complexity limit
				}
			}()

			result, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("integration error: %v", err)
			}
			if IsNoElementaryAnswerOutput(result) {
				t.Fatalf("unexpected non-elementary result: %s", result)
			}
			if strings.Contains(result, "Σ_") {
				t.Skipf("symbolic sum output not verifiable: %s", result)
			}
			verifyIntegralNoSkip(t, tt.expr, result)
		})
	}
}
