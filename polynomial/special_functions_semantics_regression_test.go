package polynomial

import "testing"

func TestSpecialFunctionDerivativeSemanticsRegression(t *testing.T) {
	testCases := []struct {
		name     string
		expr     string
		expected string
	}{
		{name: "ErfDerivative", expr: "erf(x)", expected: "2/sqrt(pi)*exp(-x^2)"},
		{name: "ErfcDerivative", expr: "erfc(x)", expected: "-2/sqrt(pi)*exp(-x^2)"},
		{name: "FresnelSDerivative", expr: "FresnelS(x)", expected: "sin(pi*x^2/2)"},
		{name: "FresnelCDerivative", expr: "FresnelC(x)", expected: "cos(pi*x^2/2)"},
		{name: "DigammaDerivative", expr: "Digamma(x)", expected: "PolyGamma(1,x)"},
		{name: "PolyGammaDerivative", expr: "PolyGamma(2,x)", expected: "PolyGamma(3,x)"},
		{name: "IncompleteBetaDerivative", expr: "IncompleteBeta(1/2,2/3,x)", expected: "x^(-1/2)*(1-x)^(-1/3)"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			builder := NewFieldBuilder("x")
			rf := buildSpecialExpr(t, builder, tc.expr)
			expected := buildSpecialExpr(t, builder, tc.expected)
			deriv := builder.Field.DerivOp.DerivRationalFunc(rf).Simplify()
			if !IsZeroInField(deriv.Sub(expected), builder.Field) {
				t.Fatalf("derivative mismatch for %s: got %v, expected %v", tc.expr, deriv, expected)
			}
		})
	}
}

func TestErfErfcIdentityRegression(t *testing.T) {
	builder := NewFieldBuilder("x")
	sum := buildSpecialExpr(t, builder, "erf(x)+erfc(x)").Simplify()
	if !IsZeroInField(sum.Sub(NewRationalOne()), builder.Field) {
		t.Fatalf("expected erf(x)+erfc(x)=1, got %v", sum)
	}
}
