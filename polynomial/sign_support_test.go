package polynomial

import (
	"strings"
	"testing"
)

func TestSimplifyString_SignFunction(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"sgn(-3)", "-1"},
		{"sign(0)", "0"},
		{"sgn(i)", "i"},
		{"sgn(x)", "sgn(x)"},
	}
	for _, tt := range tests {
		got, err := SimplifyString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: simplify error: %v", tt.expr, err)
		}
		if strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(tt.want, " ", "") {
			t.Fatalf("%s: expected %q, got %q", tt.expr, tt.want, got)
		}
	}

	got, err := SimplifyString("sgn(x+i)", "x")
	if err != nil {
		t.Fatalf("sgn(x+i): simplify error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "sqrt(x^2+1)") && !strings.Contains(compact, "sqrt(1+x^2)") && !strings.Contains(compact, "sqrt(x^2+1^2)") {
		t.Fatalf("sgn(x+i): expected modulus denominator, got %q", got)
	}
}

func TestDifferentiateString_SignFunctionDistributional(t *testing.T) {
	got, err := DifferentiateString("sgn(x)", "x")
	if err != nil {
		t.Fatalf("diff sgn(x): %v", err)
	}
	if compact := strings.ReplaceAll(got, " ", ""); compact != "2*dirac(x)" && compact != "(2)*(dirac(x))" && compact != "2*(dirac(x))" {
		t.Fatalf("unexpected derivative for sgn(x): %q", got)
	}

	got, err = DifferentiateString("sgn(x^2-1)", "x")
	if err != nil {
		t.Fatalf("diff sgn(x^2-1): %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "dirac(x^2-1)") || !strings.Contains(compact, "2*x") {
		t.Fatalf("expected distributional chain-rule derivative, got %q", got)
	}
}

func TestDifferentiateString_ComplexSignUsesComplexNormalization(t *testing.T) {
	got, err := DifferentiateString("sgn(x+i)", "x")
	if err != nil {
		t.Fatalf("diff sgn(x+i): %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "(x^2+1)^(3/2)") && !strings.Contains(compact, "sqrt(x^2+1)^3") {
		t.Fatalf("expected complex-sign quotient derivative, got %q", got)
	}
}

func TestSignString(t *testing.T) {
	got, err := SignString("x+i")
	if err != nil {
		t.Fatalf("SignString error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if !strings.Contains(compact, "sqrt(x^2+1)") && !strings.Contains(compact, "sqrt(1+x^2)") && !strings.Contains(compact, "sqrt(x^2+1^2)") {
		t.Fatalf("unexpected sgn(x+i) output: %q", got)
	}
}

func TestIntegrateString_AffineSignFunction(t *testing.T) {
	tests := []string{
		"sgn(x)",
		"sgn(2*x+1)",
		"3*sgn(2*x+1)",
		"-sgn(2*x+1)",
	}
	for _, expr := range tests {
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: integrate error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: expected elementary sign antiderivative, got %q", expr, got)
		}
		if !strings.Contains(got, "abs(") {
			t.Fatalf("%s: expected abs in antiderivative, got %q", expr, got)
		}
	}
}

func TestIntegrateString_PiecewiseRationalSignFunction(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"sgn(x^2-1)", "x-abs(x+1)+abs(x-1)"},
		{"sgn(x^3)", "abs(x)"},
		{"sgn((x-2)/(x+1))", "x-abs(x+1)+abs(x-2)"},
		{"3*sgn((x-2)/(x+1))", "3*x-3*abs(x+1)+3*abs(x-2)"},
		{"sgn(x^4+1)", "x"},
	}
	for _, tt := range tests {
		got, err := IntegrateString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: integrate error: %v", tt.expr, err)
		}
		if strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(tt.want, " ", "") {
			t.Fatalf("%s: expected %q, got %q", tt.expr, tt.want, got)
		}
	}

	outcome, err := IntegrateExpr("sgn((x-2)/(x+1))", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr piecewise rational sign: unexpected error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected successful integration outcome, got %#v", outcome)
	}
}

func TestIntegrateString_PiecewiseExactAlgebraicSignFunction(t *testing.T) {
	tests := []struct {
		expr        string
		contains    []string
		minAbsCount int
	}{
		{"sgn(x^3-2)", []string{"abs(", "cbrt(2)"}, 1},
		{"sgn(x^5-2)", []string{"abs(", "^(1/5)"}, 1},
		{"sgn(x^4-10*x^2+1)", []string{"abs(", "sqrt("}, 4},
	}
	for _, tt := range tests {
		got, err := IntegrateString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: integrate error: %v", tt.expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: expected elementary exact-root sign antiderivative, got %q", tt.expr, got)
		}
		compact := strings.ReplaceAll(got, " ", "")
		for _, want := range tt.contains {
			if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("%s: expected %q to contain %q", tt.expr, got, want)
			}
		}
		if strings.Count(compact, "abs(") < tt.minAbsCount {
			t.Fatalf("%s: expected at least %d abs terms, got %q", tt.expr, tt.minAbsCount, got)
		}
	}

	outcome, err := IntegrateExpr("sgn(x^5-2)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(sgn(x^5-2)): unexpected error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected successful exact-root sign outcome, got %#v", outcome)
	}
}

func TestIntegrateString_NonAffineSignGracefulUnsupported(t *testing.T) {
	got, err := IntegrateString("sgn(sin(x))", "x")
	if err != nil {
		t.Fatalf("sgn(sin(x)): unexpected error: %v", err)
	}
	if got != UndecidedIntegralText { // unsupported: a decline, not a proof
		t.Fatalf("expected the undecided text for the unsupported sign family, got %q", got)
	}

	outcome, err := IntegrateExpr("sgn(sin(x))", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(sgn(sin(x))): unexpected error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusUnsupported {
		t.Fatalf("expected unsupported integration outcome, got %#v", outcome)
	}
	if len(outcome.Residuals) == 0 {
		t.Fatalf("expected explicit residual for unsupported sign family, got %#v", outcome)
	}
}

func TestEvalSignRootComplex128_UsesPrincipalSqrtBranch(t *testing.T) {
	parsed, err := parseStandaloneExpr("sqrt(-1)")
	if err != nil {
		t.Fatalf("parse sqrt(-1): %v", err)
	}
	value, err := evalSignRootComplex128(parsed)
	if err != nil {
		t.Fatalf("eval sqrt(-1): %v", err)
	}
	if real(value) != 0 || imag(value) <= 0 {
		t.Fatalf("expected principal branch +i for sqrt(-1), got %v", value)
	}

	parsed, err = parseStandaloneExpr("-sqrt(-1)")
	if err != nil {
		t.Fatalf("parse -sqrt(-1): %v", err)
	}
	value, err = evalSignRootComplex128(parsed)
	if err != nil {
		t.Fatalf("eval -sqrt(-1): %v", err)
	}
	if real(value) != 0 || imag(value) >= 0 {
		t.Fatalf("expected lower branch -i for -sqrt(-1), got %v", value)
	}
}
