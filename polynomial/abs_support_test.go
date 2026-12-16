package polynomial

import (
	"strings"
	"testing"
)

func TestSimplifyString_AbsoluteValue(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"abs(-3)", "3"},
		{"abs(i)", "1"},
		{"abs(x)", "abs(x)"},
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

	got, err := SimplifyString("abs(x+i)", "x")
	if err != nil {
		t.Fatalf("abs(x+i): simplify error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if compact != "sqrt(x^2+1)" && compact != "sqrt(1+x^2)" {
		t.Fatalf("abs(x+i): expected sqrt(x^2+1)-type output, got %q", got)
	}
}

func TestDifferentiateString_AbsoluteValue(t *testing.T) {
	got, err := DifferentiateString("abs(x)", "x")
	if err != nil {
		t.Fatalf("diff abs(x): %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if compact != "x/abs(x)" && compact != "(x)/(abs(x))" {
		t.Fatalf("unexpected derivative for abs(x): %q", got)
	}
}

func TestAbsString(t *testing.T) {
	got, err := AbsString("x+i")
	if err != nil {
		t.Fatalf("AbsString error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	if compact != "sqrt(x^2+1)" && compact != "sqrt(1+x^2)" {
		t.Fatalf("unexpected abs(x+i) output: %q", got)
	}
}

func TestIntegrateString_AffineAbsoluteValue(t *testing.T) {
	tests := []string{
		"abs(x)",
		"abs(2*x+1)",
		"3*abs(2*x+1)",
	}
	for _, expr := range tests {
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("%s: integrate error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: expected elementary abs antiderivative, got %q", expr, got)
		}
		if !strings.Contains(got, "abs(") {
			t.Fatalf("%s: expected abs in antiderivative, got %q", expr, got)
		}
	}
}

func TestIntegrateString_PiecewiseRationalAbsoluteValue(t *testing.T) {
	tests := []struct {
		expr     string
		contains []string
	}{
		{"abs(x^2)", []string{"x^3", "/3"}},
		{"abs(x^3)", []string{"sgn(x)", "x^4", "/4"}},
		{"abs((x^2-1)/(x^2+1))", []string{"sgn(x+1)", "sgn(x-1)", "arctan"}},
		{"abs((x^2-1)/x^2)", []string{"sgn(x+1)", "sgn(x-1)", "/x"}},
		{"abs(1/x^2)", []string{"/x"}},
	}
	for _, tt := range tests {
		got, err := IntegrateString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: integrate error: %v", tt.expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: expected elementary abs antiderivative, got %q", tt.expr, got)
		}
		compact := strings.ReplaceAll(got, " ", "")
		for _, want := range tt.contains {
			if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("%s: expected %q to contain %q", tt.expr, got, want)
			}
		}
	}

	outcome, err := IntegrateExpr("abs((x^2-1)/(x^2+1))", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(abs((x^2-1)/(x^2+1))): unexpected error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected successful piecewise abs outcome, got %#v", outcome)
	}
}

func TestIntegrateString_PiecewiseExactAlgebraicAbsoluteValue(t *testing.T) {
	tests := []struct {
		expr     string
		contains []string
	}{
		{"abs(x^3-2)", []string{"sgn(", "cbrt(2)", "x^4", "/4"}},
		{"abs(x^5-2)", []string{"sgn(", "^(1/5)", "x^6", "/6"}},
		{"abs(x^4-10*x^2+1)", []string{"sgn(", "sqrt(", "x^5", "/5"}},
	}
	for _, tt := range tests {
		got, err := IntegrateString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: integrate error: %v", tt.expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: expected elementary exact-root abs antiderivative, got %q", tt.expr, got)
		}
		compact := strings.ReplaceAll(got, " ", "")
		for _, want := range tt.contains {
			if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("%s: expected %q to contain %q", tt.expr, got, want)
			}
		}
	}

	outcome, err := IntegrateExpr("abs(x^5-2)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(abs(x^5-2)): unexpected error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected successful exact-root abs outcome, got %#v", outcome)
	}
}

func TestIntegrateString_NonAffineAbsoluteValueGracefulUnsupported(t *testing.T) {
	got, err := IntegrateString("abs(sin(x))", "x")
	if err != nil {
		t.Fatalf("abs(sin(x)): unexpected error: %v", err)
	}
	if got != UndecidedIntegralText { // unsupported: a decline, not a proof
		t.Fatalf("expected the undecided text for the unsupported abs family, got %q", got)
	}

	outcome, err := IntegrateExpr("abs(sin(x))", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(abs(sin(x))): unexpected error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusUnsupported {
		t.Fatalf("expected unsupported integration outcome, got %#v", outcome)
	}
	if len(outcome.Residuals) == 0 {
		t.Fatalf("expected explicit residual for unsupported abs family, got %#v", outcome)
	}

	outcome, err = IntegrateExpr("abs((x-2)/(x+1))", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(abs((x-2)/(x+1))): unexpected error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusUnsupported {
		t.Fatalf("expected unsupported odd-pole absolute-value family, got %#v", outcome)
	}
}
