package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
	"time"
)

func TestIntegrateString_PureTrigWeierstrassDirectRegression(t *testing.T) {
	cases := []struct {
		expr string
	}{
		{"1/(1+sin(x)^3)"},
		{"1/(1+sin(3*x)^3)"},
		{"1/(1+sin(2*x))"},
		{"sin(a*x)/(b+c*sin(a*x))^2"},
	}

	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", 10*time.Second)
			if strings.Contains(got, "TIMEOUT") || strings.Contains(got, "ERROR") {
				t.Fatalf("expected direct Weierstrass family to avoid timeout for %q, got %q", tc.expr, got)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary result for %q, got %q", tc.expr, got)
			}
			if !verifyResult(t, tc.expr, got, "x") {
				t.Fatalf("verification failed for %q -> %q", tc.expr, got)
			}
		})
	}
}

func TestPureTrigWeierstrassRejectsFreeBaseVariable(t *testing.T) {
	parsed, errs := parser.Parse("1/(x+sin(x))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	if isPureCircularTrigSameArgumentExpr(parsed, "x") {
		t.Fatalf("free x outside trig calls must not be classified as a pure circular-trig expression")
	}
}

func TestPureTrigWeierstrassAcceptsSymbolicAffineArgument(t *testing.T) {
	expr := "sin(a*x)/(b+c*sin(a*x))^2"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	if arg, ok := pureCircularTrigSameArgumentExpr(parsed, "x"); !ok || arg != "a*x" {
		t.Fatalf("expected symbolic affine trig argument a*x, got arg=%q ok=%v", arg, ok)
	}
	got, ok := tryIntegratePureTrigWeierstrassDirect(parsed, "x")
	if !ok || strings.Contains(got, "Non-elementary") {
		t.Fatalf("expected direct symbolic-affine Weierstrass integration, ok=%v got=%q", ok, got)
	}
	if strings.Contains(got, "Σ_") {
		t.Fatalf("expected closed quadratic Weierstrass primitive, got root-sum result %q", got)
	}
	for _, want := range []string{"arctan(", "tan((1/2)*a*x)", "cos(a*x)", "b + c*sin(a*x)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in closed primitive for %q, got %q", want, expr, got)
		}
	}
}

func TestIntegrateString_SinOverAffineSinSquareClosedForm(t *testing.T) {
	cases := []string{
		"sin(a*x)/(b+c*sin(a*x))^2",
		"2*sin(a*x)/(b+c*sin(a*x))^2",
		"sin(a*x+d)/(b+c*sin(a*x+d))^2",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 5*time.Second)
			if strings.Contains(got, "TIMEOUT") || strings.Contains(got, "ERROR") || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected closed elementary primitive for %q, got %q", expr, got)
			}
			if strings.Contains(got, "Σ_") {
				t.Fatalf("expected closed quadratic primitive without root-sum for %q, got %q", expr, got)
			}
			for _, want := range []string{"arctan(", "cos(", "sin("} {
				if !strings.Contains(got, want) {
					t.Fatalf("expected %q in result for %q, got %q", want, expr, got)
				}
			}
		})
	}
}

func TestIntegrateString_ReciprocalSinCosSqrt2AvoidsSpecialCandidateHang(t *testing.T) {
	expr := "1/(cos(z)+sin(z)+sqrt(2))"
	got := integrateOrTimeout(t, expr, "z", 5*time.Second)
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary phase-shift result for %q, got %q", expr, got)
	}
	for _, want := range []string{"tan(", "cos(", "sqrt(2)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in result for %q, got %q", want, expr, got)
		}
	}
	if !verifyResult(t, expr, got, "z") {
		t.Fatalf("verification failed for %q -> %q", expr, got)
	}
}
