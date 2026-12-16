package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestIntegratePolynomialTimesAbsX(t *testing.T) {
	tests := []struct {
		expr string
		want []string
	}{
		{"x*abs(x)", []string{"x^2", "abs(x)", "/3"}},
		{"x^2*abs(x)", []string{"x^3", "abs(x)", "/4"}},
		{"(x^2+2*x+1)*abs(x)", []string{"x^3", "x^2", "x", "abs(x)"}},
	}
	for _, tc := range tests {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary", tc.expr)
			}
			for _, want := range tc.want {
				if !strings.Contains(got, want) {
					t.Fatalf("IntegrateString(%q) = %q, missing %q", tc.expr, got, want)
				}
			}
		})
	}
}

func TestIntegrateReciprocalCosineAddsBranchCorrection(t *testing.T) {
	got, err := IntegrateString("1/(cos(x)+2)", "x")
	if err != nil {
		t.Fatalf("IntegrateString reciprocal cosine error: %v", err)
	}
	for _, want := range []string{"2/sqrt(3)", "arctan", "tan((1/2)*x)", "floor((x+pi)/(2*pi))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("branch-corrected reciprocal cosine result = %q, missing %q", got, want)
		}
	}
	if got == "2/sqrt(3)*arctan(tan((1/2)*x)/sqrt(3))" {
		t.Fatalf("got old local-only Weierstrass primitive without branch correction")
	}
}

func TestIntegrateServiceReciprocalCosineBranchCertificate(t *testing.T) {
	outcome, err := IntegrateExpr("1/(cos(x)+2)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr reciprocal cosine error: %v", err)
	}
	if outcome == nil || outcome.Certificate == nil {
		t.Fatalf("missing integration outcome certificate: %#v", outcome)
	}
	if outcome.Certificate.Method != "global-reciprocal-cosine-branch-corrected" {
		t.Fatalf("method = %q, want global-reciprocal-cosine-branch-corrected", outcome.Certificate.Method)
	}
	if !strings.Contains(outcome.Formatted, "floor((x+pi)/(2*pi))") {
		t.Fatalf("formatted outcome missing branch correction: %q", outcome.Formatted)
	}
}

func TestIntegratePureTrigWeierstrassAddsGenericBranchCorrection(t *testing.T) {
	tests := []struct {
		expr     string
		want     []string
		reject   string
		variable string
	}{
		{
			expr:     "1/(sin(x)+cos(x)+2)",
			variable: "x",
			want:     []string{"arctan", "tan((1/2)*x)", "floor((x+pi)/(2*pi))", "2/sqrt(2)"},
			reject:   "2/sqrt(2)*arctan((tan((1/2)*x)+1)/sqrt(2))",
		},
		{
			expr:     "1/(5+4*sin(x))",
			variable: "x",
			want:     []string{"arctan", "tan((1/2)*x)", "floor((x+pi)/(2*pi))", "2/3"},
			reject:   "(2/3)*arctan((5/3)*tan((1/2)*x)+4/3)",
		},
		{
			expr:     "1/(5+4*sin(2*x))",
			variable: "x",
			want:     []string{"arctan", "sin(2*x)/(1+cos(2*x))", "floor((2*x+pi)/(2*pi))", "1/3"},
		},
	}
	for _, tc := range tests {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, tc.variable)
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary", tc.expr)
			}
			compact := strings.ReplaceAll(got, " ", "")
			for _, want := range tc.want {
				if !strings.Contains(compact, want) {
					t.Fatalf("IntegrateString(%q) = %q, missing %q", tc.expr, got, want)
				}
			}
			if tc.reject != "" && compact == tc.reject {
				t.Fatalf("IntegrateString(%q) returned old local-only primitive: %q", tc.expr, got)
			}
		})
	}
}

func TestIntegrateParametricReciprocalAffineSinCosUsesDirectQuadratic(t *testing.T) {
	for _, expr := range []string{
		"1/(a+b*sin(x))",
		"1/(a+cos(x)+b*sin(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			out := integrateExprWithTimeout(t, expr, 3*time.Second)
			if out == nil || out.Certificate == nil {
				t.Fatalf("missing integration outcome certificate: %#v", out)
			}
			if out.Certificate.Method != "reciprocal-affine-sin-cos" {
				t.Fatalf("method = %q, want reciprocal-affine-sin-cos", out.Certificate.Method)
			}
			if !out.Certificate.Verified {
				t.Fatalf("expected certified tangent-half-angle quadratic result, certificate=%#v", out.Certificate)
			}
			if strings.TrimSpace(out.Formatted) == "" || strings.Contains(out.Formatted, "Non-elementary") {
				t.Fatalf("expected elementary tangent-half-angle result, got %q", out.Formatted)
			}
			if !strings.Contains(out.Formatted, "tan((1/2)*x)") && !strings.Contains(out.Formatted, "tan((1/2)*(x))") {
				t.Fatalf("expected tangent-half-angle substitution in result, got %q", out.Formatted)
			}
		})
	}
}

func integrateExprWithTimeout(t *testing.T, expr string, timeout time.Duration) *IntegrationOutcome {
	t.Helper()
	type result struct {
		out *IntegrationOutcome
		err error
	}
	ch := make(chan result, 1)
	go func() {
		opts := DefaultIntegrateOptions()
		out, err := IntegrateExpr(expr, "x", opts)
		ch <- result{out: out, err: err}
	}()

	select {
	case res := <-ch:
		if res.err != nil {
			t.Fatalf("IntegrateExpr returned error: %v", res.err)
		}
		return res.out
	case <-time.After(parallelLoadTimeout(timeout)):
		t.Fatalf("IntegrateExpr timed out after %v for %q; expected pre-exact tangent-half-angle routing", parallelLoadTimeout(timeout), expr)
		return nil
	}
}
