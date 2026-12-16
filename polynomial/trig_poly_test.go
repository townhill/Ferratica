package polynomial_test

import (
	"ferratica/polynomial"
	"strings"
	"testing"
)

func TestIntegratePolynomialSin(t *testing.T) {
	res, err := polynomial.IntegrateString("x^2*sin(x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if polynomial.IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if strings.Contains(res, "tan((1/2)*x)") || strings.Contains(res, "tan(x/2)") {
		t.Fatalf("unexpected tan-half-angle output: %s", res)
	}
	if !strings.Contains(res, "sin(") || !strings.Contains(res, "cos(") {
		t.Fatalf("expected sin/cos form, got: %s", res)
	}
	if ok, msg := polynomial.QuickVerify("x^2*sin(x)", res, "x"); !ok {
		t.Fatalf("verification failed: %s", msg)
	}
}

func TestIntegratePolynomialSinSquared(t *testing.T) {
	res, err := polynomial.IntegrateString("x^2*sin(x)^2", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if polynomial.IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if strings.Contains(res, "tan((1/2)*x)") || strings.Contains(res, "tan(x/2)") {
		t.Fatalf("unexpected tan-half-angle output: %s", res)
	}
	if !strings.Contains(res, "sin(") && !strings.Contains(res, "cos(") {
		t.Fatalf("expected trig form, got: %s", res)
	}
	if ok, msg := polynomial.QuickVerify("x^2*sin(x)^2", res, "x"); !ok {
		t.Fatalf("verification failed: %s", msg)
	}
	// The printed form. This was the last test of its gate shard, which the shard gate never ran
	// (Ferratica-d3ix8), so the pin went stale unseen: by 2026-11-19 the same antiderivative printed with
	// sin(2*x) distributed, x^3/6 - x^2*sin(2*x)/4 - x*cos(2*x)/4 + sin(2*x)/8.
	normalized := strings.ReplaceAll(res, " ", "")
	expected := strings.ReplaceAll("(-1/4)*x^2*sin(2*x)-(1/4)*x*cos(2*x)+(1/8)*sin(2*x)+(1/6)*x^3", " ", "")
	if normalized != expected {
		t.Fatalf("unexpected integral of x^2*sin^2: %s", res)
	}
}

func TestIntegrateTrigProductMixedFrequencies(t *testing.T) {
	tests := []struct {
		name        string
		expr        string
		terms       []string
		coeffHints  []string
		trigMustUse string
	}{
		{
			name:        "SinCosDifferent",
			expr:        "sin(3*x)*cos(2*x)",
			terms:       []string{"cos(x)", "cos(5*x)"},
			coeffHints:  []string{"1/2", "1/10"},
			trigMustUse: "cos",
		},
		{
			name:        "SinCosDifferent2",
			expr:        "sin(5*x)*cos(2*x)",
			terms:       []string{"cos(3*x)", "cos(7*x)"},
			coeffHints:  []string{"1/6", "1/14"},
			trigMustUse: "cos",
		},
		{
			name:        "CosCosDifferent",
			expr:        "cos(3*x)*cos(2*x)",
			terms:       []string{"sin(x)", "sin(5*x)"},
			coeffHints:  []string{"1/2", "1/10"},
			trigMustUse: "sin",
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			res, err := polynomial.IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if polynomial.IsNoElementaryAnswerOutput(res) {
				t.Fatalf("expected elementary result, got: %s", res)
			}
			if strings.Contains(res, "tan(") || strings.Contains(res, "log(") {
				t.Fatalf("unexpected non-trig form: %s", res)
			}
			if !strings.Contains(res, tt.trigMustUse+"(") {
				t.Fatalf("expected %s form, got: %s", tt.trigMustUse, res)
			}
			for _, term := range tt.terms {
				if !strings.Contains(res, term) {
					t.Fatalf("expected term %q in result, got: %s", term, res)
				}
			}
			for _, coeff := range tt.coeffHints {
				if !strings.Contains(res, coeff) {
					t.Fatalf("expected coefficient %q in result, got: %s", coeff, res)
				}
			}
		})
	}
}
