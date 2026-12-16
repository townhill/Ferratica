package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateExpOverXReturnsEi(t *testing.T) {
	res, err := IntegrateString("exp(x)/x", "x")
	if err != nil {
		t.Fatalf("IntegrateString(exp(x)/x) error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("IntegrateString(exp(x)/x) returned non-elementary, want Ei-form output")
	}
	if !strings.Contains(res, "Ei(") {
		t.Fatalf("IntegrateString(exp(x)/x) = %q, want Ei(...) in output", res)
	}
	ver := VerifyByDifferentiation("exp(x)/x", res, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("verification failed for result %q: %+v", res, ver)
	}
}

func TestIntegrateExpRationalSubstitution(t *testing.T) {
	tests := []string{
		"exp(x)/(exp(3*x)+1)",
		"exp(2*x)/(exp(3*x)+1)",
		"2*exp(2*x)/(1+exp(4*x))",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			res, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary", expr)
			}
			if !strings.Contains(res, "log(") && !strings.Contains(res, "arctan(") {
				t.Fatalf("IntegrateString(%q) = %q, want elementary log/arctan output", expr, res)
			}
			ver := VerifyByDifferentiation(expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q => %q: %+v", expr, res, ver)
			}
		})
	}
}
