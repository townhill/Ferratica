package polynomial

import (
	"strings"
	"testing"
)

func TestComplexDifferentiateString_StandardAndPrincipalBranchRules(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"exp(z)", "exp(z)"},
		{"log(z)", "1 / z"},
		{"sin(z)", "cos(z)"},
		{"sqrt(z+1)", "1/(2*sqrt(z+1))"},
	}
	for _, tt := range tests {
		got, err := ComplexDifferentiateString(tt.expr, "z")
		if err != nil {
			t.Fatalf("%s: ComplexDifferentiateString error: %v", tt.expr, err)
		}
		if strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(tt.want, " ", "") {
			t.Fatalf("%s: got %q, want %q", tt.expr, got, tt.want)
		}
	}
}

func TestComplexDifferentiateInfoString_BranchDomains(t *testing.T) {
	tests := []struct {
		expr         string
		wantContains []string
	}{
		{
			expr:         "log(z+1)",
			wantContains: []string{"f' = 1/(z+1)", "domain = {z in C : {x in R : x <= -1}}"},
		},
		{
			expr:         "log(1+i*z)",
			wantContains: []string{"f' = 1/(1+i*z)*i", "domain = {z in C : {i*y : y >= 1}}"},
		},
		{
			expr:         "sqrt(z+1)",
			wantContains: []string{"f' = 1/(2*sqrt(z+1))", "domain = {z in C : {x in R : x <= -1}}"},
		},
		{
			expr:         "log((2+i)*z+1)",
			wantContains: []string{"domain = {z in C :", ": t >= 0}"},
		},
	}
	for _, tt := range tests {
		got, err := ComplexDifferentiateInfoString(tt.expr, "z")
		if err != nil {
			t.Fatalf("%s: ComplexDifferentiateInfoString error: %v", tt.expr, err)
		}
		for _, want := range tt.wantContains {
			if !strings.Contains(got, want) {
				t.Fatalf("%s: got %q, want substring %q", tt.expr, got, want)
			}
		}
	}
}

func TestDifferentiableAtString_PointOnlyExamples(t *testing.T) {
	tests := []struct {
		expr  string
		point string
		want  string
	}{
		{"abs(z)^2", "0", "true (differentiable at 0 with f'(0) = 0, but not analytic on any region there)"},
		{"z*conjugate(z)", "0", "true (differentiable at 0 with f'(0) = 0, but not analytic on any region there)"},
		{"abs(z)^2", "1", "false"},
		{"conjugate(z)", "0", "false"},
	}
	for _, tt := range tests {
		got, err := DifferentiableAtString(tt.expr, "z", tt.point)
		if err != nil {
			t.Fatalf("%s @ %s: DifferentiableAtString error: %v", tt.expr, tt.point, err)
		}
		if !strings.Contains(got, tt.want) {
			t.Fatalf("%s @ %s: got %q, want substring %q", tt.expr, tt.point, got, tt.want)
		}
	}
}

func TestComplexDifferentiateString_RejectsNonHolomorphicOperator(t *testing.T) {
	_, err := ComplexDifferentiateString("conjugate(z)", "z")
	if err == nil || !strings.Contains(err.Error(), "non-holomorphic") {
		t.Fatalf("expected non-holomorphic rejection, got %v", err)
	}
}

func TestCRTestString_SymbolicAndPointwise(t *testing.T) {
	got, err := CRTestString("exp(z)", "z")
	if err != nil {
		t.Fatalf("CRTestString(exp(z)) error: %v", err)
	}
	if !strings.Contains(got, "satisfies = true") {
		t.Fatalf("expected symbolic CR success, got %q", got)
	}

	got, err = CRTestString("conjugate(z)", "z", "1+i")
	if err != nil {
		t.Fatalf("CRTestString(conjugate(z), point) error: %v", err)
	}
	if !strings.Contains(got, "satisfies = false") {
		t.Fatalf("expected pointwise CR failure, got %q", got)
	}
}

func TestHolomorphicString_RegionsAndPointChecks(t *testing.T) {
	tests := []struct {
		expr  string
		point string
		want  string
	}{
		{"exp(z)", "", "C"},
		{"log(z)", "", "C - {x in R : x <= 0}"},
		{"log(z+1)", "", "{z in C : {x in R : x <= -1}}"},
		{"sqrt(1+i*z)", "", "{z in C : {i*y : y >= 1}}"},
		{"conjugate(z)", "", "{} (contains non-holomorphic operator conjugate)"},
		{"log(z)", "1", "true"},
		{"log(z)", "-1", "false"},
		{"abs(z)^2", "0", "false (differentiable at 0 with f'(0) = 0, but not analytic on any region there)"},
		{"conjugate(z)", "1+i", "false (contains non-holomorphic operator conjugate)"},
	}
	for _, tt := range tests {
		var (
			got string
			err error
		)
		if tt.point == "" {
			got, err = HolomorphicString(tt.expr, "z")
		} else {
			got, err = HolomorphicString(tt.expr, "z", tt.point)
		}
		if err != nil {
			t.Fatalf("%s @ %s: HolomorphicString error: %v", tt.expr, tt.point, err)
		}
		if !strings.Contains(strings.ReplaceAll(got, "  ", " "), tt.want) {
			t.Fatalf("%s @ %s: got %q, want substring %q", tt.expr, tt.point, got, tt.want)
		}
	}
}

func TestAnalyticString_Alias(t *testing.T) {
	got, err := AnalyticString("log(z+1)", "z")
	if err != nil {
		t.Fatalf("AnalyticString error: %v", err)
	}
	if !strings.Contains(got, "{z in C : {x in R : x <= -1}}") {
		t.Fatalf("expected shifted cut-plane output, got %q", got)
	}
}
