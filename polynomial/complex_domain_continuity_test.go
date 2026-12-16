package polynomial

import (
	"strings"
	"testing"
)

func stripSpacesStandalone(s string) string {
	return strings.ReplaceAll(s, " ", "")
}

func TestComplexDomainString_A3RationalExample(t *testing.T) {
	got, err := DomainString("(1-3*i*z)/(z^2+4)", "z")
	if err != nil {
		t.Fatalf("DomainString error: %v", err)
	}
	want := "{z in C : z^2+4 != 0}"
	if stripSpacesStandalone(got) != stripSpacesStandalone(want) {
		t.Fatalf("DomainString = %q, want %q", got, want)
	}
}

func TestComplexContinuityString_A3BranchSets(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"arg(z)", "C - {x in R : x <= 0}"},
		{"log(z)", "C - {x in R : x <= 0}"},
		{"sqrt(z)", "C - {x in R : x < 0}"},
	}
	for _, tt := range tests {
		got, err := ContinuityString(tt.expr, "z")
		if err != nil {
			t.Fatalf("%s: ContinuityString error: %v", tt.expr, err)
		}
		if stripSpacesStandalone(got) != stripSpacesStandalone(tt.want) {
			t.Fatalf("%s: got %q, want %q", tt.expr, got, tt.want)
		}
	}
}

func TestComplexDomainString_SqrtUsesPrincipalBranchCut(t *testing.T) {
	got, err := DomainString("sqrt(z)", "z")
	if err != nil {
		t.Fatalf("DomainString error: %v", err)
	}
	want := "C - {x in R : x < 0}"
	if stripSpacesStandalone(got) != stripSpacesStandalone(want) {
		t.Fatalf("DomainString(sqrt(z)) = %q, want %q", got, want)
	}
}

func TestComplexContinuityString_PointChecks(t *testing.T) {
	tests := []struct {
		expr    string
		point   string
		wantHas string
	}{
		{"log(z)", "1", "true"},
		{"log(z)", "-1", "false"},
		{"(z^2+1)/(z^2-1)", "1", "false"},
		{"sqrt(z)", "0", "true"},
		{"sqrt(z)", "-1", "false"},
	}
	for _, tt := range tests {
		got, err := ContinuityString(tt.expr, "z", tt.point)
		if err != nil {
			t.Fatalf("%s @ %s: ContinuityString error: %v", tt.expr, tt.point, err)
		}
		if !strings.Contains(got, tt.wantHas) {
			t.Fatalf("%s @ %s: got %q, want substring %q", tt.expr, tt.point, got, tt.wantHas)
		}
	}
}

func TestComplexDomainString_TrigAndHyperbolicPoles(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"tan(z)", "cos(z) != 0"},
		{"cot(z)", "sin(z) != 0"},
		{"tanh(z)", "cosh(z) != 0"},
		{"coth(z)", "sinh(z) != 0"},
	}
	for _, tt := range tests {
		got, err := DomainString(tt.expr, "z")
		if err != nil {
			t.Fatalf("%s: DomainString error: %v", tt.expr, err)
		}
		if !strings.Contains(stripSpacesStandalone(got), stripSpacesStandalone(tt.want)) {
			t.Fatalf("%s: got %q, want substring %q", tt.expr, got, tt.want)
		}
	}
}
