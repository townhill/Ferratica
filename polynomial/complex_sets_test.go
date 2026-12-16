package polynomial

import (
	"strings"
	"testing"
)

func TestComplexSetPropertiesString_OpenAnnulus(t *testing.T) {
	got, err := ComplexSetPropertiesString("open_annulus(1, 2)")
	if err != nil {
		t.Fatalf("ComplexSetPropertiesString error: %v", err)
	}
	for _, want := range []string{
		"open=true",
		"closed=false",
		"connected=true",
		"region=true",
		"bounded=true",
		"compact=false",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("ComplexSetPropertiesString = %q, want substring %q", got, want)
		}
	}
}

func TestComplexSetPredicateString(t *testing.T) {
	tests := []struct {
		spec     string
		property string
		want     string
	}{
		{"closed_rectangle(-1,1,-1,1)", "compact", "true"},
		{"slit_plane(nonpositive_real)", "region", "true"},
		{"open_disc(0,1)", "closed", "false"},
		{"plane_minus_points(0, 1+i)", "connected", "true"},
	}
	for _, tt := range tests {
		got, err := ComplexSetPredicateString(tt.spec, tt.property)
		if err != nil {
			t.Fatalf("%s/%s: error: %v", tt.spec, tt.property, err)
		}
		if got != tt.want {
			t.Fatalf("%s/%s: got %q, want %q", tt.spec, tt.property, got, tt.want)
		}
	}
}

func TestComplexBoundedOnString_EntireAndBranchFamilies(t *testing.T) {
	tests := []struct {
		expr string
		set  string
		vars string
		want string
	}{
		{"z^2 + 1", "closed_disc(0, 1)", "z", "true"},
		{"1/z", "closed_disc(2, 1/2)", "z", "true"},
		{"log(z)", "closed_disc(2, 1/2)", "z", "true"},
		{"log(z)", "closed_disc(0, 1)", "z", "false"},
		{"z", "open_disc(0, 1)", "z", "false"},
	}
	for _, tt := range tests {
		got, err := ComplexBoundedOnString(tt.expr, tt.set, tt.vars)
		if err != nil {
			t.Fatalf("%s on %s: error: %v", tt.expr, tt.set, err)
		}
		if !strings.Contains(got, tt.want) {
			t.Fatalf("%s on %s: got %q, want substring %q", tt.expr, tt.set, got, tt.want)
		}
	}
}
