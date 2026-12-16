package polynomial

import (
	"strings"
	"testing"
)

func TestGaloisGroupString_LowDegreeClassifications(t *testing.T) {
	tests := []struct {
		name       string
		poly       string
		wantTokens []string
	}{
		{
			name:       "split quadratic",
			poly:       "x^2-1",
			wantTokens: []string{"group=trivial", "order=1"},
		},
		{
			name:       "irreducible quadratic",
			poly:       "x^2-2",
			wantTokens: []string{"group=C2", "order=2"},
		},
		{
			name:       "irreducible cubic nonsquare discriminant",
			poly:       "x^3-2",
			wantTokens: []string{"group=S3", "order=6", "not a square"},
		},
		{
			name:       "irreducible cubic square discriminant",
			poly:       "x^3-3*x+1",
			wantTokens: []string{"group=A3", "order=3", "is a square"},
		},
		{
			name:       "irreducible quartic V4",
			poly:       "x^4+1",
			wantTokens: []string{"group=V4", "order=4", "reducible cubic resolvent"},
		},
		{
			name:       "irreducible quartic S4",
			poly:       "x^4-x-1",
			wantTokens: []string{"group=S4", "order=24", "solvable_by_radicals=false"},
		},
		{
			name:       "quartic D4 C4 unresolved",
			poly:       "x^4-2",
			wantTokens: []string{"unsupported", "distinguishing C4 from D4"},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := GaloisGroupString(tc.poly, "x")
			if err != nil {
				t.Fatalf("GaloisGroupString(%q) returned error: %v", tc.poly, err)
			}
			for _, token := range tc.wantTokens {
				if !strings.Contains(got, token) {
					t.Fatalf("GaloisGroupString(%q) = %q, want token %q", tc.poly, got, token)
				}
			}
		})
	}
}

func TestSolvableByRadicalsString_UsesCertifiedGroup(t *testing.T) {
	got, err := SolvableByRadicalsString("x^4+1", "x")
	if err != nil {
		t.Fatalf("SolvableByRadicalsString returned error: %v", err)
	}
	if !strings.Contains(got, "true") || !strings.Contains(got, "V4") {
		t.Fatalf("SolvableByRadicalsString(x^4+1) = %q, want true V4 certificate", got)
	}

	got, err = SolvableByRadicalsString("x^4-x-1", "x")
	if err != nil {
		t.Fatalf("SolvableByRadicalsString returned error: %v", err)
	}
	if !strings.Contains(got, "false") || !strings.Contains(got, "S4") {
		t.Fatalf("SolvableByRadicalsString(x^4-x-1) = %q, want false S4 certificate", got)
	}
}
