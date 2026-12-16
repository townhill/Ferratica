package polynomial

import (
	"strings"
	"testing"
)

func TestAlgebraicLogDisplayMode_ExplicitMatchesLegacy(t *testing.T) {
	const expr = "1/(x^2-x-1)"

	legacy, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}

	explicit, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(explicit) error: %v", err)
	}

	if legacy != explicit {
		t.Fatalf("legacy explicit mismatch\nlegacy:   %q\nexplicit: %q", legacy, explicit)
	}
}

func TestAlgebraicLogDisplayMode_CanonicalKeepsSigma(t *testing.T) {
	const expr = "1/(x^2-x-1)"

	canonical, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayCanonical)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(canonical) error: %v", err)
	}

	if !strings.Contains(canonical, "Σ_{") {
		t.Fatalf("expected canonical Σ-form output, got %q", canonical)
	}
	if !strings.Contains(canonical, "log(") {
		t.Fatalf("expected logarithmic term in canonical output, got %q", canonical)
	}
}

func TestAlgebraicLogDisplayMode_BothShowsCanonicalAndExplicit(t *testing.T) {
	const expr = "1/(x^2-x-1)"

	both, err := IntegrateStringWithDisplayMode(expr, "x", AlgebraicLogDisplayBoth)
	if err != nil {
		t.Fatalf("IntegrateStringWithDisplayMode(both) error: %v", err)
	}

	if !strings.Contains(both, "Canonical: ") || !strings.Contains(both, "\nExplicit: ") {
		t.Fatalf("expected dual rendering, got %q", both)
	}
}

func TestParseAlgebraicLogDisplayMode(t *testing.T) {
	cases := []struct {
		in      string
		want    AlgebraicLogDisplayMode
		wantErr bool
	}{
		{in: "explicit", want: AlgebraicLogDisplayExplicit},
		{in: "canonical", want: AlgebraicLogDisplayCanonical},
		{in: "both", want: AlgebraicLogDisplayBoth},
		{in: "", want: AlgebraicLogDisplayExplicit},
		{in: "bad", wantErr: true},
	}

	for _, tc := range cases {
		got, err := ParseAlgebraicLogDisplayMode(tc.in)
		if tc.wantErr {
			if err == nil {
				t.Fatalf("ParseAlgebraicLogDisplayMode(%q): expected error", tc.in)
			}
			continue
		}
		if err != nil {
			t.Fatalf("ParseAlgebraicLogDisplayMode(%q): unexpected error: %v", tc.in, err)
		}
		if got != tc.want {
			t.Fatalf("ParseAlgebraicLogDisplayMode(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}
