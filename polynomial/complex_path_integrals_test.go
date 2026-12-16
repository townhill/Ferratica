package polynomial

import (
	"strings"
	"testing"
)

func assertComplexTextEqual(t *testing.T, got, want string) {
	t.Helper()
	gotCC, _, err := parseStandaloneComplexSymbolic(got)
	if err != nil {
		t.Fatalf("parse got %q: %v", got, err)
	}
	wantCC, _, err := parseStandaloneComplexSymbolic(want)
	if err != nil {
		t.Fatalf("parse want %q: %v", want, err)
	}
	if realExprCanonicalString(gotCC.Re) != realExprCanonicalString(wantCC.Re) ||
		realExprCanonicalString(gotCC.Im) != realExprCanonicalString(wantCC.Im) {
		t.Fatalf("got %q, want %q", got, want)
	}
}

func assertRealTextEqual(t *testing.T, got, want string) {
	t.Helper()
	gotAST, err := parseStandaloneRealSymbolicExpr(got, "")
	if err != nil {
		t.Fatalf("parse got %q: %v", got, err)
	}
	wantAST, err := parseStandaloneRealSymbolicExpr(want, "")
	if err != nil {
		t.Fatalf("parse want %q: %v", want, err)
	}
	if realExprCanonicalString(gotAST) != realExprCanonicalString(wantAST) {
		t.Fatalf("got %q, want %q", got, want)
	}
}

func TestPathIntegralString_ParametrizationFallbackConjugate(t *testing.T) {
	got, err := PathIntegralString("conj(z)", "segment_path(0,1+i)", "z", "t")
	if err != nil {
		t.Fatalf("PathIntegralString failed: %v", err)
	}
	assertComplexTextEqual(t, got, "1")
}

func TestContourIntegralString_UsesEndpointTheoremForEntirePrimitive(t *testing.T) {
	got, err := ContourIntegralString("z", "[segment_path(0,1), segment_path(1,1+i)]", "z", "t")
	if err != nil {
		t.Fatalf("ContourIntegralString failed: %v", err)
	}
	assertComplexTextEqual(t, got, "i")
}

func TestContourIntegralString_CancelsAdjacentReverseSegments(t *testing.T) {
	got, err := ContourIntegralString("conj(z)", "[segment_path(0,1+i), segment_path(1+i,0)]", "z", "t")
	if err != nil {
		t.Fatalf("ContourIntegralString failed: %v", err)
	}
	assertComplexTextEqual(t, got, "0")
}

func TestPathLengthString(t *testing.T) {
	t.Run("segment", func(t *testing.T) {
		got, err := PathLengthString("segment_path(0,3+4*i)", "t")
		if err != nil {
			t.Fatalf("PathLengthString failed: %v", err)
		}
		assertRealTextEqual(t, got, "5")
	})

	t.Run("circle", func(t *testing.T) {
		got, err := PathLengthString("circle_path(0,2)", "t")
		if err != nil {
			t.Fatalf("PathLengthString failed: %v", err)
		}
		assertRealTextEqual(t, got, "4*pi")
	})
}

func TestContourLengthString_AddsSegmentLengths(t *testing.T) {
	got, err := ContourLengthString("[segment_path(0,1), segment_path(1,1+i)]", "t")
	if err != nil {
		t.Fatalf("ContourLengthString failed: %v", err)
	}
	assertRealTextEqual(t, got, "2")
}

func TestBoundStrings(t *testing.T) {
	got, err := MLBoundString("exp(i*z)", "1", "circle_path(0,2)", "z", "t")
	if err != nil {
		t.Fatalf("MLBoundString failed: %v", err)
	}
	for _, part := range []string{"M = 1", "L = 4*pi", "bound = 4*pi"} {
		if !strings.Contains(got, part) {
			t.Fatalf("MLBoundString output %q missing %q", got, part)
		}
	}

	got, err = ContourBoundString("z", "2", "[segment_path(0,1), segment_path(1,1+i)]", "z", "t")
	if err != nil {
		t.Fatalf("ContourBoundString failed: %v", err)
	}
	for _, part := range []string{"M = 2", "L = 2", "bound = 4"} {
		if !strings.Contains(got, part) {
			t.Fatalf("ContourBoundString output %q missing %q", got, part)
		}
	}
}
