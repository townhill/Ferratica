package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func assertNormalStandaloneEquivalent(t *testing.T, got, want, variable string) {
	t.Helper()

	gotAST, gotErrs := parser.Parse(got)
	if len(gotErrs) > 0 || gotAST == nil {
		t.Fatalf("normal output is not parseable: %q", got)
	}
	wantAST, wantErrs := parser.Parse(want)
	if len(wantErrs) > 0 || wantAST == nil {
		t.Fatalf("test expectation parse failed: %q", want)
	}

	builder := NewFieldBuilder(variable)
	gotRF, err := builder.BuildNormalized(gotAST)
	if err != nil {
		t.Fatalf("failed to normalize normal output %q: %v", got, err)
	}
	wantRF, err := builder.BuildNormalized(wantAST)
	if err != nil {
		t.Fatalf("failed to normalize expected output %q: %v", want, err)
	}
	if !IsZeroInField(gotRF.Sub(wantRF), builder.Field) {
		t.Fatalf("expected normal form equivalent to %q, got %q", want, got)
	}
}

func TestNormalStringCommonDenominator(t *testing.T) {
	got, err := NormalString("1/(x+1) + 1/(x-1)", "x")
	if err != nil {
		t.Fatalf("NormalString returned error: %v", err)
	}
	assertNormalStandaloneEquivalent(t, got, "2*x/(x^2-1)", "x")
}

func TestNormalStringReductionAndZero(t *testing.T) {
	got, err := NormalString("(x+1)/(x^2-1) + 1/(x-1)", "x")
	if err != nil {
		t.Fatalf("NormalString reduction case returned error: %v", err)
	}
	assertNormalStandaloneEquivalent(t, got, "2/(x-1)", "x")

	zero, err := NormalString("1/(x+1) - 1/(x+1)", "x")
	if err != nil {
		t.Fatalf("NormalString zero case returned error: %v", err)
	}
	if strings.TrimSpace(zero) != "0" {
		t.Fatalf("expected exact zero normal form, got %q", zero)
	}
}

func TestNormalStringWithExtensions(t *testing.T) {
	got, err := NormalString("1/x + log(x)/x", "x")
	if err != nil {
		t.Fatalf("NormalString extension case returned error: %v", err)
	}
	assertNormalStandaloneEquivalent(t, got, "(1+log(x))/x", "x")
	if strings.Count(got, "/") != 1 {
		t.Fatalf("expected a single denominator in extension case, got %q", got)
	}
}
