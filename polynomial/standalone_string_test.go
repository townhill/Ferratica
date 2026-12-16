package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestDifferentiateString_PreservesAdditiveConstant(t *testing.T) {
	got, err := DifferentiateString("x^2+x", "x")
	if err != nil {
		t.Fatalf("DifferentiateString failed: %v", err)
	}

	gotAST, gotErrs := parser.Parse(got)
	if len(gotErrs) > 0 || gotAST == nil {
		t.Fatalf("derivative output is not parseable: %q", got)
	}
	wantAST, wantErrs := parser.Parse("2*x+1")
	if len(wantErrs) > 0 || wantAST == nil {
		t.Fatalf("test expectation parse failed")
	}

	builder := NewFieldBuilder("x")
	gotRF, err := builder.BuildNormalized(gotAST)
	if err != nil {
		t.Fatalf("failed to normalize derivative output: %v", err)
	}
	wantRF, err := builder.BuildNormalized(wantAST)
	if err != nil {
		t.Fatalf("failed to normalize expected derivative output: %v", err)
	}
	if !IsZeroInField(gotRF.Sub(wantRF), builder.Field) {
		t.Fatalf("expected derivative equivalent to 2*x+1, got %q", got)
	}
}
