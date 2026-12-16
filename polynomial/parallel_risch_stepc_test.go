package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

func TestParallelRisch_StepC_CandidateSystem_ExpPoly(t *testing.T) {
	parsed, errs := parser.Parse("x*exp(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	builder := NewFieldBuilder("x")
	anti, f, ok := tryParallelRischFromASTCandidatesInBuilder(builder, parsed, time.Time{})
	if !ok || anti == nil || f == nil {
		t.Fatalf("expected success")
	}

	got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	if !IsZeroInField(got.Sub(f), builder.Field) {
		t.Fatalf("D(anti) != f: got %s, want %s (anti=%s)", got, f, anti)
	}
}

func TestParallelRisch_StepC_CandidateSystem_ExpTimesTrig(t *testing.T) {
	parsed, errs := parser.Parse("exp(x)*sin(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	builder := NewFieldBuilder("x")
	anti, f, ok := tryParallelRischFromASTCandidatesInBuilder(builder, parsed, time.Time{})
	if !ok || anti == nil || f == nil {
		t.Fatalf("expected success")
	}

	got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	if !IsZeroInField(got.Sub(f), builder.Field) {
		t.Fatalf("D(anti) != f: got %s, want %s (anti=%s)", got, f, anti)
	}
}

func TestParallelRisch_StepC_CandidateSystem_DenominatorQuotient(t *testing.T) {
	parsed, errs := parser.Parse("1/x^2")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	builder := NewFieldBuilder("x")
	anti, f, ok := tryParallelRischFromASTCandidatesInBuilder(builder, parsed, time.Time{})
	if !ok || anti == nil || f == nil {
		t.Fatalf("expected success")
	}

	got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	if !IsZeroInField(got.Sub(f), builder.Field) {
		t.Fatalf("D(anti) != f: got %s, want %s (anti=%s)", got, f, anti)
	}
}

func TestParallelRisch_StepC_CandidateSystem_Csc2Cot(t *testing.T) {
	parsed, errs := parser.Parse("csc(x)^2*cot(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	builder := NewFieldBuilder("x")
	anti, f, ok := tryParallelRischFromASTCandidatesInBuilder(builder, parsed, time.Time{})
	if !ok || anti == nil || f == nil {
		t.Fatalf("expected success")
	}

	got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	if !IsZeroInField(got.Sub(f), builder.Field) {
		t.Fatalf("D(anti) != f: got %s, want %s (anti=%s)", got, f, anti)
	}
}

func TestParallelRisch_StepC_CandidateSystem_HyperbolicSech2(t *testing.T) {
	parsed, errs := parser.Parse("sech(x)^2")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	builder := NewFieldBuilder("x")
	anti, f, ok := tryParallelRischFromASTCandidatesInBuilder(builder, parsed, time.Time{})
	if !ok || anti == nil || f == nil {
		t.Fatalf("expected success")
	}

	got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	if !IsZeroInField(got.Sub(f), builder.Field) {
		t.Fatalf("D(anti) != f: got %s, want %s (anti=%s)", got, f, anti)
	}
}
