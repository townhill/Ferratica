package polynomial

import (
	"ferratica/parser"
	"testing"
	"time"
)

func TestParallelRischPhase4_MultiplicityCorrection_AllowsOneOverX2(t *testing.T) {
	parsed, errs := parser.Parse("1/x^2")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized error: %v", err)
	}

	anti, logTerms, ok := tryParallelIntegratePhase4(rf, builder.Field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected success for 1/x^2")
	}
	if len(logTerms) != 0 {
		t.Fatalf("expected no log terms for 1/x^2, got %d", len(logTerms))
	}
	if !IsZeroInField(builder.Field.DerivOp.DerivRationalFunc(anti).Sub(rf), builder.Field) {
		t.Fatalf("verification failed: D(anti) != f (anti=%s, f=%s)", anti, rf)
	}
}

func TestParallelRischPhase4_MultiplicityCorrection_AllowsOneOverX3(t *testing.T) {
	parsed, errs := parser.Parse("1/x^3")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized error: %v", err)
	}

	anti, logTerms, ok := tryParallelIntegratePhase4(rf, builder.Field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected success for 1/x^3")
	}
	if len(logTerms) != 0 {
		t.Fatalf("expected no log terms for 1/x^3, got %d", len(logTerms))
	}
	if !IsZeroInField(builder.Field.DerivOp.DerivRationalFunc(anti).Sub(rf), builder.Field) {
		t.Fatalf("verification failed: D(anti) != f (anti=%s, f=%s)", anti, rf)
	}
}

func TestParallelRischPhase4_AllowsHypertangentTower_Csc2Cot(t *testing.T) {
	parsed, errs := parser.Parse("csc(x)^2*cot(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	// sin/cos/csc/cot are represented via Weierstrass tan(x/2) towers by default.
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized error: %v", err)
	}

	if v, logTerms, ok := tryParallelIntegratePhase4(rf, builder.Field, time.Time{}); !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected success for csc(x)^2*cot(x) in tan tower")
	} else {
		if len(logTerms) != 0 {
			t.Fatalf("expected no log terms, got %d", len(logTerms))
		}
		if !IsZeroInField(builder.Field.DerivOp.DerivRationalFunc(v).Sub(rf), builder.Field) {
			t.Fatalf("verification failed: D(v) != f (v=%s, f=%s)", v, rf)
		}
	}
}
