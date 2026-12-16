package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestParallelRisch_Phase2_Hypertangent_SucceedsOnTrigRationals(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{"Sin", "sin(x)"},
		{"Cos", "cos(x)"},
		{"SinCos", "sin(x)*cos(x)"},
		{"SinOverCos", "sin(x)/cos(x)"},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatalf("parse(%q) error: %s", tc.expr, errs[0].Message)
			}

			builder := NewFieldBuilder("x")
			rf, err := builder.BuildNormalized(parsed)
			if err != nil {
				t.Fatalf("BuildNormalized(%q) error: %v", tc.expr, err)
			}

			if len(builder.Field.Extensions) != 1 {
				t.Fatalf("expected a single trig hypertangent extension for %q, got %d", tc.expr, len(builder.Field.Extensions))
			}

			anti, logTerms, ok := tryParallelIntegrateHypertangentPhase2(rf, builder.Field)
			if !ok {
				t.Fatalf("tryParallelIntegrateHypertangentPhase2(%q): expected success", tc.expr)
			}

			D := builder.Field.DerivOp
			got := D.DerivRationalFunc(anti).Simplify()
			for _, term := range logTerms {
				if term.Arg == nil || parallelCoeffIsZero(term.Coeff, builder.Field) {
					continue
				}
				Dq := D.DerivPolyMV(term.Arg)
				if Dq == nil || Dq.IsZero() {
					continue
				}
				w := Dq.Div(NewRationalFunc(term.Arg, polyOne)).Simplify()
				got = got.Add(w.Mul(term.Coeff)).Simplify()
			}
			want := rf.Simplify()
			if !rationalFuncEqual(got, want) {
				t.Fatalf("D(anti)+logparts != f for %q: got %s, want %s (anti=%s, logTerms=%d)", tc.expr, got, want, anti, len(logTerms))
			}
		})
	}
}
