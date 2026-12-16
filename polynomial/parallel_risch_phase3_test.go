package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestParallelRisch_Phase3_MixedMonomial_SucceedsOnExpTimesTrig(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{"ExpSin", "exp(x)*sin(x)"},
		{"ExpCos", "exp(x)*cos(x)"},
		{"XExpSin", "x*exp(x)*sin(x)"},
		{"XExpCos", "x*exp(x)*cos(x)"},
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

			anti, logTerms, ok := tryParallelIntegrateMixedPhase3(rf, builder.Field)
			if !ok {
				extDesc := ""
				for _, ext := range builder.Field.Extensions {
					if ext == nil {
						continue
					}
					mi, _ := AnalyzeMonomial(builder.Field.DerivOp, ext.Var)
					if mi != nil {
						extDesc += ext.Var + ":" + mi.Type.String() + " "
					} else {
						extDesc += ext.Var + " "
					}
				}
				t.Fatalf("tryParallelIntegrateMixedPhase3(%q): expected success (ext=%q)", tc.expr, extDesc)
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
			if !IsZeroInField(got.Sub(want), builder.Field) {
				t.Fatalf("D(anti)+logparts != f for %q: got %s, want %s (anti=%s, logTerms=%d)", tc.expr, got, want, anti, len(logTerms))
			}
		})
	}
}

func TestParallelRisch_Phase3_SkipsPurePrimitiveTower(t *testing.T) {
	expr := "log(log(x))/((x+1)*log(x+1))+log(log(x+1))/(x*log(x))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) error: %s", expr, errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized(%q) error: %v", expr, err)
	}

	if _, _, ok := tryParallelIntegrateMixedPhase3(rf, builder.Field); ok {
		t.Fatalf("Phase 3 should not handle pure primitive/logarithmic towers for %q", expr)
	}
}
