package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. The integrator's TimeLimit is cooperative and cannot interrupt a single exact
// operation, so a timed-out worker used to keep running beside every later test. The bound below
// is a LAST-RESORT HANG BOUND; any genuine speed assertion travels into the child with the work.
func init() {
	BLRegisterSubprocCase("trig-radical-quotient/ReportedCase", func(t *testing.T) {
		expr := "(-2*sin(2*x)+sqrt(cos(x)*sin(x)^3))/(-sqrt(cos(x)^3*sin(x))+sqrt(tan(x)))"
		got, err := IntegrateString(expr, "x", NoOpTracer{})
		if err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", expr, err)
		}
		if strings.TrimSpace(got) == "" {
			t.Fatalf("IntegrateString(%q) returned an empty result", expr)
		}
	})
}

func TestTrigRadicalQuotientReportedCase_NoHang(t *testing.T) {
	BLRunBounded(t, "trig-radical-quotient/ReportedCase", parallelLoadTimeout(120*time.Second))
}
func TestTrigRadicalQuotientModelCountsRationalCoefficientRadicals(t *testing.T) {
	expr := "(-2*sin(2*x)+sqrt(cos(x)*sin(x)^3))/(-sqrt(cos(x)^3*sin(x))+sqrt(tan(x)))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed for reported expression: %v", errs)
	}
	parsed = normalizeIntegrationServiceAST(parsed, "x")
	builder := newIntegrationServiceBuilder(parsed, "x", nil)
	if rf, err := builder.BuildNormalized(parsed); err == nil && rf != nil {
		n, model, tooLarge := compositumRadicalModelTooLarge(builder.Field)
		if n != 3 || model != 36 || !tooLarge {
			t.Fatalf("original field radical model = n=%d model=%d tooLarge=%v, want n=3 model=36 tooLarge=true", n, model, tooLarge)
		}
		topVar := builder.Field.GetTopVariable()
		if fNum, errNum := PolyMVToPolyOverFieldSafe(rf.Num, topVar); errNum == nil {
			if fDen, errDen := PolyMVToPolyOverFieldSafe(rf.Den, topVar); errDen == nil {
				integrationField := cloneDifferentialField(builder.Field)
				_, _ = reorderFieldAndPolynomials(integrationField, fNum, fDen)
				rn, rmodel, rtooLarge := compositumRadicalModelTooLarge(integrationField)
				if rn != 3 || rmodel != 36 || !rtooLarge {
					t.Fatalf("reordered field radical model = n=%d model=%d tooLarge=%v, want n=3 model=36 tooLarge=true", rn, rmodel, rtooLarge)
				}
			}
		}
		return
	}
	t.Fatalf("failed to build normalized field for reported expression")
}
