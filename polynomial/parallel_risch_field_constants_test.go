package polynomial

import (
	"math/big"
	"sort"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-11w7i: the parallel-Risch heuristic factors irreducible quadratics over the
// algebraic closure and adjoins their roots (alpha_sqrt_m3 for t^2+t+1) to the field it is given,
// which is the request's own field. When the attempt returns nothing, the string pipeline goes on
// to Integrate on that field: over the larger constant field the algebraic-core memo misses and the
// exact core's certified answer can be lost.

// fieldConstantsFingerprint names everything adjoining a constant changes on a field.
func fieldConstantsFingerprint(f *DifferentialField) string {
	var b strings.Builder
	if f.ConstField == nil {
		b.WriteString("cf=nil")
	} else {
		b.WriteString("cf=" + f.ConstField.ConstVar + "[")
		for _, ac := range f.ConstField.AlgebraicConstants {
			b.WriteString(ac.Rep.String() + ":" + ac.MinimalPoly.String() + ";")
		}
		b.WriteString("]")
	}
	keys := make([]string, 0, len(f.DerivOp.VarDeriv))
	for k := range f.DerivOp.VarDeriv {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	b.WriteString(" D=" + strings.Join(keys, ","))
	return b.String()
}

func buildHeuristicRequest(t *testing.T, expr string) (*FieldBuilder, *RationalFunc, func() (*parallelRischPipelineResult, bool)) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", expr, err)
	}
	return builder, rf, func() (*parallelRischPipelineResult, bool) {
		return tryParallelRischPipeline(parsed, "x", builder, rf, time.Now().Add(2*time.Minute), coreOpen)
	}
}

// A row of the Hebisch problems (RUBI batches 27-32, TestRubiExtraHebischProblemsPart10Numeric line
// 8989). Its antiderivative is log(exp(5)+log(x/4))/16 - log(2)*x/(16*(x^2+4)) - exp(x)/16.
const hebischRowOverXSquaredPlusFour = "(((-x^5-8*x^3-16*x)*exp(x)+(x^3-4*x)*log(2))*log(1/4*x)+(-x^5-8*x^3-16*x)*exp(5)*exp(x)+(x^3-4*x)*exp(5)*log(2)+x^4+8*x^2+16)/((16*x^5+128*x^3+256*x)*log(1/4*x)+(16*x^5+128*x^3+256*x)*exp(5))"

func TestParallelRischDeclineLeavesTheFieldConstantsUnchanged(t *testing.T) {
	rows := []struct{ name, expr string }{
		// The bead's row: t^2+t+1 in the denominator, with t = exp(x).
		{"t^2+t+1", "(x*((exp(x)+2*exp(x)^2)/(exp(x)^2+exp(x)+1)-1-exp(x)/(exp(x)+1))-2)/sqrt(x^2+1/exp(x)+exp(x)/(exp(x)+1))"},
		// t^2+1: the open row of Ferratica-kxyhr.1.
		{"t^2+1", "(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(x^2+exp(x)+1/exp(x))"},
		{"t^2+2", "(x*(exp(x)-2/exp(x))/(exp(x)+2/exp(x))-2)/sqrt(x^2+exp(x)+2/exp(x))"},
	}
	for _, row := range rows {
		t.Run(row.name, func(t *testing.T) {
			// Control: the heuristic itself adjoins a constant on this row and returns nothing.
			raw, rf, _ := buildHeuristicRequest(t, row.expr)
			untouched := fieldConstantsFingerprint(raw.Field)
			if anti, _, ok := tryParallelRischHeuristic(rf, raw.Field, time.Now().Add(2*time.Minute)); ok && anti != nil {
				t.Fatalf("the heuristic integrated this row; it is not a decline")
			}
			if fieldConstantsFingerprint(raw.Field) == untouched {
				t.Fatalf("the heuristic adjoined no constant on this row; the test proves nothing")
			}

			builder, _, run := buildHeuristicRequest(t, row.expr)
			before := fieldConstantsFingerprint(builder.Field)
			if res, ok := run(); ok && res != nil {
				t.Fatalf("the pipeline entry returned an answer where the heuristic returned none")
			}
			if after := fieldConstantsFingerprint(builder.Field); after != before {
				t.Fatalf("a declined attempt changed the request's field\nbefore: %s\nafter:  %s", before, after)
			}
		})
	}
}

// The snapshot restores a field that already had an algebraic constant to exactly that constant
// field: the spec the builder made is kept (derived fields share the pointer), with its own
// constants only, and the derivation loses the entries of the adjoined ones.
func TestFieldConstantsSnapshotRestoresAnExistingConstantField(t *testing.T) {
	field := NewDifferentialField("x")
	kappa := NewPolyVar("kappa")
	if err := field.AddAlgebraicConstant(kappa.Mul(kappa).Sub(NewPolyConst(big.NewRat(7, 1))), "kappa", 0); err != nil {
		t.Fatal(err)
	}
	spec := field.ConstField
	before := fieldConstantsFingerprint(field)
	snap := snapshotFieldConstants(field)
	if ensureSqrtAlgebraicConstant(field, big.NewRat(-3, 1)) == "" || ensureImaginaryUnitConstant(field) == "" {
		t.Fatal("the constants were not adjoined")
	}
	if fieldConstantsFingerprint(field) == before {
		t.Fatal("adjoining two constants left the fingerprint unchanged; the test proves nothing")
	}
	snap.restore()
	if field.ConstField != spec {
		t.Fatal("the constant field spec was replaced")
	}
	if after := fieldConstantsFingerprint(field); after != before {
		t.Fatalf("restore left the field changed\nbefore: %s\nafter:  %s", before, after)
	}
	if field.GetAlgebraicConstant("kappa") == nil {
		t.Fatal("the field's own constant was removed")
	}
	// A field with no constant field goes back to none, and a nil snapshot is a no-op.
	plain := NewDifferentialField("x")
	snap = snapshotFieldConstants(plain)
	ensureSqrtAlgebraicConstant(plain, big.NewRat(-3, 1))
	snap.restore()
	if plain.ConstField != nil || len(plain.DerivOp.VarDeriv) != 1 {
		t.Fatalf("restore left %s", fieldConstantsFingerprint(plain))
	}
	(*fieldConstantsSnapshot)(nil).restore()
	(*parallelRischPipelineResult)(nil).discard()
}

// A caller that rejects the heuristic's answer takes the constants out as well.
func TestParallelRischDiscardRemovesTheConstantsOfARejectedAnswer(t *testing.T) {
	builder, _, run := buildHeuristicRequest(t, "1/(exp(2*x)+exp(x)+1)")
	before := fieldConstantsFingerprint(builder.Field)
	res, ok := run()
	if !ok || res == nil {
		t.Fatal("the heuristic declined this row; the test needs an answer to reject")
	}
	if fieldConstantsFingerprint(builder.Field) == before {
		t.Fatal("the answer needed no constant; the test proves nothing")
	}
	res.discard()
	if after := fieldConstantsFingerprint(builder.Field); after != before {
		t.Fatalf("discard left the request's field changed\nbefore: %s\nafter:  %s", before, after)
	}
}

// An attempt that succeeds keeps the constants its answer names.
func TestParallelRischSuccessKeepsTheConstantsOfItsAnswer(t *testing.T) {
	rows := []string{
		"1/(exp(2*x)+exp(x)+1)",
		"1/(exp(2*x)+1)",
		"exp(x)/(exp(2*x)+2)",
	}
	kept := 0
	for _, expr := range rows {
		builder, _, run := buildHeuristicRequest(t, expr)
		res, ok := run()
		if !ok || res == nil {
			t.Logf("%s: the heuristic declined", expr)
			continue
		}
		formatted, fok := formatParallelRischPipelineResult(res, "x")
		if !fok {
			t.Fatalf("%s: the accepted result did not format", expr)
		}
		if builder.Field.HasAlgebraicConstants() {
			kept++
		}
		t.Logf("%s -> %s (constants: %s)", expr, formatted, fieldConstantsFingerprint(builder.Field))
	}
	if kept == 0 {
		t.Fatalf("no successful attempt kept an algebraic constant; the test has no row that exercises it")
	}
}

// The defect needs no algebraic extension. On this row the heuristic adjoined sqrt(-16) for the
// factor x^2+4 and the pipeline did not take an answer from it; the pipeline's own Integrate then
// ran over Q(sqrt(-16)) and found nothing, where over Q it integrates the row. It was reported
// undecided.
func TestParallelRischDeclineKeepsATranscendentalAnswer(t *testing.T) {
	o, err := IntegrateExpr(hebischRowOverXSquaredPlusFour, "x", nil)
	if err != nil || o == nil {
		t.Fatalf("IntegrateExpr: outcome %v, error %v", o, err)
	}
	if o.Status != IntegrationStatusSuccess || isNonElementaryOutputString(o.Formatted) {
		t.Fatalf("want an antiderivative, got %s: %s", o.Status, o.Formatted)
	}
	if ver := VerifyByDifferentiation(hebischRowOverXSquaredPlusFour, o.Formatted, "x"); !ver.Certifies() {
		t.Fatalf("%s is not verified as an antiderivative: %+v", o.Formatted, ver)
	}
	// The second pass found the answer itself; the rule that puts a verified core answer back
	// (exact_core_answer_kept.go) did not have to act.
	if traceHasStep(o, exactCoreAnswerKeptStep) {
		t.Fatal("the second pass lost the answer and the service put the core's back: the heuristic's constants were left on the request's field")
	}
}
