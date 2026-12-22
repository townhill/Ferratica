package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// TestParallelRischHeuristic_DeclinesRadicalFunctionTowers pins the parallel-Risch contract for
// algebraic towers: the heuristic DECLINES any field containing a radical FUNCTION of x
// (parallelRischFieldHasRadicalFunction), and the dedicated radical candidates plus the exact
// algebraic core own those integrands end-to-end.
//
// History: this file originally asserted the opposite (Phase 4 succeeding on sqrt towers, from
// "Add algebraic closure support for parallel Risch"). That capability proved unsound: the
// Phase-4 ansatz dense solve does exact RationalFunc elimination whose multivariate PolyMV-GCD
// work is unbounded over radical-function entries, and it HUNG on inputs as small as
// sqrt(x)/(x^5-1) and the RUBI P1 1/((-1)/x^(1/3)+sqrt(x)) (2026-06-10). Per the never-hang
// mandate the heuristic now declines these fields; end-to-end integration of every input below
// still succeeds and verifies (also asserted here), so no user-facing coverage is lost.
func TestParallelRischHeuristic_DeclinesRadicalFunctionTowers(t *testing.T) {
	tcs := []struct {
		expr string
	}{
		{expr: "sqrt(x)"},
		{expr: "1/sqrt(x)"},
		{expr: "sqrt(x)/x"},
		{expr: "sqrt(x)/(x^5-1)"}, // the small input the Phase-4 dense solve hung on
	}

	for _, tc := range tcs {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("Parse(%q): %v", tc.expr, errs[0])
		}

		builder := NewFieldBuilder("x")
		rf, err := builder.BuildNormalized(parsed)
		if err != nil {
			t.Fatalf("BuildNormalized(%q): %v", tc.expr, err)
		}
		if !fieldHasExtensionType(builder.Field, ExtensionAlgebraic) {
			t.Fatalf("expected algebraic extension for %q", tc.expr)
		}
		if !parallelRischFieldHasRadicalFunction(builder.Field) {
			t.Fatalf("expected %q to be classified as a radical-function tower", tc.expr)
		}

		// Phase 4 must decline the radical-function field (never-hang contract).
		if v, _, ok := tryParallelIntegratePhase4(rf, builder.Field, time.Time{}); ok && v != nil && !v.IsZero() {
			t.Fatalf("tryParallelIntegratePhase4(%q, time.Time{}): expected the radical-function decline", tc.expr)
		}

		// End-to-end the integrand must still integrate and verify via the dedicated routes.
		res, ierr := IntegrateString(tc.expr, "x", NoOpTracer{})
		if ierr != nil || strings.TrimSpace(res) == "" {
			t.Fatalf("IntegrateString(%q) failed end-to-end: %q err=%v", tc.expr, res, ierr)
		}
		if IsNoElementaryAnswerOutput(res) {
			t.Fatalf("%q wrongly reported non-elementary end-to-end: %q", tc.expr, res)
		}
		// Large answers (sqrt(x)/(x^5-1) returns ~19k chars of nested-root log constants) make
		// the symbolic differentiation verifier itself run for minutes; verify those by the
		// branch-safe numeric finite difference only, exactly as the radical routes do.
		if len(res) <= 1000 {
			if ver := VerifyByDifferentiation(tc.expr, res, "x"); ver != nil && ver.Valid && !ver.IsSkipped() {
				continue
			}
		}
		if !separableRadicalNumericallyVerifies(res, parsed, "x") {
			t.Fatalf("end-to-end result for %q failed verification: %.120s", tc.expr, res)
		}
	}
}

// TestParallelRischHeuristic_ConstantRadicalsStillAllowed pins the exemption: algebraic
// CONSTANTS (minimal polynomial independent of x, e.g. sqrt(2)) are NOT radical functions and
// must not trigger the Phase-4 radical decline.
func TestParallelRischHeuristic_ConstantRadicalsStillAllowed(t *testing.T) {
	parsed, errs := parser.Parse("sqrt(2)*exp(x)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs[0])
	}
	builder := NewFieldBuilder("x")
	if _, err := builder.BuildNormalized(parsed); err != nil {
		t.Fatalf("BuildNormalized: %v", err)
	}
	if parallelRischFieldHasRadicalFunction(builder.Field) {
		t.Fatalf("sqrt(2) is an algebraic constant and must not be classified as a radical function (field %v)", builder.Field)
	}
}
