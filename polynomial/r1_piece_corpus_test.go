package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// TestSuperellipticGenus validates the Riemann-Hurwitz genus formula for y^D = M(x) against
// textbook values, including non-squarefree radicands, pure powers (genus 0 — consistent with
// the monomial-radicand complete certificate), and reducible-model detection.
func TestSuperellipticGenus(t *testing.T) {
	cases := []struct {
		expr  string
		D     int
		genus int
		irr   bool
	}{
		{"x^3 - x", 2, 1, true},             // elliptic
		{"x^4 + 3*x^2 + 2", 2, 1, true},     // (1+x^2)(2+x^2)
		{"x^5 - 1", 2, 2, true},             // hyperelliptic g=2
		{"x^6 + x^4 + x^2 + 1", 2, 2, true}, // jrwc family
		{"x^2 + 1", 3, 1, true},             // cubic radical of a quadratic
		{"x^3 + x^2 + x + 1", 3, 1, true},   // (1+x)(1+x^2)
		{"x^4 + 2*x^2 + 1", 3, 1, true},     // (1+x^2)^2 under a cube root
		{"x^2 + 2*x + 1", 3, 0, true},       // (1+x)^2 under a cube root: genus 0
		{"x^5", 6, 0, true},                 // pure power: genus 0
		{"x^4 + 2*x^2 + 1", 2, 0, false},    // (1+x^2)^2 under sqrt: REDUCIBLE model
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", tc.expr, errs)
		}
		builder := NewFieldBuilder("x")
		rf, err := builder.BuildNormalized(parsed)
		if err != nil || rf == nil || rf.Num == nil {
			t.Fatalf("build %q: %v", tc.expr, err)
		}
		pof := convertPolyMVToPolyOverField(rf.Num, "x")
		g, irr, gerr := SuperellipticGenus(tc.D, pof)
		if !tc.irr {
			if gerr != nil || irr {
				t.Fatalf("%q D=%d: expected reducible-model flag, got g=%d irr=%v err=%v", tc.expr, tc.D, g, irr, gerr)
			}
			continue
		}
		if gerr != nil || !irr || g != tc.genus {
			t.Fatalf("%q D=%d: genus=%d irr=%v err=%v, want genus=%d irreducible", tc.expr, tc.D, g, irr, gerr, tc.genus)
		}
	}
}

// TestR1PieceCorpusDecisionGate pins the R1.0 decision-gate accounting (plan
// implementation_plan_research_grade_certificates_knapsack_cyclotomic.md §R1.0): the A3
// compositum corpus declines exactly five pieces whose curves fit the algebraic model budget
// (all genus-1 after the genus-0 shifted-linear-power certificate), so plan R1 has a real
// decidable surface; the two out-of-budget
// declines are the mixed 2x3 cross pieces (genus 3, models 42 and 66). If a route change
// shifts these counts, re-run the R1 decision analysis before adjusting the expectations.
func TestR1PieceCorpusDecisionGate(t *testing.T) {
	summary := r1PieceCorpus()
	if len(summary.Entries) < 10 {
		t.Fatalf("corpus unexpectedly small: %d entries", len(summary.Entries))
	}
	if summary.DeclinedInBudget != 4 {
		t.Fatalf("declined_in_budget=%d want 4\n%s", summary.DeclinedInBudget, R1PieceCorpusString())
	}
	if summary.DeclinedOutOfBudget != 2 {
		t.Fatalf("declined_out_of_budget=%d want 2\n%s", summary.DeclinedOutOfBudget, R1PieceCorpusString())
	}
	if summary.GenusZeroDeclined != 0 {
		t.Fatalf("genus0_declined=%d want 0 (the genus-0 piece has the shifted-linear-power certificate)\n%s", summary.GenusZeroDeclined, R1PieceCorpusString())
	}
	for _, e := range summary.Entries {
		if (e.Gate == r1GateCrossDegree || e.Gate == r1GateCertBudget) && e.FitsBudget && e.Genus > 1 {
			t.Fatalf("in-budget declined piece with genus > 1 (%+v): the R1.3 genus-1 plan no longer suffices", e)
		}
	}
	report := R1PieceCorpusString()
	for _, want := range []string{"r1_piece_corpus:", "single_radical_cert_budget", "cross_radical_degree_gate", "genus=1"} {
		if !strings.Contains(report, want) {
			t.Fatalf("report missing %q:\n%s", want, report)
		}
	}
}
