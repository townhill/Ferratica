package polynomial

import (
	"testing"

	"ferratica/parser"
)

func candidateKeySet(cands []Candidate) map[string]bool {
	out := make(map[string]bool, len(cands))
	for _, c := range cands {
		out[c.Key] = true
	}
	return out
}

func TestGenerateCandidates_ExpPolynomialExample(t *testing.T) {
	parsed, errs := parser.Parse("x*exp(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := candidateKeySet(GenerateCandidates(parsed, "x"))

	// para.md Step B example expects these to be present (at least).
	wantAny := [][]string{
		{"1"},
		{"x"},
		{"(exp x)"},
		{"(* x (exp x))", "(* (exp x) x)"},
	}
	for _, alts := range wantAny {
		found := false
		for _, w := range alts {
			if got[w] {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected candidate among %v; got keys=%v", alts, got)
		}
	}
}

func TestGenerateCandidates_ExpTimesTrigIncludesCoupledTerms(t *testing.T) {
	parsed, errs := parser.Parse("exp(x)*sin(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := candidateKeySet(GenerateCandidates(parsed, "x"))

	// Ensure we include both sin and cos kernels, and mixed products exp*sin and exp*cos.
	wantAny := [][]string{
		{"(sin x)"},
		{"(cos x)"},
		{"(* (exp x) (sin x))", "(* (sin x) (exp x))"},
		{"(* (exp x) (cos x))", "(* (cos x) (exp x))"},
	}
	for _, alts := range wantAny {
		found := false
		for _, w := range alts {
			if got[w] {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected candidate among %v; got keys=%v", alts, got)
		}
	}
}

func TestGenerateCandidates_DenominatorQuotientSimplePower(t *testing.T) {
	parsed, errs := parser.Parse("1/x^2")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := candidateKeySet(GenerateCandidates(parsed, "x"))

	// Minimal denominator quotient heuristic: include 1/x^(2-1) = 1/x.
	if !got["(/ 1 (^ x 1))"] && !got["(/ 1 x)"] {
		t.Fatalf("expected 1/x candidate; got keys=%v", got)
	}
}

func TestGenerateCandidatesForParallelRisch_IncludesLogFromDenominator(t *testing.T) {
	parsed, errs := parser.Parse("1/x")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := candidateKeySet(GenerateCandidatesForParallelRisch(parsed, "x"))

	// 1/x suggests log(x).
	if !got["(log x)"] {
		t.Fatalf("expected log(x) candidate; got keys=%v", got)
	}
}

func TestGenerateCandidatesForParallelRisch_IncludesNestedLogFromFactor(t *testing.T) {
	parsed, errs := parser.Parse("1/(x*log(x))")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := candidateKeySet(GenerateCandidatesForParallelRisch(parsed, "x"))

	// 1/(x*log(x)) suggests log(log(x)).
	if !got["(log (log x))"] {
		t.Fatalf("expected log(log(x)) candidate; got keys=%v", got)
	}
}

func TestGenerateCandidatesForParallelRisch_IncludesLogFromNestedDivision(t *testing.T) {
	parsed, errs := parser.Parse("exp(x)+5/x")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := candidateKeySet(GenerateCandidatesForParallelRisch(parsed, "x"))

	// The derivative-combination pass needs log(x) even when 1/x is not the
	// top-level expression.
	if !got["(log x)"] {
		t.Fatalf("expected log(x) candidate from nested division; got keys=%v", got)
	}
}

func TestGenerateCandidatesForParallelRisch_AlgebraicPowerBasis(t *testing.T) {
	parsed, errs := parser.Parse("x^(1/6)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	got := candidateKeySet(GenerateCandidatesForParallelRisch(parsed, "x"))

	// For small algebraic/n-th-root kernels base^(p/q), we widen the power basis to include
	// θ^2..θ^{q-1} (capped). Here: θ = x^(1/6) so we should see x^(k/6) for k=2..5.
	wantAny := [][]string{
		{"(^ x 1/6)"},
		{"(^ x 1/3)"},
		{"(^ x 1/2)"},
		{"(^ x 2/3)"},
		{"(^ x 5/6)"},
	}
	for _, alts := range wantAny {
		found := false
		for _, w := range alts {
			if got[w] {
				found = true
				break
			}
		}
		if !found {
			t.Fatalf("missing expected candidate among %v; got keys=%v", alts, got)
		}
	}
}
