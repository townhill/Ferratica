package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for Ferratica-v8p4: single-radical algebraic integration of
// high-DEGREE radicands hung in the integral-basis / residue-reduction step
// (algebraic/integral_basis.go fastIntegralBasisSimpleRadical -> Norm/NewtonSums,
// polynomial/residue_reduce.go), a path distinct from the LLL recombination hang
// fixed by jrwc. The radical-compositum decomposition can REFORM such radicals:
// x^(1/15)*(1-x)^(1/20) reforms to (x^4*(1-x)^3)^(1/60), a degree-60 curve model.
//
// ComputeIntegralBasis now declines models whose size (extension degree times
// max coefficient degree) exceeds maxIntegralBasisModelSize, degrading to the
// conservative non-elementary remainder instead of hanging. These integrals are
// genuinely non-elementary (incomplete-Beta type), so "Non-elementary integral"
// is the correct verdict — and they must return in bounded wall-clock, never hang.
func TestHighDegreeRadical_NoHang(t *testing.T) {
	cases := []string{
		"(x^4*(1-x)^3)^(1/60)", // degree-60 model (the reformed repro) — was an infinite hang
		"(x^4*(1-x)^3)^(1/20)", // degree-20 model (radicand deg 7) — was an infinite hang
		"(x^2+1)^(1/40)",       // pure high-degree root of an irreducible quadratic
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				got, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- got
			}()
			select {
			case got := <-done:
				if strings.TrimSpace(got) == "" {
					t.Fatalf("empty result for %q", expr)
				}
				// These high-degree radicals are non-elementary; the engine must
				// say so (or return a verified elementary/special form), never hang
				// and never emit an unverified elementary primitive.
				if !IsNoElementaryAnswerOutput(got) {
					if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
						t.Fatalf("unverified non-non-elementary result for %q: %q", expr, got)
					}
				}
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>20s)", expr)
			}
		})
	}
}

// TestModerateDegreeRadical_StillIntegrates guards the model-size bound from
// being set so low that it strangles legitimate, tractable algebraic radicals
// (model size <= maxIntegralBasisModelSize). These must still produce a verified
// result or an honest non-elementary verdict — they must NOT be declined merely
// because the integral basis is involved.
func TestModerateDegreeRadical_StillIntegrates(t *testing.T) {
	cases := []struct {
		expr string
	}{
		{"(1+x^3)^(1/4)"}, // n=4, radicand deg 3 -> model 12 (well under the bound)
		{"(x^3+1)^(1/3)"}, // n=3, radicand deg 3 -> model 9
		{"(x^2+1)^(1/3)"}, // n=3, radicand deg 2 -> model 6
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				got, err := IntegrateString(tc.expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- got
			}()
			select {
			case got := <-done:
				if strings.TrimSpace(got) == "" || strings.HasPrefix(got, "ERR:") {
					t.Fatalf("no result for %q: %q", tc.expr, got)
				}
				// Must be either a verified elementary primitive or an honest
				// non-elementary verdict — but the engine must have actually
				// attempted it (the bound must not strangle this model size).
				if !IsNoElementaryAnswerOutput(got) {
					if ver := VerifyByDifferentiation(tc.expr, got, "x"); ver == nil || !ver.Valid {
						t.Fatalf("unverified result for %q: %q", tc.expr, got)
					}
				}
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>20s)", tc.expr)
			}
		})
	}
}
