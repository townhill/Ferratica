package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-cwlz): three related defects around the trig-carrier
// route and the Trager integral-basis machinery, surfaced by a RUBI Timofeev audit.
//
//  1. HARD ERRORS instead of declines: ∫sqrt(cot(2x)/cot(x)) and
//     ∫(−cos(2x)+2tan²x)/(cos²x·(tan x·tan 2x)^(3/2)) aborted the whole cascade with
//     "failed to compute integral basis: … evalAtInfinity: leading coefficient at
//     infinity is not a nonzero rational constant" — a typed representation
//     limitation (unharmonized tan(2x) beside tan(x) in the curve's coefficients)
//     that must degrade to the conservative non-elementary remainder so later routes
//     can answer (isIntegralBasisIterationFailure now classifies it).
//
//  2. GLOBAL SIGN LOSS through the certified carrier: normalizeSqrtRationalRadicands
//     emitted the square-extracted prefactor S/D with the squarefree assembly's
//     arbitrary orientation; for sqrt(cot(2x)/cot(x)) the ratio was the CONSTANT −1/2
//     and the certified tan-chart primitive shipped exactly negated. Constant ratios
//     are now emitted as |k|, and the numeric derivative gate always gets the final
//     word over the transformed-field certificate whenever it can sample (the
//     certificate alone decides only when the gate abstains — formally complex
//     branches with no real samples).
//
//  3. BRANCH-OBSTRUCTED single-shot absorption: (−2cot²x+sin x)/(1+5tan²x)^(3/2)
//     mixes an even-even term with an odd-in-sin term; no single chart absorbs both
//     globally (the tan chart writes sin = u/√(1+u²), valid only for cos > 0), and the
//     previously shipped certified answer differentiated wrongly on cos < 0. The route
//     now splits the numerator into exact parity groups (a term rearrangement, no
//     CAS), integrates each group with its naturally global chart (even-even → tan,
//     odd-sin → u = cos with the sign(u) = sqrt(u²)/u carrier orbit), and verifies the
//     assembled sum against the ORIGINAL integrand.
//
// Every case asserts a numerically VERIFIED primitive — "not non-elementary" alone
// would re-enshrine the branch-wrong emissions this regression exists to prevent.
func TestTrigCarrierBranchSoundness(t *testing.T) {
	cases := []string{
		"sqrt(cot(2*x)/cot(x))", // cwlz B: was hard error + negated candidate
		"(-cos(2*x)+2*tan(x)^2)/(cos(x)^2*(tan(x)*tan(2*x))^(3/2))", // cwlz A: was hard error
		"sqrt(tan(x)*tan(2*x))", // sibling (Timofeev l.455): must stay solved
		// Mixed parity end-to-end: previously shipped a certified answer that
		// differentiated wrongly for cos x < 0; after the branch-soundness fixes it
		// briefly HUNG here instead (the split primitive's sign-carrier spelling sent
		// verifyHeuristicAfterExactCore into an unbounded FieldBuilder tower rebuild —
		// |f| is not in the rational tower, so that verification is now skipped and
		// the branch-safe numeric gate is authoritative).
		"(-2*cot(x)^2+sin(x))/(1+5*tan(x)^2)^(3/2)",
		"sin(x)/(1+5*tan(x)^2)^(3/2)", // odd-sin term alone: sign(cos) carrier spelling
		// Even-even term alone (Ferratica-ee1r): its Euler-chart primitive left
		// a 177KB SimplifyString'd derivative-difference whose in-field zero check
		// ground unboundedly in dense multivariate GCDs — the advisory verifier now
		// declines past structural size caps instead (verificationZeroTextMaxLen /
		// verificationFieldBuildMaxNodes) and the verified answer ships promptly.
		"-2*cot(x)^2/(1+5*tan(x)^2)^(3/2)",
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(integrand, "x")
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			var got string
			select {
			case got = <-done:
			case <-time.After(parallelLoadTimeout(150 * time.Second)):
				t.Fatalf("IntegrateString(%q) did not terminate", integrand)
			}
			if strings.HasPrefix(got, "ERR:") {
				t.Fatalf("hard integration error for %q: %s (the integral-basis limitation must degrade to a decline)", integrand, got)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", integrand, got)
			}
			if verifyAntiderivativeNumericVerdict(integrand, got, "x", nil) == numericDerivativeFail {
				t.Fatalf("primitive for %q decisively fails the numeric derivative check: %q", integrand, got)
			}
		})
	}
}

// Mixed-parity absorption (defect 3) is pinned at the ROUTE level, mirroring the
// corpus suite: through the full cascade this family first hits a pre-existing
// FieldBuilder expansion grind in the exact core (minutes before the carrier stage is
// reached — tracked separately in Ferratica beads), which is independent of
// the branch-soundness fixes under test here. The route must now produce a VERIFIED
// primitive for both the mixed integrand (parity split + per-chart absorption) and
// its odd-sin component alone (sign(u) carrier orbit) — the mixed case previously
// shipped a certified answer that differentiated wrongly for cos x < 0.
func TestTrigCarrierMixedParitySplit(t *testing.T) {
	cases := []string{
		"(-2*cot(x)^2+sin(x))/(1+5*tan(x)^2)^(3/2)", // was shipped branch-wrong pre-fix
		"sin(x)/(1+5*tan(x)^2)^(3/2)",               // odd-sin part: sign(cos) carrier orbit
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			expr, err := parseStandaloneExpr(integrand)
			if err != nil || expr == nil {
				t.Fatalf("parse %q: %v", integrand, err)
			}
			got, ok := tryIntegrateTrigOddCofactorSubstitution(expr, "x")
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("trig-carrier route declined %q", integrand)
			}
			if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
				t.Fatalf("primitive for %q failed the numeric derivative check: %q", integrand, got)
			}
		})
	}
}

// The quartic-root trig radical (Timofeev, cwlz case C) regressed to "Non-elementary"
// in an earlier audit build and is pinned here end-to-end with full verification: the
// tan odd-cofactor image is rational in w = cos²x with a SINGLE linear radicand
// (4−5w)^(1/4), so the t = (4−5w)^(1/4) pullback rationalizes it completely.
func TestQuarticRootTrigRadicalPinned(t *testing.T) {
	integrand := "(5*cos(x)^2-sqrt(-1+5*sin(x)^2))*tan(x)/((-1+5*sin(x)^2)^(1/4)*(2+sqrt(-1+5*sin(x)^2)))"
	done := make(chan string, 1)
	go func() {
		r, err := IntegrateString(integrand, "x")
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- r
	}()
	var got string
	select {
	case got = <-done:
	case <-time.After(parallelLoadTimeout(180 * time.Second)):
		t.Fatalf("IntegrateString(%q) did not terminate", integrand)
	}
	if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" ||
		IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected an elementary primitive for %q, got %q", integrand, got)
	}
	if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
		t.Fatalf("primitive for %q failed the numeric derivative check: %q", integrand, got)
	}
}
