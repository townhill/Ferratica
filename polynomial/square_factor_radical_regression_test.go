package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-sfz4, RUBI Timofeev audit): ∫(1/x+x)/√((x−2)(x+1)³) dx
// returned "Non-elementary integral" though the quartic radicand has the square factor
// (x+1)²: P = S²·Q with S = x+1, Q = x²−x−2, and the reduced sqrt-quadratic integrand
// verifies in milliseconds. Two independent gaps:
//
//  1. Nothing extracted polynomial square factors from sqrt radicands.
//     tryIntegrateSquareFactorRadicalReduction now decomposes P by Yun's algorithm,
//     rewrites sqrt(P) → ±S·sqrt(Q) (both sign branches — |S| = +S only where S ≥ 0,
//     and the verifier can only sample the radicand's domain inside its window),
//     integrates the reduced form, and also offers the sign-carrying candidate with
//     sqrt(Q) → sqrt(P)/(±S) (the original-radical spelling RUBI's references use);
//     every candidate must pass the branch-safe numeric derivative gate.
//
//  2. Ordering: suppressDefinitivelyWrongRadicalResult ran AFTER the last-resort
//     fallback chain, so a wrong heuristic candidate occupied outcome.Formatted while
//     the fallbacks' non-elementary gates were checked — masking the whole chain — and
//     was only wiped afterwards. The suppression now runs before the chain (and again
//     after it, idempotently).
var squareFactorRadicalCases = []struct {
	integrand string
	wantSub   string
}{
	{"(1/x+x)/sqrt((-2+x)*(1+x)^3)", "sqrt((-2 + x)*(x + 1)^3)"}, // RUBI audit reproducer (sign-carried form)
	{"x/sqrt((x-1)^2*(x^2+1))", ""},                              // square factor over positive quadratic
	{"1/sqrt((1+x)^3*(2+x))", ""},                                // cubic-times-linear
	{"sqrt((1+x)^2*(3-x))", ""},                                  // radical in the numerator
	{"1/sqrt(x^3+x^2)", ""},                                      // implicit square factor x^2*(x+1)
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range squareFactorRadicalCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("square-factor-radical", tc.integrand), func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.integrand, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
			}
			if tc.wantSub != "" && !strings.Contains(got, tc.wantSub) {
				t.Fatalf("primitive for %q = %q missing expected component %q", tc.integrand, got, tc.wantSub)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "x", nil) {
				t.Fatalf("primitive for %q = %q failed the numeric derivative check", tc.integrand, got)
			}
		})
	}
}

func TestSquareFactorRadicalReduction(t *testing.T) {
	for _, tc := range squareFactorRadicalCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("square-factor-radical", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
