package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica, RUBI audit): ∫(1+x⁴)^(3/4)/(2+x⁴)² dx returned
// "Non-elementary integral" though it is pseudo-elliptic: the exact pullback
// t = x/(1+x⁴)^(1/4) (dt = dx/(1+x⁴)^(5/4)) maps it to ∫dt/(2−t⁴)², rational in t.
// Two pieces were missing:
//
//  1. tryIntegrateChebyshevRadicalPullback — Chebyshev's third integrability case
//     ((m+1)/n + p ∈ ℤ) for ∫x^m·(a+bxⁿ)^(r/n)·N(xⁿ)/D(xⁿ) dx via t = x/y, wired as a
//     last-resort service fallback and gated by the numeric derivative check.
//
//  2. tryFormatMixedPairBiquadraticResidueRealForm — residue quartics z⁴+Bz²+C with
//     C < 0 have a REAL pair ±p and an IMAGINARY pair ±iq (not two conjugate pairs), and
//     previously fell to the complex splitting-field expansion with sqrt(-1) constants
//     that no real verifier could accept; the mixed fold p·log(A(p)/A(−p)) −
//     2q·arctan(q·G/H) is exactly RUBI's atanh+arctan pairing for t⁴−c residues.
var chebyshevRadicalPullbackCases = []struct {
	integrand string
	wantSub   string
}{
	{"(1+x^4)^(3/4)/(2+x^4)^2", "arctan"}, // RUBI audit reproducer (atanh spelled as log)
	{"x^2/((1+x^3)^(1/3)*(2+x^3))", ""},   // n=3 sibling (m=2, r=-1, W=1)
	{"(1+x^4)^(3/4)", "arctan"},           // pure binomial third case (m=0, r=3)
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range chebyshevRadicalPullbackCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("chebyshev-radical-pullback", tc.integrand), func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.integrand, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
			}
			if strings.Contains(got, "sqrt(-1)") || strings.Contains(got, "sqrt(-(1)") {
				t.Fatalf("primitive for %q carries complex splitting-field constants: %.200s", tc.integrand, got)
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

func TestChebyshevRadicalPullback(t *testing.T) {
	for _, tc := range chebyshevRadicalPullbackCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("chebyshev-radical-pullback", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
