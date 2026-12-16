package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// TestPolyMVIsShiftedLinearPower pins the exact (x-a)^k recognition the genus-0 certificate
// relies on (verified by reconstruction, never a false positive).
func TestPolyMVIsShiftedLinearPower(t *testing.T) {
	x := NewPolyVar("x")
	mk := func(a int64, k int) *PolyMV {
		return polyMVPow(x.Sub(NewPolyConst(big.NewRat(a, 1))), k)
	}
	cases := []struct {
		p     *PolyMV
		wantA *big.Rat
		wantK int
		ok    bool
	}{
		{mk(-1, 2), big.NewRat(-1, 1), 2, true},                       // (x+1)^2 — the genus-0 corpus radicand
		{mk(2, 3), big.NewRat(2, 1), 3, true},                         // (x-2)^3
		{mk(0, 4), big.NewRat(0, 1), 4, true},                         // x^4 (bare variable: still a shifted power with a=0)
		{x.Mul(x).Add(NewPolyConst(big.NewRat(1, 1))), nil, 0, false}, // x^2+1: not a shifted power
		{x.Mul(x).Add(x), nil, 0, false},                              // x(x+1): two distinct roots
	}
	for i, tc := range cases {
		a, k, ok := polyMVIsShiftedLinearPower(tc.p, "x")
		if ok != tc.ok {
			t.Fatalf("case %d: ok=%v want %v", i, ok, tc.ok)
		}
		if ok && (a.Cmp(tc.wantA) != 0 || k != tc.wantK) {
			t.Fatalf("case %d: got a=%v k=%d, want a=%v k=%d", i, a, k, tc.wantA, tc.wantK)
		}
	}
}

// TestShiftedLinearPowerRadicalFamily is the end-to-end regression for the plan-R1.2 genus-0
// certificate: integrands whose fractional powers share one shifted linear base reduce by the
// exact substitution u = (x-a)^(1/q) to rational integrals. Explicit results are verified by
// differentiation/numerically inside the candidate; compact root-sum results carry the exact
// rational core's certificate (and their log arguments are genuine curve functions involving
// the radical — the branch-aware shape, in contrast to the ywmd branch-blind bug).
var shiftedLinearPowerRadicalCases = []struct {
	expr        string
	wantRootSum bool
	wantPiece   string // substring that must appear
}{
	// The R1.0 genus-0 corpus piece ((1+x)^2 under a cube root), expanded radicand form.
	// Ferratica-23vv: the old pin "(x + 1)^(1/3)" was the flattened sheet
	// ((1+x)^2)^(1/3) -> (x+1)^(2/3), refuted at 256 bits by the rendered verifier
	// (Corless-Jeffrey Thm 5: (z^2)^(1/3) = z^(2/3) only where K(2 ln z) = 0). An empty
	// wantPiece means: the flattened piece must NOT appear, and the rendered verifier must not
	// report a Mismatch (see the case body).
	{"(1/(x^2+x+2))*((x^2+2*x+1))^(1/3)", true, ""},
	// Same, factored form: answered in the integrand's own radical.
	{"((1+x)^2)^(1/3)/(x^2+x+2)", true, "((x + 1)^2)^(1/3)"},
	// Shifted cube root with an explicit, fully verified primitive.
	{"1/((x-2)^(1/3)+1)", false, "log(1 + cbrt(x - 2))"},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range shiftedLinearPowerRadicalCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("shifted-linear-power-radical", tc.expr), func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if strings.TrimSpace(res) == "" {
				t.Fatalf("integration returned an empty result for %q", tc.expr)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("wrongly reported non-elementary (genus-0 family): %.140s", res)
			}
			if tc.wantRootSum != strings.Contains(res, "Σ") {
				t.Fatalf("root-sum form mismatch (want Σ=%v): %.140s", tc.wantRootSum, res)
			}
			if !strings.Contains(res, tc.wantPiece) {
				t.Fatalf("missing %q in %.160s", tc.wantPiece, res)
			}
			if tc.wantRootSum {
				if strings.Contains(res, "(x + 1)^(1/3)") {
					t.Fatalf("shipped the flattened, branch-inexact sheet (x + 1)^(1/3): %.160s", res)
				}
				if v := verifyRenderedRootSumNumeric(tc.expr, res, "x"); v == renderedMismatch {
					t.Fatalf("rendered root sum is refuted (D(answer) != integrand on C): %.160s", res)
				}
			}
			if !tc.wantRootSum {
				// Explicit results must verify end-to-end here too (defense in depth for
				// the back-substitution seam; see the SubstituteString bug bead).
				parsed, errs := parser.Parse(tc.expr)
				if len(errs) > 0 || parsed == nil {
					t.Fatalf("parse failed")
				}
				if ver := VerifyByDifferentiation(tc.expr, res, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
					if !separableRadicalNumericallyVerifies(res, parsed, "x") {
						t.Fatalf("explicit result failed verification: %.160s", res)
					}
				}
			}
		})
	}
}

func TestShiftedLinearPowerRadicalFamily(t *testing.T) {
	for _, tc := range shiftedLinearPowerRadicalCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("shifted-linear-power-radical", tc.expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestShiftedLinearPowerMixedShiftsDecline(t *testing.T) {
	parsed, errs := parser.Parse("(x-1)^(1/3) + (x-2)^(1/3)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	if res, ok := tryIntegrateShiftedLinearPowerRadical(parsed, "x"); ok {
		t.Fatalf("mixed shifts must decline the genus-0 route, got %.100s", res)
	}
}
