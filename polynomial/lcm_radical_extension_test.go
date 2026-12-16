package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// TestBaseVarPurePowerExponent pins the combined-exponent recognition the extended LCM-radical
// route relies on: pure powers of the bare variable, including nested forms.
//
// Ferratica-23vv (final round, item 5a): flattening a NESTED power (x^v)^w to x^(v*w) is exact on
// every region only when the outer exponent w is an integer or the inner exponent v lies in (-1, 1]
// (Corless-Jeffrey 1996 Thm 1, p.30: (z^v)^w = z^(v*w) * exp(2*pi*i*w*K(v ln z)), K = 0 on all of C iff
// -1 < v <= 1). The former rows (x^5)^(1/6) -> 5/6 and sqrt(x^3) -> 3/2 flattened with v = 5 and v = 3 and
// differ from x^(5/6) and x^(3/2) by a root of unity for Re x < 0 (witness: at x = -6.3+0.1i,
// (x^5)^(1/6) = x^(5/6) * exp(2*pi*i*(1/6)*K) with K = -2; confirmed by the 256-bit refuter), so they
// are wantOK=false and the whole LCM route declines them (the other routes answer in the integrand's own
// radical). Follow-up bead for a proper branch factor on the LCM substitution: Ferratica-23vv.
func TestBaseVarPurePowerExponent(t *testing.T) {
	cases := []struct {
		expr   string
		p, q   int
		wantOK bool
	}{
		{"x", 1, 1, true},
		{"x^(1/3)", 1, 3, true},
		{"x^(7/6)", 7, 6, true},
		{"x^(-1/3)", -1, 3, true},
		{"(x^5)^(1/6)", 0, 0, false}, // v = 5 not in (-1, 1], w not an integer
		{"sqrt(x)", 1, 2, true},
		{"sqrt(x^3)", 0, 0, false},        // v = 3 not in (-1, 1]
		{"(x^2)^(1/4)", 0, 0, false},      // v = 2: differs from x^(1/2) by a sign for Re x < 0
		{"(x^(-1))^(1/2)", 0, 0, false},   // v = -1 not in (-1, 1] (Aslaksen sqrt(1/z), p.32)
		{"(x^(3/2))^2", 3, 1, true},       // w is an integer: exact for every v
		{"(x^(-1/2))^(1/3)", -1, 6, true}, // v = -1/2 in (-1, 1]
		{"(x^(1/2))^(1/3)", 1, 6, true},
		{"x^y", 0, 0, false},
		{"(1+x)^(1/2)", 0, 0, false},
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse failed for %q: %v", tc.expr, errs)
		}
		p, q, ok := baseVarPurePowerExponent(parsed, "x")
		if ok != tc.wantOK || (ok && (p != tc.p || q != tc.q)) {
			t.Fatalf("%q: got %d/%d ok=%v, want %d/%d ok=%v", tc.expr, p, q, ok, tc.p, tc.q, tc.wantOK)
		}
	}
}

// TestLCMRadicalSingleHigherIndexFamily is the regression for the monomial-radicand piece
// family (Ferratica-gyl2 A3 / 6g3n follow-up): single higher-index and nested
// fractional powers of the bare variable now take the exact Trager Appendix A.1 LCM
// substitution u = x^(1/q) to a rational integral with the canonical residue root-sum, instead
// of routing into the algebraic integrator whose degree-q*k residue polynomials exceed the van
// Hoeij recombination budget (x^(7/6)/(x^5-1): degree-30 residue polynomial, 30 modular
// factors — previously a hang, then a wrong "non-elementary" verdict after the bounded-LLL
// iteration guard).
var lcmRadicalSingleHigherIndexCases = []struct {
	expr        string
	wantRootSum bool
}{
	{"(1/(x^5-1))*x^(7/6)", true},
	{"(x^2/(x^5-1))*(x^5)^(1/6)", true},
	{"(1/(x^5-1))*x^(1/3)", true},
	{"x/(1+x^(1/2)+x^(1/3)+x^(1/4))", true}, // the original lcm regression case
	{"1/((-1)/x^(1/3)+sqrt(x))", false},     // RUBI P1: explicit closed form
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range lcmRadicalSingleHigherIndexCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("lcm-radical-single-higher-index", tc.expr), func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if strings.TrimSpace(res) == "" {
				t.Fatalf("integration returned an empty result for %q", tc.expr)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("wrongly reported non-elementary (elementary by u=x^(1/q)): %.120s", res)
			}
			if tc.wantRootSum && !strings.Contains(res, "Σ") && !strings.Contains(res, "log(") {
				t.Fatalf("expected residue root-sum or log form, got %.120s", res)
			}
		})
	}
}

func TestLCMRadicalSingleHigherIndexFamily(t *testing.T) {
	for _, tc := range lcmRadicalSingleHigherIndexCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("lcm-radical-single-higher-index", tc.expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestLCMRadicalLoneSquareRootStillDeclines(t *testing.T) {
	parsed, errs := parser.Parse("sqrt(x)/(x^5-1)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	if res, ok := tryIntegrateLCMRadicalBaseVar(parsed, "x"); ok {
		t.Fatalf("lone sqrt must decline the LCM route, got %.80s", res)
	}
}
