package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for Ferratica-jrwc: single-radical algebraic integration of high-genus
// radicands hung inside van Hoeij LLL factor recombination — the exact-rational Gram-Schmidt
// coefficients exploded in bit-size on the degree-14, 4-modular-factor norm polynomial from
// sqrt(1+x^2+x^4+x^6). Univariate factorizations with few modular factors now use exact
// classical (Zassenhaus) subset recombination (recombineFactorsBruteForce), which avoids LLL
// entirely and is correctness-preserving (a subset is accepted only when its balanced product
// exactly divides f over Z). These integrands must return (bounded), correctly.
var singleRadicalHighGenusCases = []string{
	"sqrt(1+x^2+x^4+x^6)",   // deg-6 hyperelliptic radicand (was an infinite hang)
	"sqrt((1+x^2)*(1+x^4))", // same curve, product form
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
func init() {
	for _, expr := range singleRadicalHighGenusCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("single-radical-high-genus", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("empty result for %q", expr)
			}
			// These hyperelliptic integrals are non-elementary; the engine must say so
			// (or return a verified special-function/elementary form), never hang.
			if !IsNoElementaryAnswerOutput(got) {
				if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
					t.Fatalf("unverified non-non-elementary result for %q: %q", expr, got)
				}
			}
		})
	}
}

func TestSingleRadicalHighGenus_NoHang(t *testing.T) {
	for _, expr := range singleRadicalHighGenusCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("single-radical-high-genus", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestBruteForceRecombination_FactorsCorrectly(t *testing.T) {
	cases := []struct {
		name    string
		poly    *PolyOverField
		factors int // number of non-constant irreducible factors expected
	}{
		{"x^2-1", polyFromIntCoeffs("x", -1, 0, 1), 2},              // (x-1)(x+1)
		{"x^4-1", polyFromIntCoeffs("x", -1, 0, 0, 0, 1), 3},        // (x-1)(x+1)(x^2+1)
		{"x^2+1 (irreducible)", polyFromIntCoeffs("x", 1, 0, 1), 1}, // irreducible
		{"x^4+1 (irreducible/Q)", polyFromIntCoeffs("x", 1, 0, 0, 0, 1), 1},
		{"(x^2+1)(x^2+2)", polyFromIntCoeffs("x", 2, 0, 3, 0, 1), 2}, // x^4+3x^2+2
		{"x^6-1", polyFromIntCoeffs("x", -1, 0, 0, 0, 0, 0, 1), 4},   // (x-1)(x+1)(x^2+x+1)(x^2-x+1)
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			fs, err := FactorUnivariateQ(tc.poly)
			if err != nil {
				t.Fatalf("FactorUnivariateQ(%s) error: %v", tc.name, err)
			}
			nonConst := 0
			prod := NewPolyOverFieldConst(rationalOne)
			for _, f := range fs {
				if f != nil && f.Degree() > 0 {
					nonConst++
				}
				if f != nil {
					prod = prod.Mul(f)
				}
			}
			if nonConst != tc.factors {
				t.Fatalf("%s: expected %d irreducible factors, got %d (%v)", tc.name, tc.factors, nonConst, fs)
			}
			// Product of factors must equal the input up to a nonzero rational constant.
			if q, rem, derr := PolyDivide(tc.poly, prod); derr != nil || rem == nil || !rem.IsZero() || q == nil || q.Degree() != 0 {
				t.Fatalf("%s: product of factors does not divide back to a constant (rem=%v, q=%v, err=%v)", tc.name, rem, q, derr)
			}
		})
	}
}
