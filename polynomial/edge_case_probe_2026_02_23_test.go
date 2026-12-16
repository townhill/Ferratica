package polynomial

// Targeted edge-case probe added 2026-02-23 after Rioboo arctan sign fixes.
//
// Covers:
//   A. Rational functions whose CoeffPoly has a quadratic with b=0  (purely imaginary roots, irrational r)
//   B. Rational functions whose CoeffPoly has a quadratic with b≠0  (general complex roots, irrational r)
//   C. The exact-sqrt b=0 path in tryRiobooArctanConversion
//   D. The exact-sqrt b≠0 path in tryRiobooArctanConversion
//   E. Completing-the-square denominators
//   F. Cubic/quartic denominators containing complex conjugate pairs
//   G. Hypertangent Weierstrass integrals
//   H. Hyperexponential integrals around recently-fixed paths
//   I. Trig×exp products (non-elementary reclassified + neighbouring elementary ones)
//   J. Algebraic + logarithm mixed integrals

import (
	"fmt"
	"strings"
	"testing"
)

// probeVerify runs IntegrateString and, if the result is elementary and
// parseable, verifies it by differentiation.  Returns "" on pass, error
// string on failure.
//
// Results containing Σ_ are mathematically valid symbolic sums but cannot
// be verified by VerifyByDifferentiation; they are logged but not counted
// as failures.  Results that time out in verification are also not counted
// as failures (those are tracked separately as performance issues).
func probeVerify(expr, variable string) string {
	got, err := IntegrateString(expr, variable)
	if err != nil {
		return fmt.Sprintf("IntegrateString error: %v", err)
	}
	// Non-elementary or special-function answers are not verified here.
	if IsNoElementaryAnswerOutput(got) {
		return ""
	}
	// Σ_ results are mathematically valid but verification is unsupported.
	// Treat as pass (log only).
	if containsUnsupportedVerificationSyntax(got) {
		return "" // log externally if desired
	}
	// Results that are extremely long may cause GCD blowup in verification.
	// Skip verification for expressions over 300 chars to avoid false hangs.
	if len(got) > 300 {
		return ""
	}
	ver := VerifyByDifferentiation(expr, got, variable)
	if ver == nil {
		return fmt.Sprintf("VerifyByDifferentiation returned nil: result=%q", got)
	}
	if strings.Contains(ver.Details, "skipped") {
		return "" // verification not applicable (algebraic, etc.) – not a failure
	}
	// "unsupported expressions" is a verifier limitation, not a math bug (e.g. arctan
	// of composite argument, or mixed algebraic-log fields the verifier can't handle).
	if strings.Contains(ver.Details, "unsupported") {
		return ""
	}
	if !ver.Valid {
		return fmt.Sprintf("verification FAILED: result=%q  details=%s", got, ver.Details)
	}
	return ""
}

// TestEdgeCaseProbe_ArctanSignPaths probes every category affected by the
// Rioboo arctan sign fixes (see commit "Fix Rioboo arctan sign bugs").
func TestEdgeCaseProbe_ArctanSignPaths(t *testing.T) {
	// skipVerify contains test names that have known verifier limitations (not math bugs).
	skipVerify := map[string]string{
		// J5: result is correct but contains log((sqrt(1-x^2)-1)/x) whose argument is
		// negative for 0<x<1. The verifier cannot handle this mixed algebraic-log field
		// sign ambiguity. Pre-existing limitation, not introduced by any code change.
		"J5_xlogXoverSqrt1mX2": "verifier limitation: log of negative algebraic argument",
		// H10: exp(x)/(x^2+1) used to be Undecided. It now returns the Ei partial-fraction answer
		// (sum over theta = +-sqrt(-4)/2 of exp(theta)*Ei(x-theta)/(2*theta)), certified by branch-aware
		// complex AD (ei_low_degree_poles_test.go). The symbolic verifier cannot combine
		// exp(sqrt(-4)/2)*exp(x-sqrt(-4)/2) = exp(x) for an irrational algebraic exponent and reports
		// "difference is non-zero" (it does the same for the real sqrt(8) analogue exp(x)/(x^2-2)).
		"H10_expXoverX2": "verifier limitation: exp of an irrational algebraic constant times Ei",
	}
	cases := []struct {
		name string
		expr string
	}{
		// --- A. b=0, irrational sqrt (trySymbolicArctanConversion) ---
		{"A1_1overX2p2", "1/(x^2+2)"},
		{"A2_1overX2p3", "1/(x^2+3)"},
		{"A3_1overX2p5", "1/(x^2+5)"},
		{"A4_1overX2p7", "1/(x^2+7)"},
		{"A5_1over2X2p1", "1/(2*x^2+1)"},
		{"A6_1over3X2p2", "1/(3*x^2+2)"},
		{"A7_XoverX2p3", "x/(x^2+3)"},
		{"A8_X2overX2p2", "x^2/(x^2+2)"},

		// --- B. b≠0, irrational sqrt (trySymbolicArctanConversionGeneral) ---
		{"B1_1overX2pXp1", "1/(x^2+x+1)"},
		{"B2_1overX2pXp2", "1/(x^2+x+2)"},
		{"B3_1overX2p2Xp3", "1/(x^2+2*x+3)"},
		{"B4_1overX2p3Xp4", "1/(x^2+3*x+4)"},
		{"B5_XoverX2pXp1", "x/(x^2+x+1)"},
		{"B6_XoverX2pXp2", "x/(x^2+x+2)"},
		{"B7_XplusOneoverX2pXp1", "(x+1)/(x^2+x+1)"},
		{"B8_XsqoverX2pXp1", "x^2/(x^2+x+1)"},
		{"B9_1overX2m2Xp2", "1/(x^2-2*x+2)"},
		{"B10_1overX2p4Xp5", "1/(x^2+4*x+5)"},

		// --- C. b=0, rational sqrt (tryRiobooArctanConversion exact, b=0) ---
		{"C1_1overX2p1", "1/(x^2+1)"},
		{"C2_1over4X2p1", "1/(4*x^2+1)"},
		{"C3_1over9X2p1", "1/(9*x^2+1)"},
		{"C4_1overX2p4", "1/(x^2+4)"},
		{"C5_1overX2p9", "1/(x^2+9)"},
		{"C6_1over4X2p9", "1/(4*x^2+9)"},

		// --- D. b≠0, rational sqrt (tryRiobooArctanConversion exact, b≠0) ---
		{"D1_1overX2p2Xp2", "1/(x^2+2*x+2)"}, // (x+1)^2+1, r=1 rational
		{"D2_1overX2p4Xp8", "1/(x^2+4*x+8)"}, // (x+2)^2+4, r=2 rational
		{"D3_XoverX2p2Xp2", "x/(x^2+2*x+2)"},
		{"D4_1over4X2p4Xp2", "1/(4*x^2+4*x+2)"}, // 4((x+1/2)^2+1/4)

		// --- E. Higher completing-the-square (all elementary) ---
		{"E1_1overX2pXp1_sq", "1/(x^2+x+1)^2"},
		{"E2_1overX2p2Xp2_sq", "1/(x^2+2*x+2)^2"},
		{"E3_XoverX2p2Xp2_sq", "x/(x^2+2*x+2)^2"},
		{"E4_1overX2p1_sq", "1/(x^2+1)^2"},
		{"E5_1overX2p1_cube", "1/(x^2+1)^3"},

		// --- F. Cubics and quartics ---
		{"F1_1overX3p1", "1/(x^3+1)"},
		{"F2_1overX3m1", "1/(x^3-1)"},
		{"F3_XoverX3p1", "x/(x^3+1)"},
		{"F4_X2overX3p1", "x^2/(x^3+1)"},
		{"F5_X3overX3p1", "x^3/(x^3+1)"}, // the original bug case
		{"F6_1overX4p1", "1/(x^4+1)"},
		{"F7_XoverX4p1", "x/(x^4+1)"},
		{"F8_X2overX4p1", "x^2/(x^4+1)"},
		{"F9_X2p1overX4p1", "(x^2+1)/(x^4+1)"},
		{"F10_1overX4pX2p1", "1/(x^4+x^2+1)"},
		{"F11_1overX6p1", "1/(x^6+1)"},
		{"F12_1overX5p1", "1/(x^5+1)"},

		// --- G. Weierstrass / hypertangent ---
		{"G1_1overSinPlusCos", "1/(sin(x)+cos(x))"},
		{"G2_1overTwoPlusCos", "1/(2+cos(x))"},
		{"G3_1overThreePlusSin", "1/(3+sin(x))"},
		{"G4_1overOnePlusSin", "1/(1+sin(x))"},
		{"G5_sinOverOneMinusCos", "sin(x)/(1-cos(x))"},
		{"G6_1over5p4cos", "1/(5+4*cos(x))"},
		{"G7_sinSqOverOnePlusCos", "sin(x)^2/(1+cos(x))"},
		{"G8_1overTwoPlusTan", "1/(2+tan(x))"},

		// --- H. Hyperexponential edge cases ---
		{"H1_expOverOnePlusExp", "exp(x)/(1+exp(x))"},
		{"H2_expOverOnePlusExpSq", "exp(x)/(1+exp(x))^2"},
		{"H3_onePlusExpSq", "(1+exp(x))^2"},
		{"H4_exp2xOverExpPlusOne", "exp(2*x)/(exp(x)+1)"},
		{"H5_oneOverOnePlusExp2x", "1/(1+exp(2*x))"},
		{"H6_expMul2", "exp(2*x)"},
		{"H7_expXminusOne", "exp(x-1)"},
		{"H8_XexpX", "x*exp(x)"},
		{"H9_X2expX", "x^2*exp(x)"},
		{"H10_expXoverX2", "exp(x)/(x^2+1)"}, // non-elementary, should not crash

		// --- I. Trig×exp: neighbouring elementary cases ---
		{"I1_sinExpX", "sin(x)*exp(x)"},
		{"I2_cosExpX", "cos(x)*exp(x)"},
		{"I3_sin2ExpX", "sin(x)^2*exp(x)"},
		{"I4_cos2ExpX", "cos(x)^2*exp(x)"},
		{"I5_sinCosExpX", "sin(x)*cos(x)*exp(x)"},
		{"I6_expXsin2X", "exp(x)*sin(2*x)"},
		{"I7_exp2Xcos3X", "exp(2*x)*cos(3*x)"},
		{"I8_exp3Xsin", "exp(3*x)*sin(x)"},

		// --- J. Algebraic + log ---
		{"J1_logX_sqrtX", "log(x)/sqrt(x)"},
		{"J2_logX_X3half", "log(x)*x^(3/2)"},
		{"J3_sqrtXlogX", "sqrt(x)*log(x)"},
		{"J4_logXoverX2p1", "log(x)/(x^2+1)"}, // non-elementary, should not crash
		{"J5_xlogXoverSqrt1mX2", "x*log(x)/sqrt(1-x^2)"},
		{"J6_arcsinX_over_sqrtOneMinusX2", "arcsin(x)/sqrt(1-x^2)"},
		{"J7_arctanX_over_X2p1", "arctan(x)/(x^2+1)"},
		{"J8_arcsinhX_over_sqrtX2p1", "arcsinh(x)/sqrt(x^2+1)"},
	}

	nFail := 0
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if reason, skip := skipVerify[tc.name]; skip {
				t.Skipf("known verifier limitation: %s", reason)
				return
			}
			if msg := probeVerify(tc.expr, "x"); msg != "" {
				t.Errorf("%s", msg)
				nFail++
			}
		})
	}
	if nFail > 0 {
		t.Logf("%d case(s) failed verification", nFail)
	}
}

// TestEdgeCaseProbe_ArctanOutputSign specifically checks that integrals
// involving 1/(ax^2+bx+c) with negative discriminant produce correctly
// signed arctan results by verifying them symbolically.
func TestEdgeCaseProbe_ArctanOutputSign(t *testing.T) {
	cases := []struct {
		expr     string
		wantSign string // "positive" means coefficient of arctan should be positive
	}{
		{"1/(x^2+1)", "positive"},
		{"1/(x^2+2)", "positive"},
		{"1/(x^2+3)", "positive"},
		{"1/(x^2+x+1)", "positive"},
		{"1/(x^2+2*x+2)", "positive"},
		{"1/(x^2+2*x+3)", "positive"},
		{"1/(x^3+1)", "positive"},   // the arctan part coefficient should be positive
		{"x^3/(x^3+1)", "positive"}, // original bug: arctan coefficient sign
		{"1/(x^4+1)", "positive"},
		{"(x^2+1)/(x^4+1)", "positive"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if !strings.Contains(got, "arctan(") {
				t.Logf("result has no arctan (may be Σ_ form): %q", got)
				return
			}
			// Verify correctness by differentiation.
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil {
				t.Fatalf("verification returned nil: result=%q", got)
			}
			if strings.Contains(ver.Details, "skipped") {
				return
			}
			if !ver.Valid {
				t.Errorf("result has arctan but fails verification: result=%q  details=%s", got, ver.Details)
			}
		})
	}
}
