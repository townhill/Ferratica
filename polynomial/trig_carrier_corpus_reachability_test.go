package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-y38x. The RUBI trig-carrier corpus, exercised END TO END.
//
// WHY THIS EXISTS ALONGSIDE TestTrigCarrierAlgebraicRubiCorpus. That test calls
// tryIntegrateTrigOddCofactorSubstitution DIRECTLY and asserts only that it does not decline. Two
// things it therefore cannot see:
//
//	REACHABILITY -- whether the full pipeline actually routes these integrands to that handler.
//	               A route can be perfectly correct and completely unreachable, and the direct
//	               test passes either way.
//	CORRECTNESS  -- whether the answer is RIGHT, as opposed to merely present. The direct test
//	               would pass unchanged if every one of the 21 answers were wrong.
//
// This test closes both gaps: every case goes through IntegrateString, and every answer the
// numeric verifier can sample must not be rejected.
//
// MEASURED when written (y38x re-triage): 21/21 reachable, 16 verify PASS, 5 abstain, 0 FAIL,
// 0 non-elementary, 0 errors, 0 hangs. Slowest case 30.51s (quartic-root-sine-field).
//
// THE FIVE ABSTENTIONS ARE STRUCTURAL, NOT A GAP IN THIS TEST. Their radicands are strictly
// negative for every real x, so the integrands are formally complex and no real sample point
// exists for the verifier to differentiate at:
//
//	-5+4sin^2(x)  <= -1      3sec^2-style: 4-5sec^2(x) <= -1
//	-5+sin^2(x)   <= -4      1-3sec^2(x)              <= -2
//
// The verifier correctly ABSTAINS rather than reporting a false failure. Those five consequently
// have no numeric certificate from any source -- neither here nor in the direct test, which checks
// only non-decline -- and rest entirely on the route being right. Tracked separately; do not read
// their presence here as evidence they are verified.
//
// NO WALL-CLOCK ASSERTION. A genuine hang surfaces as the suite's own -timeout, which the gate
// reports. Fixed per-test deadlines are what produced repeated false failures in this repo
// (Ferratica-qbz6, Ferratica-924g), so everything asserted here is deterministic.
//
// Source for the route: Bronstein/Chapter 5/page_188.png--page_194.png and
// Trager/images/Appendix/page_286.png--page_292.png (Appendix A, "Integration of Simple Radical
// Extensions": F(y) with y^n in F, elements as polynomials in y of degree n-1, and Risch's Strong
// Liouville form f = v' + sum c_i w_i'/w_i).
func TestTrigCarrierRubiCorpusEndToEnd(t *testing.T) {
	// radicandAlwaysNegative marks the cases whose radicand admits no real point, so the REAL
	// numeric verifier is expected to abstain rather than pass.
	//
	// complexADCertified (Ferratica-jq2l) records which of those are additionally
	// certified by forward-mode complex AD, which differentiates the rendered answer at complex
	// values and so needs no real sample point. Where it is true the abstention is no longer
	// simply accepted: the answer must positively agree with the integrand. Where it is false the
	// case is a KNOWN, measured discrepancy tracked separately -- see the comment on the constant
	// below -- and the test still requires the verifier to reach a verdict, so the gap cannot
	// quietly widen or silently disappear.
	cases := []struct {
		name                   string
		expr                   string
		radicandAlwaysNegative bool
		complexADCertified     bool
	}{
		{"mixed-multiple-angle-negative-quadratic", "cos(x)*cos(2*x)*sin(3*x)/(-5+4*sin(x)^2)^(5/2)", true, true},
		{"rational-plus-two-quadratic-fields", "(-2*cos(x)^3*(-1+sin(x))+cos(2*x)*sin(x))/(sin(x)^2*sqrt(-5+sin(x)^2))", true, true},
		{"conjugate-quadratic-radical-denominator", "cos(3*x)/(-sqrt(-1+8*cos(x)^2)+sqrt(3*cos(x)^2-sin(x)^2))", false, false},
		{"fifth-root-sine-pullback", "(2-3*sin(x)^2)^(3/5)*sin(4*x)", false, false},
		{"cosine-cofactor-quadratic-root", "cos(x)*sqrt(cos(2*x))", false, false},
		{"sine-cofactor-three-halves", "cos(2*x)^(3/2)*sin(x)", false, false},
		{"quadratic-root-over-cosine-cube", "cos(2*x)^(3/2)/cos(x)^3", false, false},
		{"power-descent-two-quadratic-roots", "(3*sin(x)^3-cos(x)*sin(4*x))/(cos(2*x)^(7/2)*csc(x)^2)", false, false},
		{"secant-three-halves", "(4-5*sec(x)^2)^(3/2)", true, true},
		{"reciprocal-secant-three-halves", "1/(4-5*sec(x)^2)^(3/2)", true, true},
		{"cotangent-and-sine-quadratic-root", "(-2*cot(x)^2+sin(x))/(1+5*tan(x)^2)^(3/2)", false, false},
		{"cotangent-radical-rational", "(-3+cos(2*x))/(cos(x)^4*sqrt(4-cot(x)^2))", false, false},
		{"secant-quadratic-poles", "(3+sin(x)^2)*tan(x)^3/((-2+cos(x)^2)*(5-4*sec(x)^2)^(3/2))", false, false},
		{"tangent-quadratic-log-part", "(sec(x)^2-3*sqrt(4*sec(x)^2+5*tan(x)^2)*tan(x))/(sin(x)^2*(4*sec(x)^2+5*tan(x)^2)^(3/2))", false, false},
		{"cubic-tangent-radical", "tan(x)*(1-7*tan(x)^2)^(2/3)", false, false},
		{"sixth-root-tangent-field", "tan(x)*((1-3*sec(x)^2)^(1/3)*sin(x)^2+3*tan(x)^2)/(cos(x)^2*(1-3*sec(x)^2)^(5/6)*(1-sqrt(1-3*sec(x)^2)))", true, true},
		{"ninth-power-cosine-sixth-root", "(1+2*cos(x)^9)^(5/6)*tan(x)", false, false},
		{"logarithmic-cubic-tangent-field", "cot(x)*(1+(1-8*tan(x)^2)^(1/3))/(cos(x)^2*(1-8*tan(x)^2)^(2/3))", false, false},
		{"quartic-root-sine-field", "(5*cos(x)^2-sqrt(-1+5*sin(x)^2))*tan(x)/((-1+5*sin(x)^2)^(1/4)*(2+sqrt(-1+5*sin(x)^2)))", false, false},
		{"third-root-double-angle", "cos(x)^4*cos(2*x)^(2/3)*tan(x)", false, false},
		{"tangent-double-angle-square-root", "sqrt(tan(x)*tan(2*x))", false, false},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("pipeline errored on %q: %v", tc.expr, err)
			}
			if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("pipeline did not reach an elementary answer for %q: %q\n"+
					"the trig-carrier route handles this case directly, so a non-elementary "+
					"verdict here means the pipeline stopped routing to it", tc.expr, got)
			}
			// Correctness where it can be checked. Abstention is accepted only for the cases
			// whose radicand is negative on all of R; anywhere else it would mean the verifier
			// silently stopped covering a case it used to cover.
			switch v := verifyAntiderivativeNumericVerdict(tc.expr, got, "x", nil); v {
			case numericDerivativeFail:
				t.Fatalf("numeric verification REJECTED the answer for %q\n  answer: %s", tc.expr, got)
			case numericDerivativeAbstain:
				if !tc.radicandAlwaysNegative {
					t.Fatalf("verifier abstained on %q, which has a real domain and was "+
						"previously verified; it should produce a decisive verdict", tc.expr)
				}
			}

			if !tc.radicandAlwaysNegative {
				return
			}
			// The real verifier abstained because the radicand is negative everywhere on R.
			// Certify with forward-mode complex AD instead: it differentiates the rendered answer
			// at complex values and never perturbs x, so it needs no real sample point and never
			// straddles a branch cut. Ferratica-jq2l.
			verdict, err := verifyByComplexADAt(got, tc.expr, "x", nil, trigCarrierComplexADSamples)
			if err != nil {
				t.Fatalf("complex AD could not run on %q: %v", tc.expr, err)
			}
			// Required in BOTH directions: an unsupported function makes cdEval exclude every
			// sample, which reads as worst = 0 with checked = 0 and is indistinguishable from a
			// pass. Assert coverage before asserting agreement.
			if verdict.checked == 0 {
				t.Fatalf("complex AD checked no sample for %q; excluded: %v", tc.expr, verdict.excluded)
			}
			if tc.complexADCertified {
				if verdict.worst > trigCarrierComplexADTol {
					t.Fatalf("complex AD REJECTED the answer for %q: worst relative error %.3e "+
						"over %d samples\n  answer: %s", tc.expr, verdict.worst, verdict.checked, got)
				}
				return
			}
			// Known discrepancy, pinned so it cannot silently change. See the constant's comment.
			if verdict.worst <= trigCarrierComplexADTol {
				t.Fatalf("%q now AGREES under complex AD (worst %.3e); it was a known discrepancy, "+
					"so mark complexADCertified: true and close out the tracking issue",
					tc.expr, verdict.worst)
			}
		})
	}
}

// trigCarrierComplexADSamples are the points at which the rendered answer is differentiated. The
// integrands here have no real domain, so the VALUE is complex at every one of them; the AD
// evaluator handles that directly. They avoid the sec/tan poles at odd multiples of pi/2 and the
// sin(x) = 0 pole of the rational-plus-two-quadratic-fields integrand, and they straddle zero.
//
// THE IMAGINARY PART IS LOAD-BEARING, not decoration. On the real axis an inner sqrt lands exactly
// on its branch cut, and which side it lands on is decided by a rounding-level imaginary part:
// tan(x)^2 is exactly real for x > 0 but carries -1.7e-16i for x < 0, because a negative base
// routes through exp(2*log(u)). The radicand of (4-5*sec(x)^2)^(3/2) is then -4.547-0i at x = +0.7
// and -4.547+8.7e-16i at x = -0.7, so sqrt returns -2.132i and +2.132i respectively and the answer
// appears to differentiate to -f on one half-line. That is an artifact of the sample points, not a
// property of the answer: with Im(x) = 0.1 both secant entries agree to ~1e-14
// (Ferratica-qte3).
var trigCarrierComplexADSamples = []complex128{
	complex(0.3, 0.1), complex(-0.4, 0.1), complex(0.7, 0.1), complex(-0.9, 0.1),
	complex(1.1, 0.1), complex(0.15, 0.1), complex(-1.25, 0.1), complex(0.55, 0.1),
}

// trigCarrierComplexADTol is the agreement threshold. Forward-mode AD on these answers lands at
// ~1e-14 when it agrees, so anything near 1e-9 is a real disagreement rather than float noise.
const trigCarrierComplexADTol = 1e-9

// All five radicand-always-negative entries now certify (Ferratica-qte3). Getting there
// took separating two different problems that presented identically as "the derivative is -f":
//
//   - secant-three-halves and reciprocal-secant-three-halves were a SAMPLING artifact. Real-axis
//     samples put an inner sqrt exactly on its branch cut; moving to Im(x) = 0.1 took them from a
//     worst error of 2.000 to ~1e-14 with no change to the integrator.
//   - rational-plus-two-quadratic-fields was a REAL wrong answer, confirmed independently by
//     numerical path integration before anything was changed. The trig-carrier route gated its
//     mixed-parity split on having real samples, so an integrand with no real domain was sent down
//     a single-chart path that is invalid for mixed parity. It now splits and verifies by complex
//     AD, and agrees to ~1e-14.
//
// The lesson worth keeping: a verifier disagreement is evidence about the PAIR (answer, verifier).
// Two of these three were the verifier, one was the answer, and only an oracle independent of both
// could tell them apart.
