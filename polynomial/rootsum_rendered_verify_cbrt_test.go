package polynomial

// The rendered root-sum verifier reads cbrt (Ferratica-0w004).
//
// The algebraic core prints a cubic generator y^3 = M(x) as cbrt(M), and neither evaluator behind
// verifyRenderedRootSumNumeric had a cbrt, so every root-sum answer of a cube-root integrand was
// Decline: the independent refuter of the acceptance gate could never refute one and
// RubiResultEquivalent could never confirm one. These tests pin the reading (the principal root,
// of constants too since Ferratica-2je1n) and, above all, that the verdict is now DECISIVE in both directions:
// a correct answer is a Match and a corrupted one is a Mismatch, not a Decline.

import (
	"strings"
	"testing"
)

// cbrtRootSumCases are printed answers of the algebraic core (fixed strings: these tests judge
// the verifier, not the integrator).
var cbrtRootSumCases = []struct {
	name, integrand, answer string
}{
	{
		name:      "one pole, two parameters",
		integrand: "1/(x*(a+b*x)^(1/3))",
		answer:    "Σ_{z: a*z^3 - 1 = 0} z*log(cbrt(a + x*b) - z^2*a)",
	},
	{
		name:      "integrand written with cbrt",
		integrand: "1/(x*cbrt(a+b*x))",
		answer:    "Σ_{z: a*z^3 - 1 = 0} z*log(cbrt(a + x*b) - z^2*a)",
	},
	{
		name:      "algebraic part and a second pole",
		integrand: "(a+b*x)^(2/3)/(c+d*x)",
		answer:    "(3/2)*cbrt(a + x*b)^2/d + Σ_{z: d^5*z^3 - d^2*a^2 + 2*d*c*b*a - c^2*b^2 = 0} z*log((-d*a + c*b)*cbrt(a + x*b) + z^2*d^3)",
	},
	{
		// The Ferratica-ms5r2 image: degree-6 residue polynomial over four parameters, the
		// case float64 alone cannot adjudicate at every binding.
		name:      "two poles, four parameters",
		integrand: "(a+b*x)^(4/3)/(x^2*(c+d*x))",
		answer: "(-a*cbrt(a + x*b))/(x*c) + " +
			"Σ_{z: 27*d*c^12*z^6 + (-18*d^2*c^8*b^2*a^2 + 44*d*c^9*b^3*a - 27*c^10*b^4)*z^3 - 27*d^7*a^8 + 216*d^6*c*b*a^7" +
			" - 738*d^5*c^2*b^2*a^6 + 1396*d^4*c^3*b^3*a^5 - 1579*d^3*c^4*b^4*a^4 + 1068*d^2*c^5*b^5*a^3 - 400*d*c^6*b^6*a^2" +
			" + 64*c^7*b^7*a = 0} z*log((-54*d^6*a^6 + 306*d^5*c*b*a^5 - 702*d^4*c^2*b^2*a^4 + 838*d^3*c^3*b^3*a^3" +
			" - 559*d^2*c^4*b^4*a^2 + (207*d*c^5*b^5 - 36*z^3*d^2*c^7*b)*a - 36*c^6*b^6 + 36*z^3*d*c^8*b^2)*cbrt(a + x*b)" +
			" + 27*z*d^4*c^3*b*a^4 - 126*z*d^3*c^4*b^2*a^3 + 206*z*d^2*c^5*b^3*a^2 + (-135*z*d*c^6*b^4 + 54*z^4*d^2*c^8)*a" +
			" + 27*z*c^7*b^5 - 27*z^4*d*c^9*b)",
	},
}

func TestRenderedRootSumVerifierReadsPrintedCubeRoots(t *testing.T) {
	for _, tc := range cbrtRootSumCases {
		t.Run(tc.name, func(t *testing.T) {
			if v := verifyRenderedRootSumNumeric(tc.integrand, tc.answer, "x"); v != renderedMatch {
				t.Fatalf("correct answer: verdict %v, want Match\n  %s", v, tc.answer)
			}
			if !RubiResultEquivalent(tc.integrand, "x", tc.answer, "") {
				t.Fatalf("RubiResultEquivalent does not confirm the correct answer")
			}
			if refuted, d := preExactIndependentRefutation(tc.integrand, tc.answer, "x", nil); refuted {
				t.Fatalf("the correct answer was refuted: %s", d)
			}
		})
	}
}

// A corrupted cube-root answer must be a Mismatch (a refutation), where it used to be a Decline.
func TestRenderedRootSumVerifierRefutesCorruptedCubeRootAnswers(t *testing.T) {
	replaceOnce := func(t *testing.T, s, old, new string) string {
		t.Helper()
		if strings.Count(s, old) != 1 {
			t.Fatalf("test setup: expected exactly one %q in %q", old, s)
		}
		return strings.Replace(s, old, new, 1)
	}
	for _, tc := range cbrtRootSumCases {
		t.Run(tc.name, func(t *testing.T) {
			for name, wrong := range map[string]string{
				"log coefficient doubled":  replaceOnce(t, tc.answer, "} z*log(", "} 2*z*log("),
				"square root for the cube": strings.Replace(tc.answer, "cbrt(a + x*b)", "sqrt(a + x*b)", -1),
				"radicand shifted":         strings.Replace(tc.answer, "cbrt(a + x*b)", "cbrt(a + x*b + 1)", -1),
			} {
				if v := verifyRenderedRootSumNumeric(tc.integrand, wrong, "x"); v != renderedMismatch {
					t.Errorf("%s: verdict %v, want Mismatch\n  %s", name, v, wrong)
				}
				if RubiResultEquivalent(tc.integrand, "x", wrong, "") {
					t.Errorf("%s: RubiResultEquivalent confirmed a wrong answer", name)
				}
				refuted, d := preExactIndependentRefutation(tc.integrand, wrong, "x", nil)
				if !refuted {
					t.Errorf("%s: the independent refuter found no counterexample", name)
				} else if !strings.Contains(d, "root sum") {
					t.Errorf("%s: detail %q does not say it concerns a root sum", name, d)
				}
			}
		})
	}
}

// The reading of a CONSTANT cube root is the principal one, like every other cbrt
// (Ferratica-2je1n; until then this test pinned the real reading cbrt(-8) = -2, under
// which Cardano answers that are wrong as printed were certified). cbrt(-8) = 1 + i*sqrt(3) as the
// CLI's evalf gives it, and the real cube root of -8 is spelled -cbrt(8).
func TestRenderedRootSumVerifierReadsConstantCubeRootsAsPrincipal(t *testing.T) {
	const rootSum = "Σ_{z:z^2+1=0} (1/(2*z))*log(x - z)"
	if v := verifyRenderedRootSumNumeric("1/(x^2+1) - 2", rootSum+" + cbrt(-8)*x", "x"); v != renderedMismatch {
		t.Fatalf("cbrt(-8) is not -2 under the principal reading: verdict %v, want Mismatch", v)
	}
	if v := verifyRenderedRootSumNumeric("1/(x^2+1) + 1 + sqrt(-3)", rootSum+" + cbrt(-8)*x", "x"); v != renderedMatch {
		t.Fatalf("cbrt(-8) = 1 + sqrt(-3): verdict %v, want Match", v)
	}
	if v := verifyRenderedRootSumNumeric("1/(x^2+1) - 2", rootSum+" - cbrt(8)*x", "x"); v != renderedMatch {
		t.Fatalf("-cbrt(8): verdict %v, want Match", v)
	}
	if v := verifyRenderedRootSumNumeric("1/(x^2+1) - 2", rootSum+" + cbrt(8)*x", "x"); v != renderedMismatch {
		t.Fatalf("+cbrt(8) = +2 is the wrong sign: verdict %v, want Mismatch", v)
	}
}

// rsPrincipalCubeRootsOf leaves the caller's blocks alone and rewrites nothing without a cbrt.
func TestRsPrincipalCubeRootsOfIsACopy(t *testing.T) {
	answerExpr, blocks, err := rsBuildEnvExpr("Σ_{z: a*z^3 - 1 = 0} z*log(cbrt(a + x*b) - z^2*a)")
	if err != nil {
		t.Fatal(err)
	}
	originalArg := blocks[0].arg
	_, gotAnswer, gotBlocks := rsPrincipalCubeRootsOf(nil, answerExpr, blocks)
	if gotAnswer != answerExpr {
		t.Errorf("an expression without cbrt was rebuilt")
	}
	if blocks[0].arg != originalArg || !astHasCall(blocks[0].arg, "cbrt") {
		t.Errorf("the caller's block was modified")
	}
	if astHasCall(gotBlocks[0].arg, "cbrt") {
		t.Errorf("the block's logarithm argument still has a cbrt: %s", formatExpr(gotBlocks[0].arg))
	}
	if gotBlocks[0].rootPoly != blocks[0].rootPoly || gotBlocks[0].argSrc != blocks[0].argSrc {
		t.Errorf("parts without a cbrt, or the source texts, were not carried over unchanged")
	}
}
