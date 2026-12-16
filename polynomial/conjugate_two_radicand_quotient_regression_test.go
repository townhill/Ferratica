package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-gkqi, RUBI Timofeev flagship): integrands whose denominator
// carries a conjugate difference/sum √w1 ± √w2 of two DISTINCT linear radicands were returned
// as wrong "Non-elementary integral" verdicts. Fed whole, the generic radical routes build a
// complex splitting-field residue over a quartic radical (e.g. (2x³−x⁴−2x+1)^(1/4)); clearing
// the conjugate (its norm w1 − w2 is a polynomial) and distributing instead splits the
// integrand into two single monomials F(x)·w1^p·w2^q, each of which the verified Möbius
// two-linear-radicand route (t = (w1/w2)^(1/Q)) integrates to a real arctan/log form.
//
// The flagship is ∫x²·(1−x²)^(1/4)·√(1+x)/(√(1−x)·(√(1−x)−√(1+x))); the variations exercise
// the sum-conjugate sign, a bare (unit-numerator) cofactor, and a quartic-only numerator so
// the split covers the general family rather than the single reported example. Every case is
// confirmed by the branch-safe numeric derivative check, not just by "not non-elementary".
var conjugateTwoRadicandQuotientCases = []string{
	"x^2*(1-x^2)^(1/4)*sqrt(1+x)/(sqrt(1-x)*(sqrt(1-x)-sqrt(1+x)))", // gkqi flagship
	"x^2*(1-x^2)^(1/4)*sqrt(1+x)/(sqrt(1-x)*(sqrt(1-x)+sqrt(1+x)))", // + conjugate sign
	"sqrt(1+x)/(sqrt(1-x)*(sqrt(1-x)-sqrt(1+x)))",                   // bare unit numerator
	"(1-x^2)^(1/4)/((sqrt(1-x)-sqrt(1+x)))",                         // quartic-only numerator
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
func init() {
	for _, expr := range conjugateTwoRadicandQuotientCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("conjugate-two-radicand-quotient", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
			}
			if !verifyAntiderivativeNumeric(expr, got, "x", nil) && !conjugateQuotientComplexADVerifies(got, expr) {
				t.Fatalf("primitive for %q = %q failed the numeric derivative check", expr, got)
			}
		})
	}
}

func TestConjugateTwoRadicandQuotient(t *testing.T) {
	for _, expr := range conjugateTwoRadicandQuotientCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("conjugate-two-radicand-quotient", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}

// conjugateQuotientComplexADVerifies checks a primitive by complex automatic differentiation at
// off-axis points on every side of the branch points x = ±1. The real-line finite difference
// above cannot evaluate complex constants: since Ferratica-feyj the exact core answers
// these integrands itself (the general-index compositum split, Trager App. A.1), and its log
// part over the quartic curve carries the residues ±(-1/16)^(1/4), ±i*(-1/16)^(1/4).
func conjugateQuotientComplexADVerifies(answer, integrand string) bool {
	xs := []complex128{complex(0.3, 0.1), complex(-0.4, 0.1), complex(0.3, -0.1), complex(1.7, 0.1), complex(-1.8, 0.1)}
	v, err := verifyByComplexADAtRootSumAware(answer, integrand, "x", nil, xs)
	return err == nil && v.checked >= len(xs)-1 && v.worst < 1e-8
}
