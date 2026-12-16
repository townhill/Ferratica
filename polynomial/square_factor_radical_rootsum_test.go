package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Two defects kept the square-factor route (sfz4) from shipping primitives whose log part is a rendered root
// sum Σ_{z: R(z) = 0} c(z)*log(v(x, z)).
//
//  1. The real numeric gate REFUTED correct root sums. evalOneRootSumBlock summed c*log|v| per root, the real
//     part of c*log(v) only when c is real: for a conjugate pair it dropped -2*Im(c)*Arg(v), the arctangent
//     half of the primitive. IntegrateString("1/(x*(x + 1)*sqrt(x^2 + (-a + 1)*x - a))") returns
//     Σ_{z: z^2 + 1/(4*a) = 0} z*log(...), whose roots are imaginary for every positive a, so the block
//     evaluated to 0 and verifyAntiderivativeNumericVerdict reported a converged disagreement
//     (numericDerivativeFail) for an answer the rendered complex sweep matches.
//  2. The sign-carried rewrite sqrt(Q) -> sqrt(P)/(±S) re-parsed the primitive, and parser.Parse rejects Σ, so
//     the route declined 1/(x*sqrt((x-a)*(x+1)^3)) and 1/(x*sqrt((x-a)*(x-b)^3)) although their reduced
//     integrals succeed. The rewrite is now applied inside the blocks (squareFactorCarryRadicals), and an
//     abstaining root-sum candidate is decided by the root-sum transport certificate (rootSumTransportCheck).

// rootSumSquareFactorParams returns the integrand's parameters as the route computes them.
func rootSumSquareFactorParams(t *testing.T, integrand string) []string {
	t.Helper()
	e, errs := parser.Parse(integrand)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	return collectFreeParams(e, "x")
}

// TestRootSumRealGateConjugatePairs pins the real gate on hand-derived Rothstein-Trager root sums (Bronstein,
// Symbolic Integration I, Thm 2.4.1: the residue at a simple pole x0 of A/D is A(x0)/D'(x0), z runs over the
// residues and v = x - x0(z)), plus the pipeline's answer for the defect-1 reproducer. Each correct answer must
// Pass, and its 101/100 tamper must Fail.
func TestRootSumRealGateConjugatePairs(t *testing.T) {
	cases := []struct{ name, integrand, answer string }{
		// The reproducer, as IntegrateString returns it: imaginary residues for every positive a.
		{"defect-1 reproducer", "1/(x*(x + 1)*sqrt(x^2 + (-a + 1)*x - a))",
			"2*(1/(((sqrt((x^2 + (-a + 1)*x - a)) - 1*x)) - 1) + Σ_{z: z^2 + 1 / (4*a) = 0} z*log((6*z^2*a - 2*z^2 - 2*z + 1)*((sqrt((x^2 + (-a + 1)*x - a)) - 1*x)) + (-8*z^2 - z)*a + z - 1))"},
		// x0 = +-i*sqrt(a), z = 1/(2*x0): a pure arctangent, Re(c) = 0 (the old evaluator gave 0).
		{"imaginary pair, parametric", "1/(x^2+a)", "Σ_{z: z^2 + 1/(4*a) = 0} z*log(x + 2*a*z)"},
		// Control: real residues +-1/(2*sqrt(a)), unaffected by the fix.
		{"real pair, parametric", "1/(x^2-a)", "Σ_{z: z^2 - 1/(4*a) = 0} z*log(x - 2*a*z)"},
		// x0^4 = 1, z = x0/4: two real roots and one imaginary pair in one block.
		{"mixed real and imaginary roots", "1/(x^4-1)", "Σ_{z: z^4 - 1/256 = 0} z*log(x - 4*z)"},
		// z = 1/(2*x0+1) = -+i/sqrt(3), x0 = -(3*z+1)/2: complex v that is not purely imaginary.
		{"complex pair, parameter-free", "1/(x^2+x+1)", "Σ_{z: 3*z^2 + 1 = 0} z*log(x + (3*z + 1)/2)"},
		// z = 1/2 + b/(2*x0): Re(c) = 1/2 and Im(c) != 0, so both the log|v| and the Arg(v) halves count.
		{"pair with real and imaginary parts", "(x+b)/(x^2+a)", "Σ_{z: (z - 1/2)^2 + b^2/(4*a) = 0} z*log(x - b/(2*z - 1))"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			params := rootSumSquareFactorParams(t, tc.integrand)
			if v := verifyAntiderivativeNumericVerdict(tc.integrand, tc.answer, "x", params); v != numericDerivativePass {
				t.Fatalf("real verdict on %q for %q = %v, want Pass", tc.answer, tc.integrand, v)
			}
			if v := verifyAntiderivativeNumericVerdictDense(tc.integrand, tc.answer, "x", params); v != numericDerivativePass {
				t.Fatalf("dense real verdict on %q for %q = %v, want Pass", tc.answer, tc.integrand, v)
			}
			tampered := "(101/100)*(" + tc.answer + ")"
			if v := verifyAntiderivativeNumericVerdict(tc.integrand, tampered, "x", params); v != numericDerivativeFail {
				t.Fatalf("real verdict on the 101/100 tamper of %q = %v, want Fail", tc.answer, v)
			}
		})
	}

	// Not conjugate-closed: c = i*z is -1 at z = i and +1 at z = -i, so no term has a conjugate partner. The
	// answer differentiates to 2*i/(x^2+1), not to the real integrand, and has no real branch to compare; its
	// real part is constant, so a gate taking Re of the sum would see a derivative of 0. It must abstain.
	if v := verifyAntiderivativeNumericVerdict("2/(x^2+1)", "Σ_{z: z^2 + 1 = 0} (i*z)*log(x + z)", "x", nil); v != numericDerivativeAbstain {
		t.Fatalf("real verdict on a root sum with no conjugate pairing = %v, want Abstain", v)
	}
}

// TestRootSumRealBranchValuePairing pins the conjugate pairing of rootSumRealBranchValue.
func TestRootSumRealBranchValuePairing(t *testing.T) {
	c, v := complex(0, 0.5), complex(1, 1)
	got, ok := rootSumRealBranchValue([]complex128{c, cmplx.Conj(c)}, []complex128{v, cmplx.Conj(v)}, []bool{true, true})
	// 2*Re((i/2)*(log(sqrt(2)) + i*pi/4)) = -pi/4; the old c*log|v| accumulation gave 0.
	if !ok || math.Abs(got+math.Pi/4) > 1e-14 {
		t.Fatalf("conjugate pair: got (%v, %v), want (-pi/4, true)", got, ok)
	}
	// The pair may come in either order and interleaved with self-conjugate terms.
	got, ok = rootSumRealBranchValue([]complex128{cmplx.Conj(c), 2, c}, []complex128{cmplx.Conj(v), -3, v}, []bool{true, true, true})
	if want := 2*math.Log(3) - math.Pi/4; !ok || math.Abs(got-want) > 1e-14 {
		t.Fatalf("pair around a real term: got (%v, %v), want (%v, true)", got, ok, want)
	}
	// A real term contributes c*log|v|, the convention of wrapAdditiveLogTermsInAbs.
	if got, ok = rootSumRealBranchValue([]complex128{2}, []complex128{-3}, []bool{true}); !ok || math.Abs(got-2*math.Log(3)) > 1e-14 {
		t.Fatalf("real term: got (%v, %v), want (2*log 3, true)", got, ok)
	}
	// No real branch: a lone complex term, and a pair whose v are conjugate but whose c are not.
	if _, ok = rootSumRealBranchValue([]complex128{c}, []complex128{v}, []bool{true}); ok {
		t.Fatal("a lone complex term must not evaluate")
	}
	if _, ok = rootSumRealBranchValue([]complex128{c, c}, []complex128{v, cmplx.Conj(v)}, []bool{true, true}); ok {
		t.Fatal("terms whose coefficients are not conjugate must not evaluate")
	}
}

// TestRootSumRealBranchValueNeedsExactSymmetry pins the Codex finding on PR #230: a pair matched within the
// root-error tolerance is valued as 2*Re(c*Log(v)) only when c and v are exactly conjugate-symmetric in the
// root. A non-real coefficient that is small next to the rest of the term must make the sample abstain rather
// than vanish from the value.
func TestRootSumRealBranchValueNeedsExactSymmetry(t *testing.T) {
	c, v := complex(0, 0.5), complex(1, 1)
	if _, ok := rootSumRealBranchValue([]complex128{c, cmplx.Conj(c)}, []complex128{v, cmplx.Conj(v)}, []bool{false, false}); ok {
		t.Fatal("a pair whose terms are not conjugate-symmetric in the root must not evaluate")
	}

	// Codex's counterexample: (M*z + i/2)*log(exp(x*(1 + z/M))) summed over z = +-i differentiates to -2 + i.
	// Its coefficients miss conjugacy by 1 while the pairing allows about 10, so the real gate used to Pass it
	// against the real integrand -2.
	const M = "1000000000"
	bad := "Σ_{z: z^2 + 1 = 0} (" + M + "*z + i/2)*log(exp(x*(1 + z/" + M + ")))"
	if v := verifyAntiderivativeNumericVerdict("-2", bad, "x", nil); v == numericDerivativePass {
		t.Fatalf("real gate passed a root sum with a non-real coefficient (verdict %v)", v)
	}
	if _, ok := evalRootSumAnswerReal(bad, "x", map[string]float64{"x": 0.37}); ok {
		t.Fatal("a root sum with a non-real coefficient evaluated as a real function")
	}
	// variation: the non-real part in the argument instead of the coefficient
	badArg := "Σ_{z: z^2 + 1 = 0} (" + M + "*z)*log(exp(x*(1 + z/" + M + ") + i*x/" + M + "))"
	if _, ok := evalRootSumAnswerReal(badArg, "x", map[string]float64{"x": 0.37}); ok {
		t.Fatal("a root sum with a non-real argument evaluated as a real function")
	}

	// Control: the same magnitudes with real coefficients, sum (M*z)(1 + z/M) = M*(z1+z2) + (z1^2+z2^2) = -2.
	good := "Σ_{z: z^2 + 1 = 0} (" + M + "*z)*log(exp(x*(1 + z/" + M + ")))"
	if v := verifyAntiderivativeNumericVerdict("-2", good, "x", nil); v != numericDerivativePass {
		t.Fatalf("real gate on a real-coefficient root sum = %v, want Pass", v)
	}
	// tamper control: the same sum against a wrong integrand must not Pass
	if v := verifyAntiderivativeNumericVerdict("-3", good, "x", nil); v == numericDerivativePass {
		t.Fatal("tamper control: the real gate passed a wrong integrand")
	}
}

// squareFactorRootSumRouteCases are route rows whose reduced primitive is a rendered root sum. Each declined
// before (ok=false: the carried rewrite could not read Σ). The first two are the rows the defect was found on;
// the last two have radicands negative for every real x at positive parameters, so the real gate abstains on
// the carried candidate and the root-sum transport certificate decides it. Their reduced primitive also prints
// a negative literal that formatExpr does not reproduce after a re-parse, which the text round trip used to
// refuse (printParseFixedPoint).
var squareFactorRootSumRouteCases = []string{
	"1/(x*sqrt((x-a)*(x+1)^3))",
	"1/(x*sqrt((x-a)*(x-b)^3))",
	"1/(x*sqrt((x+a)*(x+1)^3))",
	"1/(x*sqrt((x-a)*(x+b)^3))",
	"(x^2+1)/(x*sqrt((x-a)*(x+1)^3))",
	"1/((x-2)*sqrt((x-a)*(x+1)^3))",
	"(x+3)/(x*sqrt((x-a)*(x-b)^3))",
	"1/((x^2+a)*sqrt((x-1)*(x+1)^3))",
	"1/(x*(x-2)*sqrt(-(x^2+a)*(x+1)^2))",
	"1/(x*sqrt((-x^2-a)*(x+1)^2*(x-2)^2))",
}

// squareFactorRootSumCheckAnswer requires a root-sum primitive that carries no sqrt(Q) of the reduction, is
// accepted by the route's own gate, and whose 101/100 tamper that gate refuses.
func squareFactorRootSumCheckAnswer(t *testing.T, integrand, answer string) {
	t.Helper()
	if !answerHasRootSum(answer) {
		// Since 2026-10-21 the exact core prints the quadratic orbits of a parametric conic in the
		// explicit two-root form (Ferratica-oc2bi), so a row can come back parseable
		// instead of as a root sum ((x^2+1)/(x*sqrt((x-a)*(x+1)^3)) did). Such an answer is held
		// to the complex gate's standard: the original radical, branch-aware complex AD, the
		// both-sign sweep and the 101/100 tamper control.
		squareFactorComplexGateCheckAnswer(t, integrand, squareFactorComplexGateRadical(t, integrand), answer)
		return
	}
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	radicand := strings.TrimSuffix(strings.TrimPrefix(squareFactorComplexGateRadical(t, integrand), "sqrt("), ")")
	p, err := parseStandalonePoly(radicand, "x")
	if err != nil || p == nil {
		t.Fatalf("radicand %q of %q is not a polynomial: %v", radicand, integrand, err)
	}
	_, q, ok := squarefreeSquarePart(p)
	if !ok {
		t.Fatalf("no square part in %q", radicand)
	}
	// Every radical of the answer must be the integrand's own: a surviving sqrt(Q) is the branch-local
	// spelling the carried form exists to avoid.
	tmpl, blocks, err := extractNumericRootSums(answer)
	if err != nil {
		t.Fatalf("primitive %q does not extract: %v", answer, err)
	}
	tAST, _, err := rsBuildEnvExpr(answer)
	if err != nil {
		t.Fatalf("primitive %q template %q does not parse: %v", answer, tmpl, err)
	}
	parts := []string{formatExpr(tAST)}
	for _, b := range blocks {
		parts = append(parts, formatExpr(b.coeff), formatExpr(b.arg))
	}
	for _, part := range parts {
		e, errs := parser.Parse(part)
		if len(errs) > 0 || e == nil {
			t.Fatalf("part %q of %q does not parse", part, answer)
		}
		if _, hasQ := replaceSqrtByPolyEquality(e, q, "x", parsed); hasQ {
			t.Fatalf("primitive for %q still carries sqrt(%s): %q", integrand, q, answer)
		}
	}
	params := collectFreeParams(parsed, "x")
	if !squareFactorCarriedCandidateVerifies(integrand, answer, "x", params) {
		t.Fatalf("primitive for %q = %q is not accepted by squareFactorCarriedCandidateVerifies", integrand, answer)
	}
	if verifyRenderedAnswerNumeric(integrand, answer, "x") == renderedMismatch {
		t.Fatalf("primitive for %q = %q: the both-sign rendered sweep confirmed a Mismatch", integrand, answer)
	}
	tampered := "(101/100)*(" + answer + ")"
	if squareFactorCarriedCandidateVerifies(integrand, tampered, "x", params) {
		t.Fatalf("primitive for %q: the 101/100 tamper control was accepted", integrand)
	}
}

func init() {
	for _, integrand := range squareFactorRootSumRouteCases {
		integrand := integrand
		BLRegisterSubprocCase(blPolySubprocKey("square-factor-radical-rootsum-route", integrand), func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", integrand, errs)
			}
			got, ok := tryIntegrateSquareFactorRadicalReduction(parsed, "x", nil)
			if !ok {
				t.Fatalf("square-factor route declined %q", integrand)
			}
			squareFactorRootSumCheckAnswer(t, integrand, got)
		})
	}
	BLRegisterSubprocCase(blPolySubprocKey("square-factor-radical-rootsum-real-gate", "pipeline"), func(t *testing.T) {
		const integrand = "1/(x*(x + 1)*sqrt(x^2 + (-a + 1)*x - a))"
		got, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
		}
		if !answerHasRootSum(got) {
			t.Fatalf("IntegrateString(%q) = %q, expected the root-sum primitive this pins", integrand, got)
		}
		params := rootSumSquareFactorParams(t, integrand)
		if v := verifyAntiderivativeNumericVerdict(integrand, got, "x", params); v != numericDerivativePass {
			t.Fatalf("real verdict on the pipeline primitive %q = %v, want Pass", got, v)
		}
		if v := verifyRenderedAnswerNumeric(integrand, got, "x"); v != renderedMatch {
			t.Fatalf("rendered verdict on the pipeline primitive %q = %v, want Match", got, v)
		}
		if v := verifyAntiderivativeNumericVerdict(integrand, "(101/100)*("+got+")", "x", params); v != numericDerivativeFail {
			t.Fatalf("real verdict on the 101/100 tamper of %q = %v, want Fail", got, v)
		}
	})
}

func TestSquareFactorRadicalRouteRootSum(t *testing.T) {
	for _, integrand := range squareFactorRootSumRouteCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("square-factor-radical-rootsum-route", integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}

func TestRootSumRealGatePipelineReproducer(t *testing.T) {
	BLRunBounded(t, blPolySubprocKey("square-factor-radical-rootsum-real-gate", "pipeline"),
		parallelLoadTimeout(120*time.Second))
}
