package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-mdz9k: tryIntegrateTrigOddParityChain (Bronstein, Symbolic Integration I,
// section 3.2 Lemma 3.2.2, the chain rule). The route is called directly. Every shipped answer is
// checked against the ORIGINAL integrand by the both-sign complex sweep of
// verifyRenderedAnswerNumeric, and a deliberately wrong copy must not be accepted (negative
// control).

func oddParityRun(t *testing.T, integrand string) (answer string, ok, proof bool, elapsed time.Duration) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand %q did not parse: %v", integrand, errs)
	}
	start := time.Now()
	answer, ok = tryIntegrateTrigOddParityChain(parsed, "x", &proof, nil)
	return answer, ok, proof, time.Since(start)
}

// oddParityRenderedNegativeControl requires that the verifier tells a wrong copy of the answer apart
// from the right one. The 11/10 scaling must never be a Match. It must be a Mismatch; for answers
// with huge log coefficients the verifier's lift-sensitivity guard reports even a 10% error as
// ambiguous (Decline), so a 2x copy (100% error), which the guard cannot excuse, must then be a
// Mismatch.
func oddParityRenderedNegativeControl(t *testing.T, integrand, answer string) {
	t.Helper()
	switch got := verifyRenderedAnswerNumeric(integrand, "(11/10)*("+answer+")", "x"); got {
	case renderedMismatch:
		return
	case renderedMatch:
		t.Fatalf("negative control for %q: 11/10 copy of the answer is a Match", integrand)
	default:
		if got2 := verifyRenderedAnswerNumeric(integrand, "2*("+answer+")", "x"); got2 != renderedMismatch {
			t.Fatalf("negative control for %q: 11/10 copy is %v and 2x copy is %v, want Mismatch", integrand, got, got2)
		}
		t.Logf("negative control: 11/10 copy declined (lift-sensitivity guard), 2x copy is a Mismatch")
	}
}

func TestOddParityChainPositiveRows(t *testing.T) {
	rows := []string{
		"sin(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)",
		"sin(e+f*x)*sqrt(a+b*sin(e+f*x)^2)",
		"csc(e+f*x)*sqrt(a+b*sin(e+f*x)^2)",
		"csc(e+f*x)^5*sqrt(a+b*sin(e+f*x)^2)",
		"sin(e+f*x)^3*(a+b*sin(e+f*x)^2)^(3/2)",
		"csc(e+f*x)^7*(a+b*sin(e+f*x)^2)^(3/2)",
		"sin(e+f*x)^3/sqrt(a+b*sin(e+f*x)^2)",
		"csc(e+f*x)^3/(a+b*sin(e+f*x)^2)^(3/2)",
		"sin(e+f*x)^5/(a+b*sin(e+f*x)^2)^(5/2)",
		"cos(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)",
		"sec(e+f*x)*sqrt(a+b*sin(e+f*x)^2)",
		"sec(e+f*x)^3/sqrt(a+b*sin(e+f*x)^2)",
		"sec(e+f*x)^5*sqrt(a+b*sin(e+f*x)^2)",
		"cos(e+f*x)*(a+b*sin(e+f*x)^2)^(3/2)",
		// variations: numeric argument, cos inside the radicand, a constant factor and a sign,
		// tan/cot (both charts apply to cot^3: u = cos gives a RootSum, so u = sin is used)
		"sin(2*x+1)^3*sqrt(3+5*sin(2*x+1)^2)",
		"sin(e+f*x)*sqrt(a+b*cos(e+f*x)^2)",
		"-3*cos(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)/c",
		"tan(e+f*x)*sqrt(a+b*cos(e+f*x)^2)",
		"cot(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)",
		// even-parity kappa charts with elementary answers (rendered verifier can decide them)
		"sin(e+f*x)^2*sqrt(1-sin(e+f*x)^2)",
		"tan(e+f*x)^2*sqrt(1-sin(e+f*x)^2)",
		"cos(e+f*x)^2*sqrt(1-sin(e+f*x)^2)",
		// shifted-sin chart, elementary answer
		"sin(e+f*x)^3*sqrt(1+sin(e+f*x))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, proof, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got != renderedMatch {
				t.Fatalf("answer for %q: numeric verdict %v, want Match\nanswer: %s", integrand, got, answer)
			}
			oddParityRenderedNegativeControl(t, integrand, answer)
		})
	}
}

// The symbolic-power row: csc(theta) * (a+b*sin(theta)^2)^p. The image is
// -(1/f) (a+b-b*u^2)^p / (1-u^2) and integrates to an AppellF1 form, which the rendered numeric
// verifier does not evaluate, so the branch-aware complex-AD certificate of the hypergeometric
// verifier is the check.
func TestOddParityChainSymbolicPowerAppellF1(t *testing.T) {
	integrand := "csc(e+f*x)*(a+b*sin(e+f*x)^2)^p"
	answer, ok, proof, elapsed := oddParityRun(t, integrand)
	if !ok {
		t.Fatalf("route declined %q after %v", integrand, elapsed)
	}
	t.Logf("%v exactProof=%v answer=%s", elapsed.Round(time.Millisecond), proof, answer)
	if !strings.Contains(answer, "AppellF1") {
		t.Fatalf("answer does not contain AppellF1: %s", answer)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
		t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
	}
}

// Rows that must be declined: odd radicand (elliptic), two arguments, a rational (radical-free)
// integrand, x-dependence that the substitution cannot express in u, a symbolic power of sin, and
// integrands odd in BOTH trig functions inside the radicand, where no chart applies.
func TestOddParityChainNegativeRows(t *testing.T) {
	rows := []string{
		"sin(x)*cos(sqrt(2)*x)*sqrt(1+sin(x)^2)",
		"sin(e+f*x)^3/(a+b*sin(e+f*x)^2)",
		"x*sin(e+f*x)*sqrt(a+b*sin(e+f*x)^2)",
		"sin(e+f*x)*sqrt(a+b*x)",
		"sin(e+f*x)*(a+b*sin(e+f*x)^2)^sin(e+f*x)",
		"sin(e+f*x)^p*sqrt(a+b*sin(e+f*x)^2)",
		"sin(e+f*x)^2*sqrt(a+b*sin(e+f*x)+c*cos(e+f*x))",
		"sin(e+f*x)*cos(e+f*x)*sqrt(a+b*sin(e+f*x)*cos(e+f*x))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, proof, _ := oddParityRun(t, integrand)
			if ok {
				t.Fatalf("route accepted %q (should decline): %s", integrand, answer)
			}
			if proof || answer != "" {
				t.Fatalf("declined route leaked proof=%v answer=%q", proof, answer)
			}
		})
	}
}

// The even-parity kappa charts (u = sin theta with kappa = cos/sqrt(cos^2), or the mirror). Every
// row integrates to an AppellF1 form whose FINAL answer, kappa included, must be certified by the
// branch-aware complex-AD verifier against the original integrand; a scaled copy must not be.
func TestOddParityChainKappaAppellF1Rows(t *testing.T) {
	rows := []string{
		"sin(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"sin(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"cos(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"cos(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"csc(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"csc(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"sec(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"sec(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"(a+b*sin(e+f*x)^2)^p",
		"(a+b*sin(c+d*x)^2)^p*tan(c+d*x)^2",
		"cot(c+d*x)^2*(a+b*sin(c+d*x)^2)^p",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, proof, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if !strings.Contains(answer, "AppellF1") || !strings.Contains(answer, "sqrt(") {
				t.Fatalf("expected an AppellF1 answer carrying the kappa factor, got %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
			// kappa is what makes the answer correct where cos(theta) < 0: the answer without its
			// leading kappa factor differentiates to MINUS the integrand there, so the complex-AD
			// verifier must not certify it.
			kappaPrefix := ""
			for _, even := range []string{"cos", "sin"} {
				for _, th := range []string{"e + f*x", "c + d*x"} {
					cand := even + "(" + th + ")/sqrt(" + even + "(" + th + ")^2)*"
					if strings.HasPrefix(answer, cand) {
						kappaPrefix = cand
					}
				}
			}
			if kappaPrefix == "" {
				t.Fatalf("answer does not start with the kappa factor: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, strings.TrimPrefix(answer, kappaPrefix), "x"); v.Certifies() {
				t.Fatalf("the answer WITHOUT kappa was certified: the verifier does not see the cos<0 sign")
			}
		})
	}
}

// sqrt(a+b*sin(theta)^2) is an elliptic integral of the second kind. The route may only decline it
// or ship a special-function answer that the branch-aware complex-AD verifier certifies against the
// original integrand: never an unverified formula.
func TestOddParityChainEllipticIntegrandsDeclineOrCertify(t *testing.T) {
	rows := []string{
		"sqrt(a+b*sin(e+f*x)^2)",
		"1/sqrt(a+b*sin(e+f*x)^2)",
		"sin(e+f*x)*sqrt(a+b*sin(e+f*x))",
		"sqrt(a+b*cos(e+f*x))",
		"1/sqrt(a+b*cos(e+f*x))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, proof, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Logf("declined after %v (acceptable)", elapsed.Round(time.Millisecond))
				return
			}
			t.Logf("%v exactProof=%v answer=%s", elapsed.Round(time.Millisecond), proof, answer)
			if !oddParityHasSpecialFunction(answer) {
				t.Fatalf("an elliptic integrand was accepted with a non-special-function answer: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("accepted answer is not certified by complex AD: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
}

// oddParityTestRenameCaps renames the upper-case parameters A, B, C (which the complex-AD verifier
// cannot tell from a, b, c: cdEval lower-cases names) in both strings, so that an answer to a RUBI row
// can still be certified.
func oddParityTestRenameCaps(t *testing.T, texts ...string) []string {
	t.Helper()
	out := make([]string, len(texts))
	for i, text := range texts {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", text, errs)
		}
		for _, name := range []string{"A", "B", "C"} {
			parsed = substituteSymbolAST(parsed, name, &ast.Symbol{Name: "cap" + name})
		}
		out[i] = formatExpr(parsed)
	}
	return out
}

// The SHIFTED charts (w = 1 - cos theta, answer kappa” H(1 - cos theta), kappa” =
// sin/(sqrt(1-cos) sqrt(1+cos)) locally constant) for radicals of linear functions of cos (or sin):
// every answer is an AppellF1 form, certified by the branch-aware complex-AD verifier on the FINAL
// answer (after renaming the RUBI parameters A,B,C, which collide with a,b,c case-insensitively).
// Rows whose inner integration takes more than 10 s are opt-in (BL_SLOW_TESTS=1).
func TestOddParityChainShiftedAppellF1Rows(t *testing.T) {
	rows := []struct {
		integrand string
		slow      bool
	}{
		{"(a+b*cos(c+d*x))^(1/3)", false},
		{"1/(a+b*cos(c+d*x))^(2/3)", true},
		{"(a+b*cos(c+d*x))^(4/3)", false},
		{"(A+B*cos(c+d*x))/(a+b*cos(c+d*x))^(1/3)", false},
		{"(a+b*cos(c+d*x))^(2/3)*(A+B*cos(c+d*x))", false},
		{"(A+B*cos(c+d*x)+C*cos(c+d*x)^2)/(a+b*cos(c+d*x))^(1/3)", false},
		{"(B*cos(c+d*x)+C*cos(c+d*x)^2)/(a+b*cos(c+d*x))^(2/3)", true},
		// the sin mirror (w = 1 - sin theta)
		{"(a+b*sin(c+d*x))^(1/3)", false},
		{"(A+B*sin(c+d*x))/(a+b*sin(c+d*x))^(1/3)", false},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			if row.slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("set BL_SLOW_TESTS=1: the inner integration takes 20-40 s")
			}
			answer, ok, proof, elapsed := oddParityRun(t, row.integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", row.integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if !strings.Contains(answer, "AppellF1") {
				t.Fatalf("expected an AppellF1 answer, got %s", answer)
			}
			prefix := "sin(c + d*x)/(sqrt(1 - cos(c + d*x))*sqrt(1 + cos(c + d*x)))*"
			if strings.Contains(row.integrand, "sin(c+d*x)") {
				prefix = "cos(c + d*x)/(sqrt(1 - sin(c + d*x))*sqrt(1 + sin(c + d*x)))*"
			}
			if !strings.HasPrefix(answer, prefix) {
				t.Fatalf("answer does not start with kappa'': %s", answer)
			}
			renamed := oddParityTestRenameCaps(t, row.integrand, answer)
			if v := verifyHypergeometricAnswerByComplexAD(renamed[0], renamed[1], "x"); !v.Certifies() {
				t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(renamed[0], "(101/100)*("+renamed[1]+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
			// without kappa'' the answer differentiates to kappa'' times the integrand, wrong where
			// kappa'' = -1
			stripped := oddParityTestRenameCaps(t, strings.TrimPrefix(answer, prefix))[0]
			if v := verifyHypergeometricAnswerByComplexAD(renamed[0], stripped, "x"); v.Certifies() {
				t.Fatalf("the answer WITHOUT kappa'' was certified: the verifier does not see the sign")
			}
		})
	}
}

// Composites the shifted charts must NOT take: the hanging row of the main session (two square
// roots of linear functions of cos, a rational factor) used to run for minutes in the exact core
// and must now be declined at once.
func TestOddParityChainHangingCompositeDeclinesFast(t *testing.T) {
	integrand := "(A+C*cos(c+d*x)^2)/(cos(c+d*x)^(3/2)*sqrt(a+a*cos(c+d*x)))"
	answer, ok, _, elapsed := oddParityRun(t, integrand)
	if ok {
		t.Fatalf("route accepted the hanging composite: %s", answer)
	}
	if elapsed > 5*time.Second {
		t.Fatalf("declined only after %v, want < 5 s", elapsed)
	}
}

// QUARTIC BINOMIALS: sec^k * (a+b sin^4)^p. The image (a+b u^4)^p (1-u^2)^(-k) is split through
// (1-u^2)^(-k) = (1+u^2)^k (1-u^4)^(-k), a sum of x^m (A+B x^4)^p (C+D x^4)^q images (AppellF1 with
// n = 4). The final answer must be certified by the branch-aware complex-AD verifier.
func TestOddParityChainQuarticBinomialRows(t *testing.T) {
	rows := []struct {
		integrand string
		slow      bool
	}{
		{"sec(e+f*x)*(a+b*sin(e+f*x)^4)^p", false},
		{"sec(e+f*x)^3*(a+b*sin(e+f*x)^4)^p", true},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			if row.slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("set BL_SLOW_TESTS=1: the inner integrations take about 10 s")
			}
			answer, ok, proof, elapsed := oddParityRun(t, row.integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", row.integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if !strings.Contains(answer, "AppellF1(1/4,") && !strings.Contains(answer, "AppellF1(3/4,") {
				t.Fatalf("expected the n = 4 AppellF1 form, got %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
}

// MERGED LINEAR RADICALS: (alpha (1 +- cos))^q = kappa3 alpha^q (1 +- cos)^q, kappa3 locally
// constant, merged with the Jacobian's (2-w)^(-1/2) or w^(-1/2) so the image stays a three-factor
// binomial product w^m (1-w)^r (2-w)^s. The final answer must be certified.
func TestOddParityChainMergedRadicalRows(t *testing.T) {
	rows := []string{
		"cos(c+d*x)^(4/3)*(a+a*cos(c+d*x))^(1/3)",
		"cos(c+d*x)^(4/3)*(a+a*cos(c+d*x))^(2/3)",
		"cos(c+d*x)^(5/3)*(a+a*cos(c+d*x))^(2/3)",
		"(a+a*cos(c+d*x))^(1/3)",
		"(a-a*cos(c+d*x))^(2/3)*cos(c+d*x)^(1/3)",
		"(a+a*sin(c+d*x))^(2/3)/sin(c+d*x)^(4/3)",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, proof, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if !strings.Contains(answer, "a^(") {
				t.Fatalf("answer does not carry the merged constant factor alpha^q: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
}

// PARITY SPLIT of cos^q R(cos): cos^q = kappa_q (cos^2)^(q/2), R = E(cos^2) + cos O(cos^2); the odd
// part goes through u = sin, the even part through the kappa chart S'. The final answer must be
// certified. Rows over 5 s are opt-in (BL_SLOW_TESTS=1).
func TestOddParityChainParitySplitRows(t *testing.T) {
	rows := []struct {
		integrand string
		slow      bool
	}{
		{"cos(c+d*x)^(1/3)/(a+b*cos(c+d*x))", false},
		{"1/(cos(c+d*x)^(1/3)*(a+b*cos(c+d*x)))", true},
		{"cos(c+d*x)^(2/3)/(a+b*cos(c+d*x))", true},
		{"1/(cos(c+d*x)^(2/3)*(a+b*cos(c+d*x)))", false},
		{"sin(c+d*x)^(1/3)/(a+b*sin(c+d*x))", false},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			if row.slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("set BL_SLOW_TESTS=1: the inner integrations take 8 s or more")
			}
			answer, ok, proof, elapsed := oddParityRun(t, row.integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", row.integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if !strings.Contains(answer, "AppellF1") {
				t.Fatalf("expected an AppellF1 answer, got %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
}

// Rows with four singular points (beyond AppellF1) that no extension handles: the route declines,
// never ships an unverified answer.
func TestOddParityChainBeyondAppellF1Declines(t *testing.T) {
	for _, integrand := range []string{
		"cos(c+d*x)^(1/3)*(a+b*cos(c+d*x))^(1/3)",
		"(a+b*cos(c+d*x))^(1/3)*(g+h*cos(c+d*x))^(1/3)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, proof, elapsed := oddParityRun(t, integrand)
			t.Logf("ok=%v after %v", ok, elapsed.Round(time.Millisecond))
			if ok && (!oddParityHasSpecialFunction(answer) ||
				!verifyHypergeometricAnswerByComplexAD(integrand, answer, "x").Certifies()) {
				t.Fatalf("accepted %q with an uncertified answer (proof=%v): %s", integrand, proof, answer)
			}
		})
	}
}

// TestOddParityChainImageIdentity checks the substitution itself, with no inner integration: for
// every applicable chart the identity F(x) = h(kept(theta(x))) * d/dx kept(theta(x)) must hold at
// complex sample points and parameter values of both signs (the exactness claim of the doc
// comment: it is an identity of values, so no branch is chosen). A wrong Jacobian sign, a lost
// constant or a mishandled exponent shows here without depending on the inner integrator.
func TestOddParityChainImageIdentity(t *testing.T) {
	rows := []string{
		"sin(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)",
		"csc(e+f*x)^5*sqrt(a+b*sin(e+f*x)^2)",
		"csc(e+f*x)^7*(a+b*sin(e+f*x)^2)^(3/2)",
		"csc(e+f*x)^3/(a+b*sin(e+f*x)^2)^(3/2)",
		"sin(e+f*x)^5/(a+b*sin(e+f*x)^2)^(5/2)",
		"sec(e+f*x)^3/sqrt(a+b*sin(e+f*x)^2)",
		"sec(e+f*x)^5*sqrt(a+b*sin(e+f*x)^2)",
		"cos(e+f*x)*(a+b*sin(e+f*x)^2)^(3/2)",
		"cot(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)",
		"tan(e+f*x)*sqrt(a+b*cos(e+f*x)^2)",
		"-3*cos(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)/c",
		"5*sin(2*x+1)^3/(7*sqrt(3+5*sin(2*x+1)^2))",
		"sin(e+f*x)*sqrt(a+b*csc(e+f*x)^2)",
		"cos(e+f*x)*sqrt(a+b*csc(e+f*x)^2)",
		"sin(e+f*x)^3*sqrt(a+b*cos(e+f*x)^2+c*sin(e+f*x)^4)",
		"csc(e+f*x)*(a+b*sin(e+f*x)^2)^p",
		"sec(e+f*x)^2*cos(e+f*x)*(a+b*sin(e+f*x)^2)^(p+1/3)",
		// even-parity kappa charts
		"sin(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"sin(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"cos(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"cos(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"csc(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"csc(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"sec(e+f*x)^2*(a+b*sin(e+f*x)^2)^p",
		"sec(e+f*x)^4*(a+b*sin(e+f*x)^2)^p",
		"(a+b*sin(e+f*x)^2)^p",
		"(a+b*sin(c+d*x)^2)^p*tan(c+d*x)^2",
		"cot(c+d*x)^2*(a+b*sin(c+d*x)^2)^p",
		"sec(e+f*x)*(a+b*sin(e+f*x)^4)^p",
		"sec(e+f*x)^3*(a+b*sin(e+f*x)^4)^p",
		"-7*cot(e+f*x)^6*sqrt(a+b*sin(e+f*x)^2)/(3*c)",
		"sqrt(a+b*sin(e+f*x)^2)",
		"sin(e+f*x)^2*sqrt(a+b*cos(e+f*x)^2+c*sin(e+f*x)^4)",
		// shifted charts (w = 1 - kept(theta)), including the polynomial-g split
		"(a+b*cos(e+f*x))^(1/3)",
		"(g+h*cos(e+f*x))/(a+b*cos(e+f*x))^(2/3)",
		"(a+b*cos(e+f*x))^(2/3)*(g+h*cos(e+f*x))",
		"(g+h*cos(e+f*x)+k*cos(e+f*x)^2)/(a+b*cos(e+f*x))^(1/3)",
		"(h*cos(e+f*x)+k*cos(e+f*x)^2)/(a+b*cos(e+f*x))^(2/3)",
		"cos(e+f*x)^(4/3)*(a+a*cos(e+f*x))^(2/3)",
		"1/(cos(e+f*x)^(1/3)*(a+b*cos(e+f*x)))",
		"cos(e+f*x)^(2/3)/(a+b*cos(e+f*x))",
		"sin(e+f*x)^(1/3)/(a+b*sin(e+f*x))",
		"(g+h*sin(e+f*x)+k*sin(e+f*x)^2)*(a+b*sin(e+f*x))^(1/3)",
		"-3*cos(e+f*x)^2*(a+b*cos(e+f*x))^(1/3)/c",
		"sqrt(a+b*cos(e+f*x))",
		"5*(2+3*cos(2*x+1))^(1/3)*cos(2*x+1)/7",
		// merged linear radicals (kappa3) in the shifted chart
		"cos(e+f*x)^(4/3)*(a+a*cos(e+f*x))^(1/3)",
		"cos(e+f*x)^(5/3)*(a+a*cos(e+f*x))^(2/3)",
		"(a+a*cos(e+f*x))^(1/3)",
		"sqrt(a+a*cos(e+f*x))",
		"(a-a*cos(e+f*x))^(1/3)*cos(e+f*x)^(1/3)",
		"(-2-2*cos(e+f*x))^(1/3)*cos(e+f*x)^(1/3)",
		"(a+a*sin(e+f*x))^(2/3)/sin(e+f*x)^(1/3)",
		// parity split of cos^q R(cos) and sin^q R(sin)
		"cos(e+f*x)^(1/3)/(a+b*cos(e+f*x))",
		"1/(cos(e+f*x)^(1/3)*(a+b*cos(e+f*x)))",
		"cos(e+f*x)^(2/3)/(a+b*cos(e+f*x))",
		"1/(cos(e+f*x)^(2/3)*(a+b*cos(e+f*x)))",
		"(g+h*cos(e+f*x)^2)*cos(e+f*x)^(1/3)/(a+b*cos(e+f*x)+c*cos(e+f*x)^2)",
		"sin(e+f*x)^(1/3)/(a+b*sin(e+f*x))",
		"3*sin(e+f*x)^(-2/3)*(g+h*sin(e+f*x))/(c*(a+b*sin(e+f*x)))",
	}
	xs := []complex128{complex(0.31, 0.17), complex(-0.52, 0.23), complex(0.9, -0.41), complex(-1.3, -0.29)}
	bindings := []map[string]complex128{
		{"a": 2.5, "b": 1.5, "c": 0.7, "d": 1.1, "e": 0.4, "f": 1.3, "p": 0.35, "g": 0.8, "h": 1.4, "k": 0.6},
		{"a": -1.7, "b": 2.2, "c": -0.9, "d": -0.7, "e": -0.6, "f": -0.8, "p": 1.6, "g": -0.8, "h": 1.4, "k": -0.6},
		{"a": 1.9, "b": -2.3, "c": 1.1, "d": 2.4, "e": 0.9, "f": 2.1, "p": -0.45, "g": 0.8, "h": -1.4, "k": 0.6},
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			theta, uVar, cands, ok := oddParityPlan(parsed, "x")
			if !ok || len(cands) == 0 {
				t.Fatalf("plan declined %q", integrand)
			}
			for _, cand := range cands {
				checked := 0
				for _, binding := range bindings {
					for _, x := range xs {
						env := map[string]complex128{"x": x}
						for k, v := range binding {
							env[k] = v
						}
						lhs, err := cdEval(parsed, "x", env)
						if err != nil {
							continue
						}
						var total complex128
						evaluated := true
						for _, part := range oddParityTestParts(cand) {
							var kept ast.Expr = ast.NewCall(part.chart.kept, cloneExprAST(theta))
							if part.chart.shifted {
								kept = ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), kept)
							}
							u, err := cdEval(kept, "x", env)
							if err != nil {
								evaluated = false
								break
							}
							env2 := map[string]complex128{strings.ToLower(uVar): u.v}
							for k, v := range binding {
								env2[k] = v
							}
							var h complex128
							for _, image := range part.images {
								hv, err := cdEval(image, "\x00none", env2)
								if err != nil {
									evaluated = false
									break
								}
								h += hv.v
							}
							if !evaluated {
								break
							}
							if len(cand.parts) == 0 && len(cand.split) > 0 {
								// the split images sum to the image as is
								var splitSum complex128
								for _, sp := range cand.split {
									pv, perr := cdEval(sp, "\x00none", env2)
									if perr != nil {
										evaluated = false
										break
									}
									splitSum += pv.v
								}
								if evaluated {
									whole, werr := cdEval(cand.image, "\x00none", env2)
									if werr != nil {
										evaluated = false
										break
									}
									if cmplx.Abs(splitSum-whole.v) > 1e-8*(1+cmplx.Abs(whole.v)) {
										t.Fatalf("chart %s: split images sum to %v but the image is %v at x=%v params=%v",
											part.chart.kept, splitSum, whole.v, x, binding)
									}
								}
							}
							contribution := h * u.d
							factors := append([]ast.Expr(nil), part.extra...)
							if part.chart.kappa || part.chart.shifted {
								factors = append(factors, oddParityTestKappa(part.chart, theta))
							}
							for _, factor := range factors {
								kv, err := cdEval(factor, "x", env)
								if err != nil {
									evaluated = false
									break
								}
								// a locally constant factor: derivative zero (off the cuts), modulus one
								if cmplx.Abs(kv.d) > 1e-8 {
									t.Fatalf("chart %s: D(%s) = %v at x=%v, want 0", part.chart.kept, formatExpr(factor), kv.d, x)
								}
								if math.Abs(cmplx.Abs(kv.v)-1) > 1e-9 {
									t.Fatalf("chart %s: |%s| = %v at x=%v, want 1", part.chart.kept, formatExpr(factor), cmplx.Abs(kv.v), x)
								}
								contribution *= kv.v
							}
							if !evaluated {
								break
							}
							total += contribution
						}
						if !evaluated {
							continue
						}
						if cmplx.Abs(lhs.v-total) > 1e-9*(1+cmplx.Abs(lhs.v)) {
							t.Fatalf("chart %s: F(x)=%v but the substitution gives %v at x=%v params=%v",
								cand.chart.kept, lhs.v, total, x, binding)
						}
						checked++
					}
				}
				if checked < 6 {
					t.Fatalf("chart %s: only %d sample points evaluated", cand.chart.kept, checked)
				}
			}
		})
	}
}

// oddParityTestParts returns the parts of a candidate for the identity check: the image as is (not the
// split) for a one-chart candidate.
func oddParityTestParts(cand oddParityCandidate) []oddParityPart {
	if len(cand.parts) > 0 {
		return cand.parts
	}
	return []oddParityPart{{chart: cand.chart, images: []ast.Expr{cand.image}, extra: cand.extra}}
}

// oddParityTestKappa builds the locally constant factor of a kappa chart,
// even(theta)/sqrt(even(theta)^2), or of a shifted chart,
// even(theta)/(sqrt(1-kept(theta))*sqrt(1+kept(theta))).
func oddParityTestKappa(chart oddParityChart, theta ast.Expr) ast.Expr {
	evenCall := func() ast.Expr { return ast.NewCall(chart.even, cloneExprAST(theta)) }
	keptCall := func() ast.Expr { return ast.NewCall(chart.kept, cloneExprAST(theta)) }
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	if chart.shifted {
		return ast.NewDiv(evenCall(), ast.NewMul(
			ast.NewCall("sqrt", ast.NewSub(one(), keptCall())),
			ast.NewCall("sqrt", ast.NewAdd(one(), keptCall()))))
	}
	return ast.NewDiv(evenCall(), ast.NewCall("sqrt", ast.NewPower(evenCall(), ast.NewNumberLiteral(big.NewRat(2, 1)))))
}

// The plan applies exactly the documented charts, in the documented order (odd charts C and S
// first, then the kappa charts S' and C'; a quote marks a kappa chart). The tangent and cotangent
// charts (Ferratica-klwpd) are appended after all of these and are pinned by
// trig_tangent_chart_klwpd_test.go, so they are left out of the list here: this test pins which of
// the OLDER charts apply, and an input only a tangent chart takes counts as "no older chart".
func TestOddParityChainChartSelection(t *testing.T) {
	cases := []struct {
		integrand string
		want      []string // kept function of each applicable chart, in order; nil = no chart
	}{
		// odd charts; the kappa charts need an even power of u after the Jacobian is removed
		{"sin(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)", []string{"cos"}},
		{"cos(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)", []string{"sin"}},
		{"cos(e+f*x)^3*sqrt(a+b*cos(e+f*x)^2)", []string{"sin"}},
		{"cot(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)", []string{"cos", "sin"}},
		{"sin(e+f*x)*sqrt(a+b*cos(e+f*x)^2)", []string{"cos"}},
		{"sin(e+f*x)*cos(e+f*x)*sqrt(a+b*cos(e+f*x)^2)", []string{"cos", "sin"}},
		{"cos(e+f*x)^3*sqrt(a+b*sin(e+f*x))", []string{"sin"}},
		// kappa charts (a quote marks them): even in u
		{"sin(e+f*x)^2*(a+b*sin(e+f*x)^2)^p", []string{"sin'", "cos'"}},
		{"(a+b*sin(e+f*x)^2)^p", []string{"sin'", "cos'"}},
		{"sin(e+f*x)^2*(a+b*cos(e+f*x)^2)^p", []string{"sin'", "cos'"}},
		// a radical of a linear function of u is not even in u: no kappa chart
		{"cos(e+f*x)^2*sqrt(a+b*sin(e+f*x))", nil},
		{"sin(e+f*x)^3*sqrt(1+sin(e+f*x))", []string{"sin~"}},
		// shifted charts (a tilde marks them)
		{"(a+b*cos(e+f*x))^(1/3)", []string{"cos~"}},
		{"(A+B*cos(e+f*x))/(a+b*cos(e+f*x))^(2/3)", []string{"cos~"}},
		{"cos(e+f*x)^(4/3)*(a+a*cos(e+f*x))^(2/3)", []string{"cos~"}},
		{"sin(e+f*x)^(1/3)/(a+b*sin(e+f*x))", []string{"sin~", "parity"}},
		{"cos(e+f*x)^(1/3)/(a+b*cos(e+f*x))", []string{"cos~", "parity"}},
		{"cos(e+f*x)^(4/3)*(a+a*cos(e+f*x))^(1/3)", []string{"cos~"}},
		// quartic binomial: the odd chart S, whose (1-u^2)^(-k) is split through 1-u^4
		{"sec(e+f*x)*(a+b*sin(e+f*x)^4)^p", []string{"sin"}},
		{"sec(e+f*x)^3*(a+b*sin(e+f*x)^4)^p", []string{"sin"}},
		{"sqrt(a+b*cos(e+f*x))", []string{"cos~"}},
		// two square roots only: the hanging composite is not handled
		{"(A+C*cos(c+d*x)^2)/(cos(c+d*x)^(3/2)*sqrt(a+a*cos(c+d*x)))", nil},
		// sin and cos both present, or a non-linear radicand: no shifted chart
		{"sin(e+f*x)*(a+b*cos(e+f*x))^(1/3)", []string{"cos"}},
		{"sin(e+f*x)^2*(a+b*cos(e+f*x))^(1/3)", nil},
		{"(a+b*cos(e+f*x)^2)^(1/3)", []string{"sin'", "cos'"}},
		{"(a+b*cos(e+f*x)^3)^(1/3)", nil},
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", tc.integrand, errs)
		}
		_, _, cands, ok := oddParityPlan(parsed, "x")
		var older []oddParityCandidate
		for _, c := range cands {
			if !c.chart.tangent {
				older = append(older, c)
			}
		}
		if tc.want == nil {
			if len(older) > 0 {
				t.Fatalf("%q: plan accepted, want no chart", tc.integrand)
			}
			continue
		}
		if !ok || len(older) == 0 {
			t.Fatalf("plan declined %q", tc.integrand)
		}
		var got []string
		for _, c := range older {
			label := c.chart.kept
			if c.chart.kappa {
				label += "'"
			}
			if c.chart.shifted {
				label += "~"
			}
			if len(c.parts) > 0 {
				label = "parity"
			}
			got = append(got, label)
		}
		if strings.Join(got, ",") != strings.Join(tc.want, ",") {
			t.Fatalf("%q: charts %v, want %v", tc.integrand, got, tc.want)
		}
	}
}
