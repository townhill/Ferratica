package polynomial

// Ferratica-pdx05: RUBI comparison of PARAMETRIC trig/radical rows.
//
// rubiTrigCarrierEquivalent used to DECIDE "not equal" for every trig + radical integrand that
// mentioned any symbol besides the variable, without evaluating anything, so every correct
// parametric row (RUBI 4.2.4.2: (A + B cos + C cos^2) (a + a cos)^(m/2) cos^(n/2), ...) read DIFFER
// whatever its derivative. It now asks verifyRenderedAnswerNumeric, the both-sign complex
// derivative check of rootsum_rendered_verify.go; only a Match counts as equality.
//
// The rows below are verbatim rows of the RUBI 4.2.4.2 suite: the computed answer ("answer") and
// RUBI's own antiderivative ("rubi"). Nothing here calls the integrator, so the tests are
// millisecond-fast and cannot hang.

import (
	"regexp"
	"strings"
	"testing"
)

type pdx05Row struct {
	name, integrand, answer, rubi string
}

var pdx05Rows = []pdx05Row{
	{
		name:      "cosSqrtLowPower",
		integrand: `cos(c+d*x)^3*(A+C*cos(c+d*x)^2)*sqrt(a+a*cos(c+d*x))`,
		answer:    `(((1782*(sin(c + x*d)/(1 + cos(c + x*d)))^11 + 13266*(sin(c + x*d)/(1 + cos(c + x*d)))^9 + 28116*(sin(c + x*d)/(1 + cos(c + x*d)))^7 + 30492*(sin(c + x*d)/(1 + cos(c + x*d)))^5 + 20790*(sin(c + x*d)/(1 + cos(c + x*d)))^3 + (6930*sin(c + x*d))/(1 + cos(c + x*d)))*A + (1510*(sin(c + x*d)/(1 + cos(c + x*d)))^11 + 11770*(sin(c + x*d)/(1 + cos(c + x*d)))^9 + 17820*(sin(c + x*d)/(1 + cos(c + x*d)))^7 + 32340*(sin(c + x*d)/(1 + cos(c + x*d)))^5 + 11550*(sin(c + x*d)/(1 + cos(c + x*d)))^3 + (6930*sin(c + x*d))/(1 + cos(c + x*d)))*C)*sqrt((2*a)/((sin(c + x*d)/(1 + cos(c + x*d)))^2 + 1)))/((3465*(sin(c + x*d)/(1 + cos(c + x*d)))^10 + 17325*(sin(c + x*d)/(1 + cos(c + x*d)))^8 + 34650*(sin(c + x*d)/(1 + cos(c + x*d)))^6 + 34650*(sin(c + x*d)/(1 + cos(c + x*d)))^4 + 17325*(sin(c + x*d)/(1 + cos(c + x*d)))^2 + 3465)*d)`,
		rubi:      `4/1155*(99*A+80*C)*(a+a*cos(c+d*x))^(3/2)*sin(c+d*x)/(a*d)+4/495*a*(99*A+80*C)*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))+2/693*a*(99*A+80*C)*cos(c+d*x)^3*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))+2/99*a*C*cos(c+d*x)^4*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))-8/3465*(99*A+80*C)*sin(c+d*x)*sqrt(a+a*cos(c+d*x))/d+2/11*C*cos(c+d*x)^4*sin(c+d*x)*sqrt(a+a*cos(c+d*x))/d`,
	},
	{
		name:      "inverseSqrtWithLog",
		integrand: `(A+C*cos(c+d*x)^2)/sqrt(a+a*cos(c+d*x))`,
		answer:    `((-4)*(sin(c + x*d)/(1 + cos(c + x*d)))^3*C*sqrt((2*a)/((sin(c + x*d)/(1 + cos(c + x*d)))^2 + 1)))/((3*(sin(c + x*d)/(1 + cos(c + x*d)))^2 + 3)*d*a) + (A + C)/(2*d*a)*sqrt(2*a)*log(((4*sin(c + x*d))/(1 + cos(c + x*d))*a + (2*sqrt((2*a)/((sin(c + x*d)/(1 + cos(c + x*d)))^2 + 1))*(sin(c + x*d)/(1 + cos(c + x*d)))^2 + 2*sqrt((2*a)/((sin(c + x*d)/(1 + cos(c + x*d)))^2 + 1)))*sqrt(2*a))/((4*sin(c + x*d))/(1 + cos(c + x*d))*a - (2*sqrt((2*a)/((sin(c + x*d)/(1 + cos(c + x*d)))^2 + 1))*(sin(c + x*d)/(1 + cos(c + x*d)))^2 + 2*sqrt((2*a)/((sin(c + x*d)/(1 + cos(c + x*d)))^2 + 1)))*sqrt(2*a)))`,
		rubi:      `(A+C)*atanh(sin(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+a*cos(c+d*x))))*sqrt(2)/(d*sqrt(a))-4/3*C*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))+2/3*C*sin(c+d*x)*sqrt(a+a*cos(c+d*x))/(a*d)`,
	},
	{
		name:      "cosHalfPowerInDenominator",
		integrand: `(A+C*cos(c+d*x)^2)/(cos(c+d*x)^(5/2)*sqrt(a+a*cos(c+d*x)))`,
		answer:    `((4*sqrt((1 - tan((1/2)*c + (1/2)*x*d)^2)/(tan((1/2)*c + (1/2)*x*d)^2 + 1))*tan((1/2)*c + (1/2)*x*d)^5 + 4*sqrt((1 - tan((1/2)*c + (1/2)*x*d)^2)/(tan((1/2)*c + (1/2)*x*d)^2 + 1))*tan((1/2)*c + (1/2)*x*d)^3)*A*sqrt((2*a)/(tan((1/2)*c + (1/2)*x*d)^2 + 1)))/((3*tan((1/2)*c + (1/2)*x*d)^4 - 6*tan((1/2)*c + (1/2)*x*d)^2 + 3)*d*a) + (A + C)/(2*d*a)*(-2)*sqrt(2*a)*arctan((((-2)*sqrt((2*a)/(tan((1/2)*c + (1/2)*x*d)^2 + 1))*sqrt((1 - tan((1/2)*c + (1/2)*x*d)^2)/(tan((1/2)*c + (1/2)*x*d)^2 + 1))*tan((1/2)*c + (1/2)*x*d)^2 - 2*sqrt((2*a)/(tan((1/2)*c + (1/2)*x*d)^2 + 1))*sqrt((1 - tan((1/2)*c + (1/2)*x*d)^2)/(tan((1/2)*c + (1/2)*x*d)^2 + 1)))*sqrt(2*a))/((-4)*tan((1/2)*c + (1/2)*x*d)*a))`,
		rubi:      `(A+C)*arctan(sin(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(cos(c+d*x))*sqrt(a+a*cos(c+d*x))))*sqrt(2)/(d*sqrt(a))+2/3*A*sin(c+d*x)/(d*cos(c+d*x)^(3/2)*sqrt(a+a*cos(c+d*x)))-2/3*A*sin(c+d*x)/(d*sqrt(cos(c+d*x))*sqrt(a+a*cos(c+d*x)))`,
	},
	{
		name:      "secSevenHalves",
		integrand: `(A+C*cos(c+d*x)^2)*sec(c+d*x)^(7/2)*sqrt(a+a*cos(c+d*x))`,
		answer:    `(((14*sqrt(sec(c + x*d))*(sin(c + x*d)/(1 + cos(c + x*d)))^5 - 20*sqrt(sec(c + x*d))*(sin(c + x*d)/(1 + cos(c + x*d)))^3 + (30*sqrt(sec(c + x*d))*sin(c + x*d))/(1 + cos(c + x*d)))*A + (30*sqrt(sec(c + x*d))*(sin(c + x*d)/(1 + cos(c + x*d)))^5 - 60*sqrt(sec(c + x*d))*(sin(c + x*d)/(1 + cos(c + x*d)))^3 + (30*sqrt(sec(c + x*d))*sin(c + x*d))/(1 + cos(c + x*d)))*C)*sqrt((2*a)/((sin(c + x*d)/(1 + cos(c + x*d)))^2 + 1)))/((15*(sin(c + x*d)/(1 + cos(c + x*d)))^4 - 30*(sin(c + x*d)/(1 + cos(c + x*d)))^2 + 15)*d)`,
		rubi:      `2/15*a*A*sec(c+d*x)^(3/2)*sin(c+d*x)/(d*sqrt(a+a*cos(c+d*x)))+2/5*A*sec(c+d*x)^(5/2)*sin(c+d*x)*sqrt(a+a*cos(c+d*x))/d+2/15*a*(8*A+15*C)*sin(c+d*x)*sqrt(sec(c+d*x))/(d*sqrt(a+a*cos(c+d*x)))`,
	},
}

// pdx05SwapAC exchanges the parameters A and C.
func pdx05SwapAC(s string) string {
	a := regexp.MustCompile(`\bA\b`)
	c := regexp.MustCompile(`\bC\b`)
	s = a.ReplaceAllString(s, "@@")
	s = c.ReplaceAllString(s, "A")
	return strings.ReplaceAll(s, "@@", "C")
}

// Both antiderivatives of every row are confirmed, in both directions of the comparison, and
// stay confirmed under an additive constant (the comparison is up to a constant).
func TestPdx05ParametricTrigCarrierRowsAreConfirmed(t *testing.T) {
	for _, r := range pdx05Rows {
		t.Run(r.name, func(t *testing.T) {
			if !exprHasSymbolsOtherThan(mustParseExpr(t, r.integrand), "x") {
				t.Fatalf("row %s is not parametric: %s", r.name, r.integrand)
			}
			if ok, decided := rubiTrigCarrierEquivalent(r.integrand, "x", r.answer); !decided || !ok {
				t.Errorf("rubiTrigCarrierEquivalent(answer) = (%v, decided %v), want (true, true)", ok, decided)
			}
			if ok, decided := rubiTrigCarrierEquivalent(r.integrand, "x", r.rubi); !decided || !ok {
				t.Errorf("rubiTrigCarrierEquivalent(rubi) = (%v, decided %v), want (true, true)", ok, decided)
			}
			if !RubiResultEquivalent(r.integrand, "x", r.answer, r.rubi) {
				t.Errorf("our answer is not confirmed against RUBI's")
			}
			// The two strings differ, so this exercises the verifier, not the string shortcut.
			if !RubiResultEquivalent(r.integrand, "x", r.rubi, r.answer) {
				t.Errorf("RUBI's own answer is not confirmed as the result")
			}
			if !RubiResultEquivalent(r.integrand, "x", "("+r.answer+")+3", r.rubi) {
				t.Errorf("an additive constant must not change the verdict")
			}
		})
	}
}

// Wrong answers are never confirmed: a 1% scale error, a doubled answer, a negated answer, and
// the parameters A and C exchanged.
func TestPdx05ParametricTrigCarrierRejectsWrongAnswers(t *testing.T) {
	for _, r := range pdx05Rows {
		t.Run(r.name, func(t *testing.T) {
			for label, bad := range map[string]string{
				"scaled 1.01": "(101/100)*(" + r.answer + ")",
				"negated":     "-(" + r.answer + ")",
				"doubled":     "2*(" + r.answer + ")",
				"A<->C":       pdx05SwapAC(r.answer),
				"rubi 1.01":   "(101/100)*(" + r.rubi + ")",
			} {
				if bad == r.answer || bad == r.rubi {
					t.Fatalf("%s: mutation did not change the answer", label)
				}
				if RubiResultEquivalent(r.integrand, "x", bad, r.rubi) {
					t.Errorf("%s: a wrong answer was confirmed", label)
				}
				if got := verifyRenderedAnswerNumeric(r.integrand, bad, "x"); got == renderedMatch {
					t.Errorf("%s: verdict Match for a wrong answer", label)
				}
			}
			// A gross error is a confirmed Mismatch, not merely an indecisive Decline.
			for label, bad := range map[string]string{
				"negated": "-(" + r.answer + ")",
				"doubled": "2*(" + r.answer + ")",
			} {
				if got := verifyRenderedAnswerNumeric(r.integrand, bad, "x"); got != renderedMismatch {
					t.Errorf("%s: verdict %v, want Mismatch", label, got)
				}
			}
		})
	}
}

// A parameter radical has no sign. RUBI's answer for the sec^(7/2) row writes the radical
// sqrt(a + a cos(c + d x)) in every term. Replace it by
//
//	sqrt(a^2*(1 + cos(c + d x)))/sqrt(a)
//
// which is the same function for a > 0 (a*sqrt(u)/sqrt(a) = sqrt(a)*sqrt(u)) and MINUS it for
// a < 0 (|a|/sqrt(a) = -sqrt(a)), on the real line already: every term carries one such radical, so
// the whole answer is negated for a < 0 and D(answer) = -integrand there. Sampling positive
// parameters only would confirm it; the both-sign sweep must not.
func TestPdx05ParametricTrigCarrierRightOnlyForPositiveParameterIsRejected(t *testing.T) {
	r := pdx05Rows[3]
	const radical = "sqrt(a+a*cos(c+d*x))"
	if !strings.Contains(r.rubi, radical) {
		t.Fatalf("row %s no longer contains %s", r.name, radical)
	}
	bad := strings.ReplaceAll(r.rubi, radical, "(sqrt(a^2*(1+cos(c+d*x)))/sqrt(a))")
	if RubiResultEquivalent(r.integrand, "x", bad, r.answer) {
		t.Errorf("an answer that is right only for a > 0 was confirmed:\n%s", bad)
	}
	if got := verifyRenderedAnswerNumeric(r.integrand, bad, "x"); got != renderedMismatch {
		t.Errorf("verdict %v, want Mismatch (a < 0 bindings disagree)", got)
	}
	// The original is still confirmed (the rewrite, not the radical, is what is wrong).
	if got := verifyRenderedAnswerNumeric(r.integrand, r.rubi, "x"); got != renderedMatch {
		t.Errorf("RUBI's own answer: verdict %v, want Match", got)
	}
}

// Merging sqrt(a)*sqrt(u) for sqrt(a*u) is exact for every real x and every real a here (1 + cos is
// non-negative on the real line), but not as a function on C: for a < 0 the two differ by the
// unwinding factor -1 wherever Im(1 + cos(c + d x)) > 0 (Corless-Jeffrey 1996, pp.30-31). The
// verifier's Mismatch is a statement about the principal-branch function on the plane
// (rootsum_rendered_verify.go, WHAT MISMATCH CLAIMS), so this rewrite is refused even though a
// real-line check accepts it. Pinned so that a change to that contract is a visible decision.
func TestPdx05ParametricTrigCarrierMergedRadicalIsABranchMismatchOnC(t *testing.T) {
	r := pdx05Rows[3]
	const radical = "sqrt(a+a*cos(c+d*x))"
	bad := strings.ReplaceAll(r.rubi, radical, "(sqrt(a)*sqrt(1+cos(c+d*x)))")
	if bad == r.rubi {
		t.Fatalf("row %s no longer contains %s", r.name, radical)
	}
	if got := verifyRenderedAnswerNumeric(r.integrand, bad, "x"); got != renderedMismatch {
		t.Errorf("verdict %v, want Mismatch on C for a < 0", got)
	}
	if RubiResultEquivalent(r.integrand, "x", bad, r.answer) {
		t.Errorf("a branch-wrong merged radical was confirmed")
	}
}

// verifyRenderedAnswerNumeric is verifyRenderedRootSumNumeric for any answer, and agrees with it
// on a root-sum answer.
func TestPdx05VerifyRenderedAnswerNumericIsTheGeneralizedRootSumVerifier(t *testing.T) {
	const integrand = "1/(x^2+1)"
	const sum = "Σ_{z: z^2 + 1/4 = 0} z*log(2*z*x - 1)"
	if got := verifyRenderedRootSumNumeric(integrand, sum, "x"); got != renderedMatch {
		t.Fatalf("root-sum verdict %v, want Match", got)
	}
	if got := verifyRenderedAnswerNumeric(integrand, sum, "x"); got != renderedMatch {
		t.Errorf("general verdict on the root-sum answer %v, want Match", got)
	}
	// A plain answer is not a root-sum answer: the root-sum entry point declines it, the general
	// one decides it.
	if got := verifyRenderedRootSumNumeric(integrand, "atan(x)", "x"); got != renderedDecline {
		t.Errorf("root-sum verifier on a plain answer: %v, want Decline", got)
	}
	if got := verifyRenderedAnswerNumeric(integrand, "atan(x)", "x"); got != renderedMatch {
		t.Errorf("general verifier on atan(x): %v, want Match", got)
	}
	// Mismatch, decline and syntax errors are never Match.
	for _, bad := range []string{"atan(2*x)", "atan(x)+x", "atan(", "", "b*atan(x)"} {
		if got := verifyRenderedAnswerNumeric(integrand, bad, "x"); got == renderedMatch {
			t.Errorf("verdict Match for %q", bad)
		}
	}
	// Parametric: sqrt(a*x) vs sqrt(a)*sqrt(x) is a parameter-sign identity. D sqrt(a*x) =
	// a/(2 sqrt(a*x)) is the integrand; the merged radical is wrong for a < 0 on part of C.
	if got := verifyRenderedAnswerNumeric("a/(2*sqrt(a*x))", "sqrt(a*x)", "x"); got != renderedMatch {
		t.Errorf("sqrt(a*x): verdict %v, want Match", got)
	}
	if got := verifyRenderedAnswerNumeric("a/(2*sqrt(a*x))", "sqrt(a)*sqrt(x)", "x"); got == renderedMatch {
		t.Errorf("sqrt(a)*sqrt(x) for a/(2*sqrt(a*x)): verdict Match, want a branch Mismatch")
	}
}
