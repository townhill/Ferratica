package polynomial

import (
	"math"
	"strings"
	"testing"
)

// Ferratica-ewku2. Two defects made (c*x)^(-1-5/4*n)/(a+b*x^n) read DIFFER although its answer
// is correct, while the sibling with 3/4 passed:
//
//  1. evalRootSumAnswerReal spliced each block's value into the answer with "%.17g". A value below 1e-4
//     prints in exponent notation, 4.97e-05, which the parser then read as 4.97*e - 05 with Euler's e.
//  2. every rendered verifier declined a defining polynomial that mentions the variable, although here
//     it does so only through the locally constant unit exp((n/4)*(log(x) - log(x*c))).

// TestEwku2RootSumBlockValueIsSplicedInDecimal: a block whose value is tiny, or huge, must be read back
// as that value. The expected values are computed by hand from the two roots z = +-1.
func TestEwku2RootSumBlockValueIsSplicedInDecimal(t *testing.T) {
	cases := []struct {
		name   string
		answer string
		want   func(x float64) float64
	}{
		{"tiny block", "x + Σ_{z: z^2 - 1 = 0} (z/100000)*log(x + 2 + z)",
			func(x float64) float64 { return x + (math.Log(x+3)-math.Log(x+1))/100000 }},
		{"tinier block", "x + Σ_{z: z^2 - 1 = 0} (z/100000000)*log(x + 2 + z)",
			func(x float64) float64 { return x + (math.Log(x+3)-math.Log(x+1))/100000000 }},
		{"huge block", "x + Σ_{z: z^2 - 1 = 0} (z*10^20)*log(x + 2 + z)",
			func(x float64) float64 { return x + (math.Log(x+3)-math.Log(x+1))*1e20 }},
		{"ordinary block", "x + Σ_{z: z^2 - 1 = 0} z*log(x + 2 + z)",
			func(x float64) float64 { return x + math.Log(x+3) - math.Log(x+1) }},
	}
	for _, tc := range cases {
		for _, x := range []float64{0.25, 1, 3.5} {
			got, ok := evalRootSumAnswerReal(tc.answer, "x", map[string]float64{"x": x})
			want := tc.want(x)
			if !ok || math.Abs(got-want) > 1e-12*(1+math.Abs(want)) {
				t.Errorf("%s at x=%v: got %v (ok=%v), want %v", tc.name, x, got, ok, want)
			}
		}
	}
}

// ewku2Unit is a locally constant, not constant, unit: exp((1/2)*(log(x) - log(-3*x))) is +i/sqrt(3) for
// Im x > 0 and -i/sqrt(3) for Im x < 0 (log(-3*x) = log(x) + log(3) -+ i*pi there; Corless-Jeffrey 1996,
// eq. 5 p.29), and its derivative vanishes off the real axis.
const ewku2Unit = "exp((1/2)*(log(x) - log(-3*x)))"

// TestEwku2StationaryRootsAreVerified: the roots of z^2 - U are +-sqrt(U) with U locally constant, so
// d/dx Σ z*log(x + z) = Σ z/(x + z) = -2*U/(x^2 - U). The sweep must Match it, and must refute the
// answer scaled by 11/10 and the answer with a root-independent error.
func TestEwku2StationaryRootsAreVerified(t *testing.T) {
	integrand := "-2*" + ewku2Unit + "/(x^2 - " + ewku2Unit + ")"
	answer := "Σ_{z: z^2 - " + ewku2Unit + " = 0} z*log(x + z)"
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
		t.Fatalf("correct answer with a locally constant coefficient: got %v, want Match", v)
	}
	for name, tampered := range map[string]string{
		"scaled by 11/10":         "(11/10)*" + answer,
		"extra term":              answer + " + x/10",
		"constant read for U":     "Σ_{z: z^2 - 1/sqrt(3) = 0} z*log(x + z)",
		"wrong unit in the block": strings.Replace(answer, "(1/2)", "(1/3)", 1),
	} {
		if v := verifyRenderedAnswerNumeric(integrand, tampered, "x"); v == renderedMatch {
			t.Errorf("%s: got Match for a wrong answer", name)
		}
	}
	if v := verifyRenderedAnswerNumeric(integrand, "(11/10)*"+answer, "x"); v != renderedMismatch {
		t.Errorf("11/10 control: got %v, want Mismatch", v)
	}
}

// TestEwku2MovingRootsNeverMatch: when the roots really depend on x, holding them fixed gives the wrong
// derivative. Each integrand below is exactly that wrong, fixed-root derivative, so a verifier that
// froze the polynomial without proving the roots stationary would report Match.
func TestEwku2MovingRootsNeverMatch(t *testing.T) {
	cases := []struct{ name, integrand, answer string }{
		// Σ z/(x+z+3) over z = +-sqrt(x).
		{"z^2 - x", "-2*x/((x+3)^2 - x)", "Σ_{z: z^2 - x = 0} z*log(x + z + 3)"},
		// Σ z/(x+z+3) over z = +-exp(x/2).
		{"z^2 - exp(x)", "-2*exp(x)/((x+3)^2 - exp(x))", "Σ_{z: z^2 - exp(x) = 0} z*log(x + z + 3)"},
		// A unit times a moving factor: U is locally constant, U*x is not.
		{"z^2 - U*x", "-2*" + ewku2Unit + "*x/((x+3)^2 - " + ewku2Unit + "*x)",
			"Σ_{z: z^2 - " + ewku2Unit + "*x = 0} z*log(x + z + 3)"},
		// The variable in the leading coefficient: roots +-1/sqrt(x).
		{"x*z^2 - 1", "-2/(x*(x+3)^2 - 1)", "Σ_{z: x*z^2 - 1 = 0} z*log(x + z + 3)"},
	}
	for _, tc := range cases {
		if v := verifyRenderedAnswerNumeric(tc.integrand, tc.answer, "x"); v != renderedDecline {
			t.Errorf("%s: got %v, want Decline (the roots move with x)", tc.name, v)
		}
	}
}

// TestEwku2FreezeRejectsMovingCoefficient pins the per-sample premise itself.
func TestEwku2FreezeRejectsMovingCoefficient(t *testing.T) {
	block := func(answer string) []numericRootSumBlock {
		_, blocks, err := extractNumericRootSums(answer)
		if err != nil || len(blocks) != 1 {
			t.Fatalf("extract %q: %v", answer, err)
		}
		return blocks
	}
	x := complex(0.7, 0.4)
	stationary := block("Σ_{z: z^2 - " + ewku2Unit + " = 0} z*log(x + z)")
	frozen, roots, ok := rsFreezeBlocksAt(stationary, make([]rsBlockRoots, 1), nil, "x", x)
	if !ok || len(roots) != 1 || len(roots[0].r64) != 2 {
		t.Fatalf("locally constant coefficient did not freeze: ok=%v", ok)
	}
	if exprMentionsSymbol(frozen[0].rootPoly, "x") {
		t.Errorf("frozen polynomial still mentions x")
	}
	// U = +i/sqrt(3) in the upper half-plane, so z^2 = U.
	for _, z := range roots[0].r64 {
		if d := z*z - complex(0, 1/math.Sqrt(3)); math.Hypot(real(d), imag(d)) > 1e-14 {
			t.Errorf("root %v does not satisfy z^2 = +i/sqrt(3)", z)
		}
	}
	// In the lower half-plane the unit, and with it the root set, is the conjugate one.
	_, low, ok := rsFreezeBlocksAt(stationary, make([]rsBlockRoots, 1), nil, "x", complex(0.7, -0.4))
	if !ok {
		t.Fatalf("lower half-plane sample did not freeze")
	}
	for _, z := range low[0].r64 {
		if d := z*z - complex(0, -1/math.Sqrt(3)); math.Hypot(real(d), imag(d)) > 1e-14 {
			t.Errorf("root %v does not satisfy z^2 = -i/sqrt(3)", z)
		}
	}
	for _, moving := range []string{
		"Σ_{z: z^2 - x = 0} z*log(x + z)",
		"Σ_{z: z^2 - " + ewku2Unit + "*x = 0} z*log(x + z)",
		"Σ_{z: z^2 - exp(x*z) = 0} z*log(x + z)",
	} {
		if _, _, ok := rsFreezeBlocksAt(block(moving), make([]rsBlockRoots, 1), nil, "x", x); ok {
			t.Errorf("%s: froze a polynomial whose coefficients move with x", moving)
		}
	}
}

// TestEwku2SymbolicPowerRows: the corpus row, its sibling and variations in the fractional multiple of
// n and in the constant factor of the base. Each answer must be confirmed by the both-sign complex
// sweep and by the RUBI comparison, and its 11/10 copies must be accepted by neither.
//
// The sweep's verdict on a tampered copy is Decline, not Mismatch, for every answer in symbolic powers
// x^n, also where the polynomial does not mention x ((2*x)^...): the 256-bit arbiter lifts those powers
// from complex128 and cannot tell their error from the disagreement (rsBigLiftSensitivity). The
// REFUTATION of the copies is the converged real-sample disagreement (numericDerivativeFail), which the
// last check pins where the integrand is real for x > 0; TestEwku2StationaryRootsAreVerified has the
// Mismatch control of the stationary-root path itself.
func TestEwku2SymbolicPowerRows(t *testing.T) {
	params := []string{"a", "b", "c", "n"}
	for _, row := range []struct {
		integrand     string
		realForPosX   bool
		variableInPol bool
	}{
		{"(c*x)^(-1-5/4*n)/(a+b*x^n)", true, true}, // RUBI 1.1.3.2, the row that read DIFFER
		{"(c*x)^(-1-3/4*n)/(a+b*x^n)", true, true}, // its sibling, which passed
		{"(c*x)^(-1-5/3*n)/(a+b*x^n)", true, true},
		{"(2*x)^(-1-5/4*n)/(a+b*x^n)", true, false},
		{"(-3*x)^(-1-5/4*n)/(a+b*x^n)", false, true},
	} {
		t.Run(row.integrand, func(t *testing.T) {
			integrand := row.integrand
			answer, err := IntegrateStringWithParams(integrand, "x", params)
			if err != nil || !answerHasRootSum(answer) {
				t.Fatalf("no root-sum answer: %q, %v", answer, err)
			}
			_, blocks, err := extractNumericRootSums(answer)
			if err != nil {
				t.Fatalf("extract: %v", err)
			}
			if got := rsBlocksMentionVariable(blocks, "x"); got != row.variableInPol {
				t.Logf("defining polynomial mentions x: %v (was %v when this test was written): %s", got, row.variableInPol, answer)
			}
			if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
				t.Errorf("rendered sweep: got %v, want Match for %s", v, answer)
			}
			if !RubiResultEquivalent(integrand, "x", answer, "0") {
				t.Errorf("RubiResultEquivalent rejected the correct answer %s", answer)
			}
			if row.realForPosX {
				if v := verifyAntiderivativeNumericVerdict(integrand, answer, "x", params); v != numericDerivativePass {
					t.Errorf("real-sample check: got %v, want pass", v)
				}
			}
			split := strings.Index(answer, " + Σ_{")
			if split < 0 {
				t.Fatalf("answer has no rational part before the root sum: %s", answer)
			}
			for name, tampered := range map[string]string{
				"root sum scaled by 11/10":      strings.Replace(answer, "Σ_{", "(11/10)*Σ_{", 1),
				"rational part scaled by 11/10": "(11/10)*(" + answer[:split] + ")" + answer[split:],
			} {
				if v := verifyRenderedAnswerNumeric(integrand, tampered, "x"); v == renderedMatch {
					t.Errorf("%s: rendered sweep Matched a wrong answer", name)
				}
				if RubiResultEquivalent(integrand, "x", tampered, "0") {
					t.Errorf("%s: RubiResultEquivalent accepted a wrong answer", name)
				}
				if row.realForPosX {
					if v := verifyAntiderivativeNumericVerdict(integrand, tampered, "x", params); v != numericDerivativeFail {
						t.Errorf("%s: real-sample check got %v, want a refutation", name, v)
					}
				}
			}
		})
	}
}
