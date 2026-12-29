package polynomial

// The wrong answers and the wrong refutations that came to light when the 256-bit evaluator learned to read Gamma, 1F1,
// 2F1, F1 and pFq (Ferratica-2j83o, second part).

import (
	"math/cmplx"
	"strconv"
	"strings"
	"testing"
)

// answered2j83o integrates and requires an answer that the refuter, with every sample examined, does not reject.
func answered2j83o(t *testing.T, integrand string) string {
	t.Helper()
	outcome, err := IntegrateExpr(integrand, "x", nil)
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess || outcome.Formatted == "" {
		t.Errorf("%s: no answer (%v, %+v)", integrand, err, outcome)
		return ""
	}
	if refuted, detail := preExactIndependentRefutationLimits(integrand, outcome.Formatted, "x", nil, preExactCandidateLimits); refuted {
		t.Errorf("%s: the answer %s is wrong: %s", integrand, outcome.Formatted, detail)
	}
	return outcome.Formatted
}

// TestExponentialSubstitutionKeepsPowerUnits2j83o: cosh(u)^n and (exp(2*u)+1)^n*exp(-n*u)/2^n are different principal
// powers off the real axis. The answers keep the integrand's own power; those with the split power were right for real x
// and wrong at x = -1.2-3*i.
func TestExponentialSubstitutionKeepsPowerUnits2j83o(t *testing.T) {
	for _, c := range []struct{ integrand, power string }{
		{"F^(c*(a+b*x))*cosh(d+e*x)^n", "cosh(d + e*x)^n"},
		{"F^(c*(a+b*x))*sinh(d+e*x)^n", "sinh(d + e*x)^n"},
		{"F^(c*(a+b*x))*sech(d+e*x)^n", "sech(d + e*x)^n"},
		{"F^(c*(a+b*x))*csch(d+e*x)^n", "csch(d + e*x)^n"},
		{"1/(a+i*a*sinh(c+d*x))^(3/2)", "(a + i*a*sinh(c + d*x))^(3/2)"},
		{"1/(a+i*a*sinh(c+d*x))^(5/2)", "(a + i*a*sinh(c + d*x))^(5/2)"},
	} {
		if answer := answered2j83o(t, c.integrand); !strings.Contains(answer, c.power) {
			t.Errorf("%s: the answer %s has not the power %s", c.integrand, answer, c.power)
		}
	}
}

// TestChebyshev2F1KeepsTheRadical2j83o: sqrt(x^3+x) and sqrt(x)*sqrt(1+x^2) differ by a sign on part of the plane, so
// the Gauss 2F1 answer keeps the radical when a power of x stands under it, and is unchanged otherwise.
func TestChebyshev2F1KeepsTheRadical2j83o(t *testing.T) {
	for _, c := range []struct{ integrand, radical string }{
		{"1/sqrt(x^3+x)", "sqrt(x^3 + x)"},
		{"x^2/sqrt(x^5+x)", "sqrt(x^5 + x)"},
		{"1/(2*x-3*x^4)^(1/3)", "(2*x - 3*x^4)^(1/3)"},
		{"1/(-2*x-3*x^4)^(1/3)", "x^4)^(1/3)"},
		{"cbrt(x^4+x)", "cbrt(x^4 + x)"},
		{"(x-x^2)^(1/3)", "(x - x^2)^(1/3)"},
		{"sqrt(x)*(x^3-x)^(1/3)", "(x^3 - x)^(1/3)"},
	} {
		answer := answered2j83o(t, c.integrand)
		if !strings.Contains(answer, "Hypergeometric2F1(") || !strings.Contains(answer, c.radical) {
			t.Errorf("%s: the answer %s is not a 2F1 with the radical %s", c.integrand, answer, c.radical)
		}
	}
	if answer := answered2j83o(t, "1/sqrt(x^3+1)"); answer != "x*Hypergeometric2F1(1/2, 1/3, 4/3, -(x^3))" {
		t.Errorf("1/sqrt(x^3+1): %s", answer)
	}
	answered2j83o(t, "1/sqrt(x+x^(5/2))") // a rational exponent n
	// The recomputation of the route does not certify the form that is right only up to the unit.
	integrand, wrong := parse2j83o(t, "1/sqrt(x^3+x)"), parse2j83o(t, "2*x^(1/2)*Hypergeometric2F1(1/2, 1/4, 5/4, -(x^2))")
	if ver := verifyChebyshevHypergeometricByTheorem(integrand, wrong, "x"); ver != nil {
		t.Errorf("the split form for 1/sqrt(x^3+x) is certified: %+v", ver)
	}
}

// TestRefuterReadsEulerGammaAsTheConstant2j83o: EulerGamma in an answer is Euler's constant, not a parameter with a
// sample value, in any letter case and also when the caller lists it as a parameter.
func TestRefuterReadsEulerGammaAsTheConstant2j83o(t *testing.T) {
	const right = "log(x)*EulerGamma + (1/2)*log(x*b)^2 + x*HypergeometricPFQ([1, 1, 1], [2, 2, 2], x*b)*b"
	for _, c := range []struct {
		answer string
		params []string
		right  bool
	}{
		{right, []string{"b"}, true},
		{right, []string{"b", "EulerGamma"}, true},
		{strings.ReplaceAll(right, "EulerGamma", "eulergamma"), []string{"b"}, true},
		{strings.ReplaceAll(right, "EulerGamma", "g"), []string{"b", "g"}, false},
		{strings.ReplaceAll(right, "EulerGamma", "2*EulerGamma"), []string{"b"}, false},
	} {
		if refuted, detail := preExactIndependentRefutationLimits("Ei(b*x)/x", c.answer, "x", c.params, preExactVetoLimits); refuted == c.right {
			t.Errorf("%s (parameters %v): refuted=%v (%s), right=%v", c.answer, c.params, refuted, detail, c.right)
		}
	}
	if got := radicalTransportParams("x", parse2j83o(t, "a*EulerGamma*x + pi*e*i + B")); strings.Join(got, ",") != "B,a" {
		t.Errorf("parameters %v", got)
	}
	// The float64 evaluator that measures the distance to a cut reads it too.
	if v, ok := newRsEnv(nil, nil, "x").rsEval(parse2j83o(t, "EulerGamma")); !ok || v.v != complex(eulerGammaDigits, 0) {
		t.Errorf("rsEval reads EulerGamma as %v (%v)", v.v, ok)
	}
	digits, ok := extendedDual2j83o(t, "EulerGamma + digamma(1)", rsBigOne())
	if !ok || rsBigAbs(digits.v).Sign() != 0 && rsBigAbs(digits.v).MantExp(nil) > -250 {
		t.Errorf("EulerGamma + digamma(1) = %v at 256 bits", digits.v)
	}
}

// TestAppellScalingDerivative2j83o: the one-value derivative of F1 with proportional arguments is the one from the two
// contiguous values of F1, on both sides of 0, inside and outside the unit disc, for complex parameters too.
func TestAppellScalingDerivative2j83o(t *testing.T) {
	env, _ := newRsBigEnv(nil)
	env.extended = true
	number := func(z complex128) bigC {
		b, _ := rsBigFromComplex(z)
		return bigCFromRSBig(b)
	}
	one := bigCInt(rsBigPrec, 1)
	for _, c := range []struct{ al, be, bp, x, y complex128 }{
		{0.375, 0.5, 0.25, 0.25 + 0.125i, -0.5 - 0.25i},
		{1.75, -1.5, 0.75, -6.5 + 0.5i, 3.25 - 0.25i},
		{-0.625, 0.5, 2.5, -40 + 3i, 80 - 6i},
		{0.5 + 1.25i, 0.75 - 0.5i, -1.25, 2.5 + 1i, -1.25 - 0.5i},
	} {
		al, be, bp, X, Y := number(c.al), number(c.be), number(c.bp), number(c.x), number(c.y)
		f, ok := env.appellF1G1(al, be, bp, X, Y)
		fx, okX := env.appellF1G1(al.add(one), be.add(one), bp, X, Y)
		fy, okY := env.appellF1G1(al.add(one), be, bp.add(one), X, Y)
		if !ok || !okX || !okY {
			t.Fatalf("no kernel value at %+v", c)
		}
		// X' = 3X and Y' = 3Y.
		dx, dy := rsBigDual{rsBigFromBigC(X), rsBigFromBigC(X.mul(bigCInt(rsBigPrec, 3)))}, rsBigDual{rsBigFromBigC(Y), rsBigFromBigC(Y.mul(bigCInt(rsBigPrec, 3)))}
		got, ok := env.appellF1ScalingDerivative(al, be, bp, f, dx, dy)
		if !ok {
			t.Errorf("%+v: declined", c)
			continue
		}
		cx, _ := al.mul(be).div(al.add(one))
		cy, _ := al.mul(bp).div(al.add(one))
		general := cx.mul(fx).mul(bigCFromRSBig(dx.d)).add(cy.mul(fy).mul(bigCFromRSBig(dy.d)))
		if gap := relativeGap2j83o(got, rsBigFromBigC(general)); gap > -200 {
			t.Errorf("%+v: off by 2^%d", c, gap)
		}
		if _, ok := env.appellF1ScalingDerivative(al, be, bp, f, dx, rsBigDual{dy.v, dx.d}); ok && c.x != c.y {
			t.Errorf("%+v: accepted arguments that are not proportional", c)
		}
	}
	onCut := rsBigDual{rsBigFromBigC(bigCInt(rsBigPrec, 2)), rsBigOne()}
	if _, ok := env.appellF1ScalingDerivative(one, one, one, one, onCut, onCut); ok {
		t.Error("accepted arguments on the cut")
	}
}

// TestAppellValueCapKeepsRefutations2j83o: the search goes on until a sample is decided, however many values of F1 that
// needs. The answer has more of them than preExactKernelWork pays for, and its last term declines at the first four samples, where
// x^28 is out of the range of F1. The arguments are small where they can be, which makes the values cheap.
func TestAppellValueCapKeepsRefutations2j83o(t *testing.T) {
	const values = int(preExactKernelWork / preExactAppellWork)
	var answers, integrands []string
	for k := 1; k <= values+1; k++ {
		at := strconv.Itoa(k)
		answers = append(answers, strings.ReplaceAll("x*AppellF1(1, 1/2, 1/3, 2, -x*K/1000, -2*x*K/1000)", "K", at))
		integrands = append(integrands, strings.ReplaceAll("1/(sqrt(1+x*K/1000)*(1+2*x*K/1000)^(1/3))", "K", at))
	}
	right := strings.Join(answers, " + ") + " + x*AppellF1(1/28, 1/2, 1/3, 29/28, -x^28, -2*x^28)"
	integrand := strings.Join(integrands, " + ") + " + 1/(sqrt(1+x^28)*(1+2*x^28)^(1/3))"
	for _, c := range []struct {
		x       complex128
		decided bool
	}{{radicalTransportSamples[0], false}, {complex(0.35, 0.1), true}} {
		sample, ok := preExactBigCompare(parse2j83o(t, right), parse2j83o(t, integrand), "x", nil, c.x)
		if ok != c.decided || len(sample.memo.appell) <= values {
			t.Fatalf("at %v: %d kernel values, evaluated=%v, want %v", c.x, len(sample.memo.appell), ok, c.decided)
		}
		if !c.decided {
			continue
		}
		if gap, ok := sample.rel(); !ok || gap > 1e-60 {
			t.Fatalf("the sum is not an antiderivative: %g", gap)
		}
	}
	for _, c := range []struct {
		answer string
		wrong  bool
	}{{right, false}, {"11/10*(" + right + ")", true}} {
		if refuted, detail := preExactIndependentRefutationLimits(integrand, c.answer, "x", nil, preExactVetoLimits); refuted != c.wrong {
			t.Errorf("refuted=%v (%s), want %v", refuted, detail, c.wrong)
		}
	}
}

// TestKernelBudget2j83o: a sample without a verdict does not end the search until preExactKernelUndecided of them, and
// the values of F1 and the work of the ball kernels are charged to one account.
func TestKernelBudget2j83o(t *testing.T) {
	sampleOf := func(work int64) preExactBigSample {
		memo := newBigKernelMemo()
		for ; work >= 2*preExactAppellWork; work -= preExactAppellWork { // half as F1 values where there are two of them
			memo.appell[strconv.Itoa(len(memo.appell))] = bigAppellMemoEntry{}
		}
		memo.ballWork = work
		return preExactBigSample{memo: memo}
	}
	for _, c := range []struct {
		name               string
		work               int64 // per sample
		undecided, decided int
		spent              bool
	}{
		{"no kernel", 0, 40, 40, false},
		{"declined samples below their bound", preExactKernelWork, preExactKernelUndecided - 1, 0, false},
		{"declined samples at their bound", preExactKernelWork, preExactKernelUndecided, 0, true},
		{"one decided sample over the cap", preExactKernelWork, 0, 1, true},
		{"one decided sample under the cap", preExactKernelWork - 1, 0, 1, false},
		{"declined samples, then a decided one", preExactKernelWork / 2, 1, 1, true},
		{"many cheap declined samples", 1, 40, 0, false},
	} {
		var b preExactKernelBudget
		for k := 0; k < c.undecided; k++ {
			b.charge(sampleOf(c.work), false)
		}
		for k := 0; k < c.decided; k++ {
			b.charge(sampleOf(c.work), true)
		}
		if b.spent() != c.spent {
			t.Errorf("%s: spent=%v, want %v (%+v)", c.name, b.spent(), c.spent, b)
		}
	}
	// A comparison charges what the kernels took.
	for _, c := range []struct {
		answer string
		least  int64
	}{{"gamma(x)", 1}, {"HypergeometricPFQ([1/3, 1/2, 5/4], [9/4, 7/3], 9*x)", 1000}, {"x^2", 0}} {
		sample, _ := preExactBigCompare(parse2j83o(t, c.answer), parse2j83o(t, "1"), "x", nil, complex(0.35, 0.1))
		if got := sample.memo.ballWork; got < c.least || c.least == 0 && got != 0 {
			t.Errorf("%s: %d units of kernel work, want at least %d", c.answer, got, c.least)
		}
	}
}

// TestHyperbolicPowersByFamily2j83o: which call of the exponential power substitution answers an integrand. A half-integer
// power is left to the rotation, which has Legendre's elliptic integrals for it.
func TestHyperbolicPowersByFamily2j83o(t *testing.T) {
	for _, c := range []struct {
		integrand                             string
		exponentials, powers, halfIntegerOnly bool
	}{
		{"F^(c*(a+b*x))*cosh(d+e*x)^n", true, false, false},
		{"exp(n*x)*sech(x)^p", true, false, false},
		{"sech(c+d*x)^p", false, true, false},
		{"csch(c+d*x)^(1/3)", false, true, false},
		{"(b*sinh(c+d*x))^(1/3)", false, true, false},
		{"(b*sinh(c+d*x))^(1/2)", false, false, true},
		{"(i*sinh(c+d*x))^(3/2)", false, false, true},
	} {
		_, exponentials := hyperbolicExpPowerSubstitutionFallbackOutcome(c.integrand, "x", nil, nil, nil)
		_, powers := hyperbolicPowerSubstitutionFallbackOutcome(c.integrand, "x", nil, nil, nil, false)
		_, halfInteger := hyperbolicPowerSubstitutionFallbackOutcome(c.integrand, "x", nil, nil, nil, true)
		if exponentials != c.exponentials || powers != c.powers || halfInteger != c.halfIntegerOnly {
			t.Errorf("%s: answered by the calls %v %v %v, want %v %v %v", c.integrand, exponentials, powers, halfInteger, c.exponentials, c.powers, c.halfIntegerOnly)
		}
	}
}

// TestFloatPolygammaNearTheNegativeAxis2j83o: the float64 screen reads psi(n, z) near the negative axis as the
// certified 256-bit kernel does. For n <= -2 the straight ray from 0 to z passes close to the poles of lnGamma at -1,
// -2, ..., where the quadrature lost all but two or three digits. For large even n the recurrence at a negative
// half-integer adds pairs of opposite terms near 2^n * n!; the evaluator declines there and never returns the noise.
func TestFloatPolygammaNearTheNegativeAxis2j83o(t *testing.T) {
	for _, order := range []int{-5, -3, -2, 0, 1, 8, 16, 30} {
		for _, z := range []complex128{-3.25 + 0.125i, -5.625 - 0.125i, -3.5 + 0.001i, -3 + 0.01i, -0.5 + 0.1i, -12.25 + 0.5i, -2 - 4i, 1i, 2.5, 0.75 - 0.5i, -3.5} {
			if order < 0 && imag(z) == 0 && real(z) < 0 {
				continue // on the cut of lnGamma, where the float64 evaluator declines
			}
			got, ok := cmplxPolyGammaAnyOrder(order, z)
			zb, _ := rsBigFromComplex(z)
			big, okBig := extendedDual2j83o(t, "psi("+strconv.Itoa(order)+", x)", zb)
			if !ok && z == -3.5 && order >= 8 {
				continue
			}
			if !ok || !okBig {
				t.Errorf("psi(%d, %v): declined (float64 %v, 256 bits %v)", order, z, ok, okBig)
				continue
			}
			want, _ := big.v.c128()
			if gap := cmplx.Abs(got-want) / cmplx.Abs(want); gap > 1e-9 {
				t.Errorf("psi(%d, %v) = %v, want %v (off by %.1e)", order, z, got, want, gap)
			}
		}
	}
}

// GammaInc(s, x^n) has the derivative -n*x^(n-1)*(x^n)^(s-1)*exp(-x^n), and (x^n)^(s-1) is x^(n*(s-1)) near the positive
// axis only (Corless-Jeffrey, Theorem 5). The answers c*GammaInc(s, x^n) that were printed for these integrands are refuted,
// and each integrand keeps an answer that is not.
func TestIncompleteGammaOfAPowerKeepsItsBranch2j83o(t *testing.T) {
	for _, tc := range []struct {
		integrand, wrong string
		params           []string
	}{
		{"exp(-x^2)*sqrt(x)", "(-1/2)*GammaInc(3/4, x^2)", nil},
		{"exp(-x^2)/sqrt(x)", "(-1/2)*GammaInc(1/4, x^2)", nil},
		{"exp(-x^2)*x^(-2/3)", "(-1/2)*GammaInc(1/6, x^2)", nil},
		{"exp(-x^3)*x", "(-1/3)*GammaInc(2/3, x^3)", nil}, // wrong for real x < 0 too
		{"exp(-x^3)*sqrt(x)", "(-1/3)*GammaInc(1/2, x^3)", nil},
		{"exp(-x^4)*x^2", "(-1/4)*GammaInc(3/4, x^4)", nil},
		{"exp(-x^2)*x^m", "(-1/2)*GammaInc((m + 1)/2, x^2)", []string{"m"}},
		{"exp(-(x+1)^2)*sqrt(x+1)", "(-1/2)*GammaInc(3/4, (x + 1)^2)", nil},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			if refuted, _ := preExactIndependentRefutationLimits(tc.integrand, tc.wrong, "x", tc.params, preExactVetoLimits); !refuted {
				t.Errorf("%s is not refuted", tc.wrong)
			}
			opts := DefaultIntegrateOptions()
			opts.Params = tc.params
			out, err := IntegrateExpr(tc.integrand, "x", opts)
			if err != nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("no answer: %v, %+v", err, out)
			}
			if refuted, detail := preExactIndependentRefutationLimits(tc.integrand, out.Formatted, "x", tc.params, preExactVetoLimits); refuted {
				t.Errorf("%s: %s", out.Formatted, detail)
			}
		})
	}
	// With an integer order the power has no branch, and the short answer stays.
	if refuted, detail := preExactIndependentRefutationLimits("exp(-x^2)*x^3", "(-1/2)*GammaInc(2, x^2)", "x", nil, preExactVetoLimits); refuted {
		t.Errorf("GammaInc(2, x^2): %s", detail)
	}
}
