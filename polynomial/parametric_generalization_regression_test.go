package polynomial

// Regression coverage for Ferratica-m0bs: five Timofeev integrands that
// integrate correctly once a symbolic parameter is replaced by a number, but
// declined as "Non-elementary integral" while the parameter was symbolic. Each
// case is landed incrementally; this file grows one test per case.
//
// Correctness is asserted with verifyAntiderivativeNumericVerdict (a genuine
// finite-difference derivative check that instantiates parameters at positive
// sample values), NOT VerifyByDifferentiation — the latter rubber-stamps
// costly-algebraic-root answers with a "skipped" Valid result, and
// RubiResultEquivalent declines parametric radical towers by its own
// cost contract. The numeric verdict is the real proof for these forms.

import (
	"strings"
	"testing"
	"time"
)

// integrateParamOrTimeout integrates with parameters under a load-scaled hang
// guard and returns the result, failing the test on error/timeout.
func integrateParamOrTimeout(t *testing.T, expr, variable string, params []string, d time.Duration) string {
	t.Helper()
	type res struct {
		s   string
		err error
	}
	ch := make(chan res, 1)
	go func() {
		s, err := IntegrateStringWithParams(expr, variable, params)
		ch <- res{s, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateStringWithParams(%q) error: %v", expr, r.err)
		}
		return r.s
	case <-time.After(parallelLoadTimeout(d)):
		t.Fatalf("IntegrateStringWithParams(%q) timed out", expr)
		return ""
	}
}

// Case 5: (B+A*x)/((17-18*x+5*x^2)*sqrt(13-22*x+10*x^2)).
// The additive numerator split over an algebraic denominator only fired for a
// numeric-coefficient numerator polynomial (polyExprToCoeffs); a symbolic
// numerator B+A*x never reached the term-wise fallback, so the whole quotient
// declined even though B/D, A*x/D, and their sum all integrate. Fixed by
// splitting on astPolyCoeffsInVar (x-free coefficients) in
// expandTopLevelQuotientOverAdd.
func TestParametricGeneralization_M0BS_Case5_AffineNumeratorOverAlgebraicDenominator(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"(B+A*x)/((17-18*x+5*x^2)*sqrt(13-22*x+10*x^2))", []string{"A", "B"}},
		// Family variations exercised by the same affine-numerator split. Kept to
		// affine (degree ≤ 1) numerators: a degree-2 numerator over a quadratic pole
		// pushes the split's monomial pieces into parametric RootSum forms whose
		// numeric verification is a separate concern (Ferratica, RootSum
		// verification), outside this fix's scope.
		{"(A+B*x^2)/sqrt(1-x^2)", []string{"A", "B"}},
		{"(2*B+A*x)/((17-18*x+5*x^2)*sqrt(13-22*x+10*x^2))", []string{"A", "B"}},
		{"(B+A*x)/((x^2+1)*sqrt(2-x^2))", []string{"A", "B"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateParamOrTimeout(t, tc.expr, "x", tc.params, 120*time.Second)
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.expr, got)
			}
			// ROOT-SUM ANSWERS go to the branch-free complex verifier over NONDEGENERATE
			// bindings. verifyAntiderivativeNumericVerdict evaluates a root sum as
			// sum(c(z)*log|v|), which discards the argument and therefore the arctangent half of
			// the primitive whenever the orbit is a complex-conjugate pair -- it rejects correct
			// answers structurally. It also has no notion of a degenerate binding: at A=3/2,
			// B=-3/4 the orbit of the second case specialises to (560*w+9)^2 in w=z^2, an exact
			// perfect square, so the numerical root list holds split copies of a repeated root,
			// formula (8)'s sum over DISTINCT roots is double-counted, and the contributions
			// cancel to ~1e-6 against a true value of ~-0.04. Both answers here are correct: they
			// verify to ~1e-10 at nondegenerate bindings. See rootsum_binding_degeneracy_test.go.
			if answerHasRootSum(got) {
				if err := verifyRootSumOverNondegenerateBindings(t, tc.expr, got, "x",
					tc.params, []float64{-0.4, 0.13, 0.37, 0.62}, 2, 8); err != nil {
					t.Fatalf("root-sum result for %q failed branch-free complex verification: %v\n  result=%q",
						tc.expr, err, got)
				}
				return
			}
			if verdict := verifyAntiderivativeNumericVerdict(tc.expr, got, "x", tc.params); verdict != numericDerivativePass {
				t.Fatalf("numeric derivative verdict for %q = %d (want pass=%d); result=%q",
					tc.expr, verdict, numericDerivativePass, got)
			}
		})
	}
}

// Case 3: x/(a^4+x^4) and the odd-rational family. A parametric Rothstein-Trager
// cannot factor x^4+a^4 over Q(a) (it needs a √2 extension), so the whole quotient
// declined; tryIntegrateOddRationalViaXSquared substitutes u=x^2, keeping the problem
// in Q(a)[u] where it integrates to an arctan/log.
func TestParametricGeneralization_M0BS_Case3_OddRationalViaXSquared(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"x/(a^4+x^4)", []string{"a"}},
		{"x/(a^2+x^4)", []string{"a"}},
		{"x^3/(a^4+x^4)", []string{"a"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateParamOrTimeout(t, tc.expr, "x", tc.params, 60*time.Second)
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.expr, got)
			}
			if verdict := verifyAntiderivativeNumericVerdict(tc.expr, got, "x", tc.params); verdict != numericDerivativePass {
				t.Fatalf("numeric derivative verdict for %q = %d (want pass=%d); result=%q",
					tc.expr, verdict, numericDerivativePass, got)
			}
		})
	}
}

// Case 2: arcsin(x/a)^(3/2)/sqrt(a^2-x^2) and the inverse-function power-rule family.
// The integrand is g^k·g' for g=arcsin(x/a) (g'=1/sqrt(a^2-x^2)), but the differential-
// field construction represents sqrt(a^2-x^2) and arcsin's own sqrt(1-x^2/a^2) as
// distinct algebraic elements, so it missed the cancellation AND ground on the symbolic
// tower (arcsin(x/a)^2/sqrt(a^2-x^2) hung >40s). tryIntegrateInverseFunctionPowerRule
// applies g^(k+1)/(k+1) (both signs, for arcsin/arccos), numeric-verified, before that
// construction — so these must now integrate quickly.
func TestParametricGeneralization_M0BS_Case2_InverseFunctionPowerRule(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"arcsin(x/a)^(3/2)/sqrt(a^2-x^2)", []string{"a"}},
		{"arcsin(x/a)^2/sqrt(a^2-x^2)", []string{"a"}}, // former hang (>40s)
		{"arccos(x/a)^3/sqrt(a^2-x^2)", []string{"a"}}, // former hang, sign=-1 branch
		{"arcsin(x/2)^(3/2)/sqrt(4-x^2)", nil},         // numeric scaled argument
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateParamOrTimeout(t, tc.expr, "x", tc.params, 30*time.Second)
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.expr, got)
			}
			if verdict := verifyAntiderivativeNumericVerdict(tc.expr, got, "x", tc.params); verdict != numericDerivativePass {
				t.Fatalf("numeric derivative verdict for %q = %d (want pass=%d); result=%q",
					tc.expr, verdict, numericDerivativePass, got)
			}
		})
	}
}

// Case 1: 1/sqrt(a^(2*x)-1) and the symbolic-slope exponential-radical family. The numeric
// exp-carrier route stores the exponent slope as a rational, so a base a^(k*x)=exp(k*log(a)*x)
// (symbolic slope log(a)) declined. tryIntegrateSymbolicSlopeExpRadical substitutes
// w=exp(s*x+c) with s symbolic and integrates R(w,sqrt(quad))/(s*w).
func TestParametricGeneralization_M0BS_Case1_SymbolicSlopeExpRadical(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"1/sqrt(a^(2*x)-1)", []string{"a"}},
		{"1/sqrt(2^(2*x)-1)", nil},
		{"1/sqrt(exp(2*k*x)-1)", []string{"k"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateParamOrTimeout(t, tc.expr, "x", tc.params, 30*time.Second)
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.expr, got)
			}
			if verdict := verifyAntiderivativeNumericVerdict(tc.expr, got, "x", tc.params); verdict != numericDerivativePass {
				t.Fatalf("numeric derivative verdict for %q = %d (want pass=%d); result=%q",
					tc.expr, verdict, numericDerivativePass, got)
			}
		})
	}
}

// Case 4: x*sqrt((-a+x)/(b-x)) and the affine linear-fractional radical family. The
// symbolic Mobius route declined because decomposeTwoAffinePowerIntegrand did not descend
// into a sqrt call (so sqrt(l1/l2) was not split into two affine powers); once it does, the
// route's Rothstein-Trager log-part is a parametric purely-imaginary RootSum
// (256z^2+(a+3b)^2=0) that tryRiobooArctanConversion now converts to arctan via a symbolic
// perfect-square discriminant (negDisc=1024(a+3b)^2 -> 32(a+3b)). (Ferratica-v06o.)
func TestParametricGeneralization_M0BS_Case4_LinearFractionalRadical(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"x*sqrt((-a+x)/(b-x))", []string{"a", "b"}},
		{"sqrt((-a+x)/(b-x))", []string{"a", "b"}},
		{"x^2*sqrt((-a+x)/(b-x))", []string{"a", "b"}},
		{"x*sqrt((x-a)/(2-x))", []string{"a"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateParamOrTimeout(t, tc.expr, "x", tc.params, 60*time.Second)
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.expr, got)
			}
			if strings.Contains(got, "Σ") {
				t.Fatalf("result for %q still carries an unconverted RootSum: %q", tc.expr, got)
			}
			if verdict := verifyAntiderivativeNumericVerdict(tc.expr, got, "x", tc.params); verdict != numericDerivativePass {
				t.Fatalf("numeric derivative verdict for %q = %d (want pass=%d); result=%q",
					tc.expr, verdict, numericDerivativePass, got)
			}
		})
	}
}
