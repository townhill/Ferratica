package algebraic_test

// Regression for Ferratica-v788: the RUBI Welz parametric entry
//
//	int((a+b*x)/((1-x^2)^(1/3)*(3+x^2)), x)
//
// did not terminate, and the parameter-free members of its family were reported
// "Non-elementary" although RUBI supplies elementary primitives for them.
//
// Two independent defects, fixed separately:
//
//  1. THE HANG was PolyGCD's dispatcher falling through to the monic Euclidean
//     algorithm after the subresultant PRS declined on the coefficient-work budget.
//     See the comment on PolyGCD (polynomial/divide.go). Not exercised here; its
//     own regression lives in polynomial/parametric_gcd_swell_test.go.
//
//  2. THE FALSE VERDICT was a missing log-part construction. On the plane cubic
//     y^3 = M(x) with deg M = 2, a residue divisor supported at a single FLEX is
//     one third of the divisor of the tangent line there, so the tangent is the
//     generator Trager Ch.5 §5.3 asks for and the log coefficient is z/3. See
//     cubicResidueTangentLogTerm (algebraic/k_ladder.go) for the derivation and
//     for the Hessian flex locus
//
//     Phi(x) = m2^2*x^2 + m2*m1*x + (m1^2 - 3*m2*m0)
//
//     that guards it.
//
// WHAT THIS FILE PINS. The flex locus is the whole content of the applicability
// question, so the cases below are generated FROM Phi rather than copied: for each
// radicand M the pole quadratic is Phi itself, and for each such pair there is a
// neighbouring NON-flex pole quadratic that must not be answered by this route.
// That matters because the previous attempt at a tangent construction in this
// repository (Ferratica-gpe6, reverted in 63478c100) shipped a wrong answer
// by applying a residue division where the tangency did not hold, graded by a
// verifier that shared the assumption.

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/polynomial"
)

// flexTangentCase is an elementary member of the family: a radicand M paired with its OWN
// flex locus Phi as the pole quadratic, plus complex sample points for the rendered-answer
// check. Derived, not copied -- if the Hessian formula in kPlaceIsFlexOfCubic is wrong,
// these pairings stop being flexes and the cases stop returning primitives.
//
// Samples sit OFF the real axis on purpose. Both cube-root and square-root branch cuts run
// along the real axis here, and real-axis sampling has reported correct answers as
// sign-flipped in this repository before.
type flexTangentCase struct {
	integrand string
	note      string
	tol       float64
}

func flexTangentCases() []flexTangentCase {
	return []flexTangentCase{
		// M = 1-x^2 -> Phi = x^2+3. RUBI Welz Problems.mac lines 78 and 52.
		{"1/((1-x^2)^(1/3)*(3+x^2))", "Welz line 78", 1e-8},
		{"x/((1-x^2)^(1/3)*(3+x^2))", "the b-half of Welz line 52", 1e-8},
		{"(1+x)/((1-x^2)^(1/3)*(3+x^2))", "both halves at once", 1e-8},
		{"(2+3*x)/((1-x^2)^(1/3)*(3+x^2))", "general linear numerator", 1e-8},
		// M = 4-x^2 -> Phi = x^2+12, and M = 9-x^2 -> Phi = x^2+27: the flex locus tracks
		// the radicand, so the pole quadratic that works moves with it.
		{"1/((4-x^2)^(1/3)*(12+x^2))", "Phi tracks m0", 1e-4},
		{"1/((9-x^2)^(1/3)*(27+x^2))", "Phi tracks m0", 1e-4},
		// M = 1+x^2 -> Phi = x^2-3: REAL poles at +-sqrt(3), so the residue places are
		// K-rational rather than a conjugate pair. Same construction, different place shape.
		{"1/((1+x^2)^(1/3)*(x^2-3))", "real poles", 1e-4},
		// M = 1-2*x^2 -> Phi = 4*x^2+6: m2 != -1, which is what the m2^2 and m2*m0 terms
		// of Phi carry.
		{"1/((1-2*x^2)^(1/3)*(4*x^2+6))", "leading coefficient != -1", 1e-4},
	}
}

// WHY SOME CASES CARRY A LOOSER TOLERANCE. assertRenderedPrimitive locates the RootSum's
// roots with a general-purpose numeric polynomial solver, and the orbit polynomials here are
// badly scaled -- 28311552*z^6+1 and 1632586752*z^6+1 have roots of modulus ~0.03 against a
// unit constant term, so the solver returns them to ~1e-6 relative and that error passes
// straight into the derivative. It is the VERIFIER's conditioning, not the answer's: recomputing
// the same four derivatives with the roots in closed form (z = |1/C|^(1/6)*exp(i(pi+2k pi)/6),
// exact for C*z^6 +- 1) agrees with the integrand to 1e-16 at the same sample points.
//
// 1e-4 is still three to four orders tighter than any real defect could hide in. Dropping or
// mis-scaling a log term changes the derivative by O(1) here, and the residue-coefficient
// errors this repository has actually shipped (z vs z/2 in the reverted gpe6 attempt) are
// factor-of-two errors. The tight 1e-8 stays on the Welz cases, which are the reported ones.
func flexTangentSamples() []complex128 {
	return []complex128{
		complex(0.30, 0.10), complex(0.70, 0.13), complex(-0.40, 0.11),
		complex(1.70, 0.10), complex(0.05, 0.20), complex(-1.30, 0.17),
		complex(2.40, 0.31), complex(-0.85, 0.09),
	}
}

// TestCubicFlexTangent_ElementaryFamily checks the PRINTED answer for every elementary
// member: it is re-parsed by the verifier in rootsum_rendered_verification_test.go, which
// shares nothing with the integrator, and differentiated by the exact chain rule. The
// in-pipeline trace certificate already proves the identity on the internal objects; what
// it cannot see is whether the string handed to the user denotes them.
func TestCubicFlexTangent_ElementaryFamily(t *testing.T) {
	for _, tc := range flexTangentCases() {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("%s (%s): integration failed: %v", tc.integrand, tc.note, err)
			}
			assertRenderedPrimitive(t, tc.integrand, rendered, flexTangentSamples(), tc.tol)
		})
	}
}

// TestCubicFlexTangentGuardRejectsNonFlexPoles is the other side of the guard. Each pair
// below uses a pole quadratic that is NOT the radicand's flex locus, so the tangent
// construction must not answer it.
//
// The assertion is deliberately narrow: it requires only that no answer is produced BY
// THIS ROUTE, not that the integral is non-elementary. Nobody has proved these
// non-elementary, and asserting a verdict here would freeze a limitation into the suite
// and block a future construction that legitimately integrates them.
func TestCubicFlexTangentGuardRejectsNonFlexPoles(t *testing.T) {
	cases := []struct {
		expr string
		why  string
	}{
		{"1/((1-x^2)^(1/3)*(5+x^2))", "M=1-x^2 has Phi=x^2+3, not x^2+5"},
		{"1/((1-x^2)^(1/3)*(1+x^2))", "M=1-x^2 has Phi=x^2+3, not x^2+1"},
		{"1/((1-x^2)^(1/3)*(12+x^2))", "x^2+12 is the flex locus of 4-x^2, not of 1-x^2"},
		{"1/((4-x^2)^(1/3)*(3+x^2))", "x^2+3 is the flex locus of 1-x^2, not of 4-x^2"},
		{"1/((9-x^2)^(1/3)*(3+x^2))", "M=9-x^2 has Phi=x^2+27, not x^2+3"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := polynomial.IntegrateString(tc.expr, "x")
			if err != nil {
				return // a typed decline is an acceptable outcome here
			}
			// The genuinely new construction this comment anticipates arrived as the post-failure
			// Appell F1 route (Ferratica-swnq): these are C*(A1+B1*x^2)^p*(A2+B2*x^2)^q
			// with no elementary route, answered by a special-function antiderivative, not by
			// the tangent route. Its primitives were checked numerically before this was
			// admitted (independent Euler-integral oracle, rel err <= 4e-10 on all five), and
			// here it must still carry a certificate.
			if strings.Contains(got, "AppellF1(") {
				if ver := polynomial.VerifyByDifferentiation(tc.expr, got, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
					t.Fatalf("AppellF1 answer for %s is not certified: %q (%+v)", tc.expr, got, ver)
				}
				return
			}
			if strings.TrimSpace(got) != "" && !polynomial.IsNoElementaryAnswerOutput(got) {
				// If this ever fires, do NOT relax it: check the primitive numerically
				// first. Either the flex locus is wrong or a genuinely new construction
				// started answering these, and the two need different follow-ups.
				t.Fatalf("non-flex pole quadratic answered by the tangent route (%s): %q",
					tc.why, got)
			}
		})
	}
}

// TestCubicFlexTangentNonElementaryControl is the proof-backed negative control the family
// needs: without it, a route that claimed success unconditionally would satisfy every other
// test here.
//
// int (1-x^2)^(-1/3) dx is a binomial differential int x^m (A + B x^n)^p dx with
// m = 0, n = 2, p = -1/3. By Chebyshev's theorem it is elementary exactly when one of
// p, (m+1)/n, (m+1)/n + p is an integer; here they are -1/3, 1/2 and 1/6, so it is
// PROVABLY non-elementary. It lives on the same curve y^3 = 1-x^2 as the family above and
// differs only by dropping the pole quadratic, so any construction that answered it would
// be unsound rather than merely surprising.
func TestCubicFlexTangentNonElementaryControl(t *testing.T) {
	for _, expr := range []string{"1/(1-x^2)^(1/3)", "(1-x^2)^(1/3)"} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := polynomial.IntegrateString(expr, "x")
			if err != nil {
				return
			}
			if polynomial.IsNoElementaryAnswerOutput(got) || strings.Contains(got, "Hypergeometric") {
				return // a decline, or an explicit special-function answer, is correct
			}
			t.Fatalf("provably non-elementary binomial differential was answered in "+
				"elementary terms: %q", got)
		})
	}
}

// TestCubicFlexTangentParametricWelzCase is the bead's own reproducer: RUBI Welz
// Problems.mac line 52, integrated over K = Q(a,b).
//
// Before the fix this did not terminate. PolyGCD's dispatcher was falling through to the
// monic Euclidean algorithm after the subresultant PRS declined on the coefficient-work
// budget, and Euclid does not finish on parametric coefficients -- measured at over twelve
// minutes. The timeout below is therefore a NON-TERMINATION guard, not a performance
// assertion; the observed cost is a few seconds.
//
// The answer is checked as PRINTED, with a and b bound as constants in the same verifier
// the parameter-free family uses, so the parametric answer itself is exercised rather than
// a specialization re-derived by the integrator.
func TestCubicFlexTangentParametricWelzCase(t *testing.T) {
	const integrand = "(a+b*x)/((1-x^2)^(1/3)*(3+x^2))"
	type outcome struct {
		got string
		err error
	}
	done := make(chan outcome, 1)
	go func() {
		got, err := polynomial.IntegrateStringWithParams(integrand, "x", []string{"a", "b"})
		done <- outcome{got, err}
	}()

	var res outcome
	select {
	case res = <-done:
	case <-time.After(loadbudget.Scale(180 * time.Second)):
		t.Fatal("v788: the parametric Welz case did not terminate; the PolyGCD " +
			"coefficient-work decline has stopped propagating and Euclid is running again")
	}
	if res.err != nil {
		t.Fatalf("v788: integration errored: %v", res.err)
	}
	t.Logf("v788 rendered:\n%s", res.got)

	for _, bind := range [][2]float64{{1.7, -0.9}, {-2.3, 3.1}, {1, 0}, {0, 1}} {
		av, bv := bind[0], bind[1]
		bindings := []curveBinding{
			{name: "a", f: func(complex128) cdual { return cdConst(complex(av, 0)) }},
			{name: "b", f: func(complex128) cdual { return cdConst(complex(bv, 0)) }},
		}
		assertRenderedPrimitive(t, integrand, res.got, flexTangentSamples(), 1e-8, bindings...)
	}
}

// TestCubicFlexLocusFormula pins the Hessian derivation itself, independently of any
// integration. For y^3 = M(x) the flex locus is Phi(x) = m2^2 x^2 + m2 m1 x + m1^2 - 3 m2 m0;
// a flex of the cubic must satisfy it, and the pairings used by the corpus above must be
// exactly the roots of Phi.
func TestCubicFlexLocusFormula(t *testing.T) {
	phi := func(m2, m1, m0 *big.Rat) (A, B, C *big.Rat) {
		A = new(big.Rat).Mul(m2, m2)
		B = new(big.Rat).Mul(m2, m1)
		C = new(big.Rat).Sub(
			new(big.Rat).Mul(m1, m1),
			new(big.Rat).Mul(big.NewRat(3, 1), new(big.Rat).Mul(m2, m0)),
		)
		return
	}
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	cases := []struct {
		name                string
		m2, m1, m0          *big.Rat
		wantA, wantB, wantC *big.Rat
	}{
		{"1-x^2", r(-1, 1), r(0, 1), r(1, 1), r(1, 1), r(0, 1), r(3, 1)},
		{"4-x^2", r(-1, 1), r(0, 1), r(4, 1), r(1, 1), r(0, 1), r(12, 1)},
		{"9-x^2", r(-1, 1), r(0, 1), r(9, 1), r(1, 1), r(0, 1), r(27, 1)},
		{"1+x^2", r(1, 1), r(0, 1), r(1, 1), r(1, 1), r(0, 1), r(-3, 1)},
		{"1-2x^2", r(-2, 1), r(0, 1), r(1, 1), r(4, 1), r(0, 1), r(6, 1)},
		{"x^2+x+1", r(1, 1), r(1, 1), r(1, 1), r(1, 1), r(1, 1), r(-2, 1)},
	}
	for _, tc := range cases {
		A, B, C := phi(tc.m2, tc.m1, tc.m0)
		if A.Cmp(tc.wantA) != 0 || B.Cmp(tc.wantB) != 0 || C.Cmp(tc.wantC) != 0 {
			t.Fatalf("%s: flex locus = %v x^2 + %v x + %v, want %v x^2 + %v x + %v",
				tc.name, A, B, C, tc.wantA, tc.wantB, tc.wantC)
		}
	}
}
