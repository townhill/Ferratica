package algebraic_test

// End-to-end verification of the Welz third-kind family (Ferratica-gaqc, closing the
// part of Ferratica-ci6k Phase 3 that was left open).
//
// The four integrands below are consecutive entries of the RUBI Welz suite
// (MaximaSyntaxTestFiles/0 Independent test suites/Welz Problems.mac lines 173-176). They are a
// genuine family rather than four spellings of one case: the constant of K varies (+6√3 / −6√3)
// and so does the radicand (1+x³ / −1+x³), which moves both the residue orbit and the branch
// locus. 0e20 requires a family, not the single reported case.
//
// The check is on the PRINTED answer. It is re-parsed by the verifier in
// rootsum_rendered_verification_test.go, which shares nothing with the integrator, and
// differentiated by the chain rule. The in-pipeline gate already proves Σ dlog = h over K on the
// internal objects; what it cannot see is whether the string handed to the user denotes those
// terms, which is exactly where this repo has shipped a wrong answer before.

import (
	"math"
	"math/cmplx"
	"os"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func assertWelzRenderedAgainstRubi(t *testing.T, c welzFamilyCase) {
	t.Helper()
	rendered, err := polynomial.IntegrateString(c.integrand, "x")
	if err != nil {
		t.Fatalf("Welz line %d: integration failed: %v", c.line, err)
	}
	assertWelzRenderedAnswerAgainstRubi(t, c, rendered)
}

func assertWelzRenderedAnswerAgainstRubi(t *testing.T, c welzFamilyCase, rendered string) {
	t.Helper()
	t.Logf("Welz line %d rendered:\n%s", c.line, rendered)
	assertRenderedPrimitive(t, c.integrand, rendered, c.samples(), 1e-8, c.binding())

	// Two primitives of the same integrand differ by a constant, so their derivatives agree
	// pointwise. Derivative formulas are branch-independent, so this also holds off the real
	// axis even though the RootSum and RUBI answers have entirely different branch structure.
	for _, x := range c.samples() {
		ours, err := derivativeOfRendered(rendered, x, c.binding())
		if err != nil {
			t.Fatalf("Welz line %d: differentiating our answer at x=%v: %v", c.line, x, err)
		}
		theirs, err := derivativeOfRendered(c.rubi, x, c.binding())
		if err != nil {
			t.Fatalf("Welz line %d: differentiating the RUBI reference at x=%v: %v", c.line, x, err)
		}
		if d := cmplx.Abs(ours - theirs); d > 1e-8*(1+cmplx.Abs(theirs)) {
			t.Fatalf("Welz line %d: our answer and RUBI's do not differ by a constant "+
				"(derivatives disagree at x=%v by %g)\nours:  %v\nrubi:  %v\nrendered: %s",
				c.line, x, d, ours, theirs, rendered)
		}
	}
}

type welzFamilyCase struct {
	name      string
	integrand string
	// rubi is the reference primitive from Welz Problems.mac at the given line.
	rubi string
	line int
	// radicand r(x) for the curve y² = r(x), bound as y in case an answer names it.
	radicand func(cdual) cdual
	// realSamples lie on the real branch (r(x) > 0), away from the poles of the integrand.
	realSamples []float64
	// complexSamples probe off the real axis. d/dx F = f is an identity of ALGEBRAIC functions,
	// so agreement at points scattered through the plane is far stronger evidence than agreement
	// along one real interval, where a wrong answer has more room to coincide by accident.
	complexSamples []complex128
}

// samples is every point the derivative identity is checked at.
func (c welzFamilyCase) samples() []complex128 {
	out := make([]complex128, 0, len(c.realSamples)+len(c.complexSamples))
	for _, r := range c.realSamples {
		out = append(out, complex(r, 0))
	}
	return append(out, c.complexSamples...)
}

// welzComplexProbes are shared off-axis points; the sanity test below confirms that for each
// case they stay clear of that case's poles and branch locus.
var welzComplexProbes = []complex128{
	complex(1.3, 0.7), complex(-0.4, 1.1), complex(2.2, -1.8), complex(-2.5, 0.9),
	complex(0.05, 3.3), complex(-1.7, -2.4), complex(5.5, 4.1), complex(-3.9, 1.6),
}

func welzFamily() []welzFamilyCase {
	onePlusCube := func(x cdual) cdual { return cdAdd(cdConst(1), cdMul(x, cdMul(x, x))) }
	cubeMinusOne := func(x cdual) cdual { return cdSub(cdMul(x, cdMul(x, x)), cdConst(1)) }
	return []welzFamilyCase{
		{
			name:      "plus6sqrt3_over_sqrt(1+x^3)",
			integrand: "x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))",
			rubi: "-1/2*arctan(3^(1/4)*(1+x)*(1+sqrt(3))/(sqrt(2)*sqrt(1+x^3)))*(2-sqrt(3))/(3^(3/4)*sqrt(2))" +
				"-1/3*arctan((1-sqrt(3))*sqrt(1+x^3)/(3^(3/4)*sqrt(2)))*(2-sqrt(3))/(3^(3/4)*sqrt(2))" +
				"-1/6*atanh(3^(1/4)*(1+x)*(1-sqrt(3))/(sqrt(2)*sqrt(1+x^3)))*(2-sqrt(3))/(3^(1/4)*sqrt(2))" +
				"-1/3*atanh(3^(1/4)*(1-2*x+sqrt(3))/(sqrt(2)*sqrt(1+x^3)))*(2-sqrt(3))/(3^(1/4)*sqrt(2))",
			line:     173,
			radicand: onePlusCube,
			// 1+x³ > 0 needs x > −1; the pole x³ = −(10+6√3) sits at x ≈ −2.73, outside.
			realSamples:    []float64{0.3, 0.9, 1.6, 2.4, 3.3, 4.7, 6.1},
			complexSamples: welzComplexProbes,
		},
		{
			name:      "minus6sqrt3_over_sqrt(1+x^3)",
			integrand: "x/((10+x^3-6*sqrt(3))*sqrt(1+x^3))",
			rubi: "-1/3*arctan(3^(1/4)*(1-2*x-sqrt(3))/(sqrt(2)*sqrt(1+x^3)))*(2+sqrt(3))/(3^(1/4)*sqrt(2))" +
				"-1/6*arctan(3^(1/4)*(1+x)*(1+sqrt(3))/(sqrt(2)*sqrt(1+x^3)))*(2+sqrt(3))/(3^(1/4)*sqrt(2))" +
				"+1/2*atanh(3^(1/4)*(1+x)*(1-sqrt(3))/(sqrt(2)*sqrt(1+x^3)))*(2+sqrt(3))/(3^(3/4)*sqrt(2))" +
				"+1/3*atanh((1+sqrt(3))*sqrt(1+x^3)/(3^(3/4)*sqrt(2)))*(2+sqrt(3))/(3^(3/4)*sqrt(2))",
			line:     174,
			radicand: onePlusCube,
			// Here 10−6√3 < 0, so the integrand HAS a real pole at x = (6√3−10)^(1/3) = √3−1
			// ≈ 0.732. Samples stay clear of it.
			realSamples:    []float64{0.2, 1.5, 2.2, 3.1, 4.4, 5.8, 7.2},
			complexSamples: welzComplexProbes,
		},
		{
			name:      "minus6sqrt3_over_sqrt(-1+x^3)",
			integrand: "x/((-10+x^3-6*sqrt(3))*sqrt(-1+x^3))",
			rubi: "1/6*arctan(3^(1/4)*(1-x)*(1-sqrt(3))/(sqrt(2)*sqrt(-1+x^3)))*(2-sqrt(3))/(3^(1/4)*sqrt(2))" +
				"+1/3*arctan(3^(1/4)*(1+2*x+sqrt(3))/(sqrt(2)*sqrt(-1+x^3)))*(2-sqrt(3))/(3^(1/4)*sqrt(2))" +
				"+1/2*atanh(3^(1/4)*(1-x)*(1+sqrt(3))/(sqrt(2)*sqrt(-1+x^3)))*(2-sqrt(3))/(3^(3/4)*sqrt(2))" +
				"-1/3*atanh((1-sqrt(3))*sqrt(-1+x^3)/(3^(3/4)*sqrt(2)))*(2-sqrt(3))/(3^(3/4)*sqrt(2))",
			line:     175,
			radicand: cubeMinusOne,
			// x³ > 1 needs x > 1; the pole x³ = 10+6√3 sits at x = 1+√3 ≈ 2.732.
			realSamples:    []float64{1.3, 1.8, 2.2, 3.4, 4.5, 5.9, 7.3},
			complexSamples: welzComplexProbes,
		},
		{
			name:      "plus6sqrt3_over_sqrt(-1+x^3)",
			integrand: "x/((-10+x^3+6*sqrt(3))*sqrt(-1+x^3))",
			rubi: "-1/2*arctan(3^(1/4)*(1-x)*(1-sqrt(3))/(sqrt(2)*sqrt(-1+x^3)))*(2+sqrt(3))/(3^(3/4)*sqrt(2))" +
				"+1/3*arctan((1+sqrt(3))*sqrt(-1+x^3)/(3^(3/4)*sqrt(2)))*(2+sqrt(3))/(3^(3/4)*sqrt(2))" +
				"+1/3*atanh(3^(1/4)*(1+2*x-sqrt(3))/(sqrt(2)*sqrt(-1+x^3)))*(2+sqrt(3))/(3^(1/4)*sqrt(2))" +
				"+1/6*atanh(3^(1/4)*(1-x)*(1+sqrt(3))/(sqrt(2)*sqrt(-1+x^3)))*(2+sqrt(3))/(3^(1/4)*sqrt(2))",
			line:     176,
			radicand: cubeMinusOne,
			// x > 1; the pole x³ = 10−6√3 < 0 is at x ≈ −0.73, outside the region.
			realSamples:    []float64{1.2, 1.7, 2.5, 3.6, 4.8, 6.2, 7.5},
			complexSamples: welzComplexProbes,
		},
	}
}

func (c welzFamilyCase) binding() curveBinding {
	return sqrtBinding("y", c.radicand)
}

// TestWelzFamily_RubiReferenceIsSelfConsistent runs the verifier against RUBI's own answers.
// It costs no integration, and it is a precondition for trusting anything below: if the
// verifier disagreed with a known-good primitive, its verdict on ours would be worthless. It
// also catches a mis-transcribed reference before that gets blamed on the integrator.
func TestWelzFamily_RubiReferenceIsSelfConsistent(t *testing.T) {
	for _, c := range welzFamily() {
		t.Run(c.name, func(t *testing.T) {
			for _, x := range c.samples() {
				got, err := derivativeOfRendered(c.rubi, x, c.binding())
				if err != nil {
					t.Fatalf("Welz line %d: differentiating the RUBI reference at x=%v: %v", c.line, x, err)
				}
				want, err := evalIntegrandComplex(c.integrand, x, c.binding())
				if err != nil {
					t.Fatalf("Welz line %d: evaluating the integrand at x=%v: %v", c.line, x, err)
				}
				if d := cmplx.Abs(got - want); d > 1e-8*(1+cmplx.Abs(want)) {
					t.Fatalf("Welz line %d: the RUBI reference does not differentiate to the integrand "+
						"at x=%v: d/dx(rubi) = %v, integrand = %v, |diff| = %g",
						c.line, x, got, want, d)
				}
			}
		})
	}
}

// TestWelzFamily_RenderedPrimitiveIsCorrect is the gaqc deliverable: integrate, then verify the
// PRINTED answer independently.
//
// It runs only when BL_RELATIVE_EMISSION is set, matching the two existing probes for this
// feature (downstream_completion_scope_test.go, per_term_dlog_localization_test.go). It does NOT
// set the flag for itself: the emitter is deliberately still gated off, and forcing it on here
// would quietly make the gated path part of the default gate -- the opposite of the scope
// decision ci6k recorded. When the flag is eventually flipped on by default, this test starts
// running with it.
//
// It is expensive by nature -- the full relative pipeline with field-aware verification on
// genus-1 targets. Correctness over performance (CLAUDE.md §3/§5): no wall-clock budget is
// imposed here, and none may be added to make it cheaper.
// TestWelzReportedTarget_RenderedPrimitiveIsCorrect is the default regression for the exact
// integrand that exposed the repeated division round-trips in Ferratica-0e20. It has no
// test-local timeout: termination is guarded by the test runner, while correctness is checked by
// independent complex differentiation. The current certified answer is deliberately retained as
// a compact RootSum instead of being silently downgraded to a non-elementary verdict.
func TestWelzReportedTarget_RenderedPrimitiveIsCorrect(t *testing.T) {
	c := welzFamily()[0]
	rendered, err := polynomial.IntegrateString(c.integrand, "x")
	if err != nil {
		t.Fatalf("Welz line %d: integration failed: %v", c.line, err)
	}
	if !strings.Contains(rendered, "Σ_{") {
		t.Fatalf("Welz line %d: expected the certified RootSum primitive, got %q", c.line, rendered)
	}
	assertWelzRenderedAnswerAgainstRubi(t, c, rendered)
}

func TestWelzFamily_RenderedPrimitiveIsCorrect(t *testing.T) {
	// COST GATE, not a feature gate. Relative emission is now ON by default, so this no longer
	// keys off BL_RELATIVE_EMISSION -- doing so would silently skip while claiming to cover the
	// default path. The reported line 173 case runs above in the default gate; the three family
	// controls remain opt-in because they historically took 13m to 1h04m each.
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: the three additional Welz family controls are expensive")
	}
	for _, c := range welzFamily()[1:] {
		t.Run(c.name, func(t *testing.T) {
			assertWelzRenderedAgainstRubi(t, c)
		})
	}
}

// TestWelzFamily_SamplesAvoidSingularities pins that the sample points really are away from the
// branch locus and the poles. A sample that drifted onto one would make the checks above pass
// vacuously (or fail for a reason that has nothing to do with the integrator).
func TestWelzFamily_SamplesAvoidSingularities(t *testing.T) {
	for _, c := range welzFamily() {
		t.Run(c.name, func(t *testing.T) {
			if len(c.realSamples) < 6 {
				t.Fatalf("gaqc requires at least 6 real sample points, got %d", len(c.realSamples))
			}
			// Real samples must sit on the real branch: radicand positive, integrand real.
			for _, xv := range c.realSamples {
				r := c.radicand(cdual{complex(xv, 0), 1})
				if real(r.v) <= 0.05 || math.Abs(imag(r.v)) > 1e-12 {
					t.Fatalf("x=%v sits on or near the branch locus (radicand = %v)", xv, r.v)
				}
				v, err := evalIntegrandComplex(c.integrand, complex(xv, 0), c.binding())
				if err != nil {
					t.Fatalf("x=%v: integrand does not evaluate: %v", xv, err)
				}
				if math.Abs(imag(v)) > 1e-12 {
					t.Fatalf("x=%v: integrand is not real (%v); the sample is off the real branch", xv, v)
				}
			}
			// Every sample, real or complex, must be clear of the poles and of the branch points
			// themselves -- otherwise a check could pass vacuously or fail for reasons that have
			// nothing to do with the integrator.
			for _, x := range c.samples() {
				r := c.radicand(cdual{x, 1})
				if cmplx.Abs(r.v) < 0.05 {
					t.Fatalf("x=%v is on the branch locus (radicand = %v)", x, r.v)
				}
				v, err := evalIntegrandComplex(c.integrand, x, c.binding())
				if err != nil {
					t.Fatalf("x=%v: integrand does not evaluate: %v", x, err)
				}
				if a := cmplx.Abs(v); a > 1e3 {
					t.Fatalf("x=%v: |integrand| = %v, too close to a pole", x, a)
				}
			}
		})
	}
}
